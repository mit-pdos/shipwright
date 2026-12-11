import Framework.Server.Node
import FrameworkFuzz.Gen

namespace FuzzNode

open Server Server.Wire

abbrev RM := StateM Fuzz.Rng

def u64 : RM UInt64 := modifyGet Fuzz.Rng.next

def below (n : Nat) : RM Nat := do
  if n == 0 then return 0
  return (← u64).toNat % n

def chance (num den : Nat) : RM Bool := do return (← below den) < num

def mix (a b : UInt64) : UInt64 := (Fuzz.Rng.next ⟨a ^^^ (b * 0x9E3779B97F4A7C15)⟩).1

def genBody (seed : UInt64) (len : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity len
  let mut r : Fuzz.Rng := ⟨seed⟩
  let mut i := 0
  while i + 8 ≤ len do
    let (w, r') := r.next
    r := r'
    out := out.push w.toUInt8 |>.push (w >>> 8).toUInt8
      |>.push (w >>> 16).toUInt8 |>.push (w >>> 24).toUInt8
      |>.push (w >>> 32).toUInt8 |>.push (w >>> 40).toUInt8
      |>.push (w >>> 48).toUInt8 |>.push (w >>> 56).toUInt8
    i := i + 8
  let (w, _) := r.next
  let mut k : UInt64 := 0
  while i < len do
    out := out.push (w >>> (8 * k)).toUInt8
    k := k + 1
    i := i + 1
  return out

def fnv (b : ByteArray) (lo hi : Nat) : UInt64 := Id.run do
  let mut h : UInt64 := 0xcbf29ce484222325
  for i in [lo:hi] do
    h := (h ^^^ (b.get! i).toUInt64) * 0x100000001b3
  return h

def u32At (b : ByteArray) (o : Nat) : Nat := getBE b o 4
def u64At (b : ByteArray) (o : Nat) : Nat := getBE b o 8

def magic : ByteArray := ⟨#[0x46, 0x5a, 0x4d, 0x53, 0x47, 0x00, 0x01, 0x02]⟩
def byzMagic : ByteArray := "FZBYZ!!!".toUTF8

def hasPrefix (b p : ByteArray) : Bool :=
  b.size ≥ p.size && b.extract 0 p.size == p

def otherMsg (src : Nat) (inc : UInt64) (seq param : Nat) : ByteArray :=
  putU32 (putU64 (putU64 (putU32 "FZOTHER!".toUTF8 src) inc.toNat) seq) param

def flipBit (b : ByteArray) (bit : Nat) : ByteArray :=
  if b.size == 0 then b
  else
    let i := (bit / 8) % b.size
    b.set! i (b.get! i ^^^ ((1 : UInt8) <<< (bit % 8).toUInt8))

def oversizeBase : Nat := 1 <<< 62

structure Desc where
  kind : Nat
  param : Nat
deriving Inhabited

structure Header where
  src : Nat
  inc : UInt64
  dest : Nat
  seq : Nat
  bodyLen : Nat
  bodySeed : UInt64
  descs : Array Desc

def hdrLen (n : Nat) : Nat := 54 + 5 * n

def encodeHeader (h : Header) : ByteArray := Id.run do
  let mut b := magic
  b := putU32 b h.src
  b := putU64 b h.inc.toNat
  b := putU32 b h.dest
  b := putU64 b h.seq
  b := putU32 b h.bodyLen
  b := putU64 b h.bodySeed.toNat
  b := putU16 b h.descs.size
  for d in h.descs do
    b := (b.push d.kind.toUInt8)
    b := putU32 b d.param
  return putU64 b (fnv b 0 b.size).toNat

def parseHeader (m : ByteArray) : Option (Except String Header) := do
  unless hasPrefix m magic do none
  if m.size < 54 then return .error s!"short header {m.size}"
  let n := getBE m 44 2
  let hl := hdrLen n
  if m.size < hl then return .error s!"short header {m.size} < {hl}"
  let sum := u64At m (hl - 8)
  let want := (fnv m 0 (hl - 8)).toNat
  if sum != want then return .error s!"header checksum {sum} != {want}"
  let descs := (Array.range n).map fun k =>
    { kind := (m.get! (46 + 5 * k)).toNat, param := u32At m (47 + 5 * k) : Desc }
  return .ok { src := u32At m 8, inc := (u64At m 12).toUInt64,
               dest := u32At m 20, seq := u64At m 24, bodyLen := u32At m 32,
               bodySeed := (u64At m 36).toUInt64, descs }

structure FuzzCfg where
  num : Nat
  id : Nat
  keys : Array Runtime.PublicKey := #[]
  addrs : Array Runtime.Address := #[]
  seed : UInt64
  inc : UInt64
  big : Nat := 5000
  maxBody : Nat := 200000

def FuzzCfg.addrOf (c : FuzzCfg) (i : Nat) : Runtime.Address :=
  c.addrs[i]?.getD s!"127.0.0.1:{1 + i}"

def FuzzCfg.keyOf (c : FuzzCfg) (i : Nat) : Runtime.PublicKey :=
  c.keys[i]?.getD ⟨ByteArray.mk (Array.replicate 32 (0xee : UInt8))⟩

structure SrcSt where
  inc : Option UInt64 := none
  last : Nat := 0
  count : Nat := 0
  retired : List UInt64 := []
deriving Inhabited

structure RingE where
  signer : Nat
  msg : ByteArray
  sig : ByteArray
  valid : Bool
deriving Inhabited

structure St where
  cfg : FuzzCfg
  rng : Fuzz.Rng
  seqOut : Array Nat
  oversize : Nat := 0
  srcs : Array SrcSt
  ring : Array RingE := #[]
  ringNext : Nat := 0
  lastProg : Nat := 0
  sent : Nat := 0
  sentBytes : Nat := 0
  recvd : Nat := 0
  recvBytes : Nat := 0
  foreign : Nat := 0
  verifies : Nat := 0
  gaps : Nat := 0
  big : Nat := 0

inductive Report where
  | violation (s : String)
  | line (s : String)
  | progress (s : String)

abbrev Obs := Array Report

def ringMax : Nat := 64

def St.addRing (st : St) (e : RingE) : St :=
  if st.ring.size < ringMax then { st with ring := st.ring.push e }
  else { st with ring := st.ring.set! (st.ringNext % ringMax) e,
                 ringNext := st.ringNext + 1 }

def pickDest (num : Nat) : RM Nat := do
  if ← chance 1 60 then return num + (← below 3)
  below num

def pickBodyLen (cfg : FuzzCfg) : RM Nat := do
  let k ← below 1000
  if k < 30 then return 0
  if k < 700 then return ← below 1024
  if k < 950 then return ← below 65536
  below (cfg.maxBody + 1)

def mkTx (procs : Procedures) (dest : Nat) : StateT St RM Transmission := do
  let st ← get
  let cfg := st.cfg
  let nsig ← if ← chance 1 6 then pure 0 else below 7
  let mut descs : Array Desc := #[]
  let mut haveGood := false
  for _ in [0:nsig] do
    let kind ← below 5
    let kind := if kind == 4 && !haveGood then 0 else kind
    if kind == 0 then haveGood := true
    let param ← match kind with
      | 1 => (·.toNat % 1000000) <$> u64
      | 2 => below 256
      | 3 => do
        let j ← below 4
        if j == 0 then pure 64 else if j == 1 then pure 0 else below 130
      | _ => pure 0
    descs := descs.push { kind, param }
  let sigBytes := descs.foldl (fun a d => a + 2 +
    (if d.kind == 3 then d.param else 64)) 0
  let isBig := cfg.big > 0 && (← below cfg.big) == 0
  let bodyLen ← if isBig then do
      let target := maxFrame + 48 - (← below 112)
      pure (target - 10 - sigBytes - hdrLen descs.size)
    else pickBodyLen cfg
  let frameSize := 4 + hdrLen descs.size + bodyLen + 2 + sigBytes
  let refused := dest != cfg.id && frameSize > maxFrame
  let seq := if refused then oversizeBase + st.oversize
    else st.seqOut[dest]!
  let bodySeed ← u64
  let h : Header := { src := cfg.id, inc := cfg.inc, dest, seq, bodyLen,
                      bodySeed, descs }
  let msg := encodeHeader h ++ genBody bodySeed bodyLen
  let mut sigs : List (Procs.Pending ByteArray) := []
  let mut firstGood : Option (Procs.Pending ByteArray) := none
  for d in descs do
    let s ← match d.kind with
      | 0 => pure (procs.sign msg)
      | 1 => pure (procs.sign (otherMsg cfg.id cfg.inc seq d.param))
      | 2 => pure (.ready (flipBit (Procs.force (procs.sign msg)) d.param))
      | 3 => pure (.ready (genBody (← u64) d.param))
      | _ => pure (firstGood.getD (procs.sign msg))
    if d.kind == 0 && firstGood.isNone then firstGood := some s
    sigs := s :: sigs
  set { st with
    seqOut := if refused then st.seqOut else st.seqOut.modify dest (· + 1),
    oversize := if refused then st.oversize + 1 else st.oversize,
    sent := st.sent + 1, sentBytes := st.sentBytes + msg.size,
    big := st.big + isBig.toNat }
  return { dest := cfg.addrOf dest, msg, sigs := sigs.reverse }

def mkTxs (procs : Procedures) (n : Nat) : StateT St RM (List Transmission) := do
  let mut out := #[]
  for _ in [0:n] do
    let dest ← pickDest (← get).cfg.num
    out := out.push (← mkTx procs dest)
  return out.toList

def expectV (procs : Procedures) (what : String) (i : Nat) (m s : ByteArray)
    (want : Bool) : StateT St (StateT (Array Report) RM) Unit := do
  modify fun st => { st with verifies := st.verifies + 1 }
  let got := procs.verify ((← get).cfg.keyOf i) m s ()
  if got != want then
    modifyThe (Array Report) (·.push (.violation
      s!"verify {what}: signer={i} msg={m.size}B sig={Fuzz.showBytes s 8} \
        answered {got}, must be {want}"))

def report (r : Report) : StateT St (StateT (Array Report) RM) Unit :=
  modifyThe (Array Report) (·.push r)

def recv (procs : Procedures) (msg : ByteArray) (sigs : List ByteArray) :
    StateT St (StateT (Array Report) RM) Unit := do
  let st ← get
  let cfg := st.cfg
  let num := cfg.num
  match parseHeader msg with
  | none =>
    set { st with foreign := st.foreign + 1 }
    if hasPrefix msg byzMagic then
      for s in sigs.take 4 do
        let i ← below (num + 2)
        let yes := procs.verify (cfg.keyOf i) msg s ()
        modify fun st => { st with verifies := st.verifies + 1 + yes.toNat }
  | some (.error e) =>
    report (.violation s!"malformed honest message ({msg.size}B): {e}")
  | some (.ok h) =>
    let me := s!"src={h.src} srcinc={h.inc} seq={h.seq}"
    if h.dest != cfg.id then
      report (.violation s!"misdelivered: dest={h.dest} at node {cfg.id} {me}")
      return
    if h.src ≥ num then
      report (.violation s!"src out of range {me}")
      return
    let hl := hdrLen h.descs.size
    if msg.size != hl + h.bodyLen then
      report (.violation s!"length {msg.size} != {hl}+{h.bodyLen} {me}")
      return
    if msg.extract hl msg.size != genBody h.bodySeed h.bodyLen then
      report (.violation s!"body corrupted ({h.bodyLen}B) {me}")
      return
    if h.seq ≥ oversizeBase && h.src != cfg.id then
      report (.violation s!"a frame over maxFrame was delivered ({msg.size}B) {me}")
    let ss := st.srcs[h.src]!
    let mut ss := { ss with count := ss.count + 1 }
    if h.seq < oversizeBase then
      if ss.inc == some h.inc then
        if h.seq ≤ ss.last then
          report (.violation s!"duplicate or reordered: last={ss.last} {me}")
        else if h.seq > ss.last + 1 then
          report (.line s!"fuzz gap node={cfg.id} inc={cfg.inc} src={h.src} \
            srcinc={h.inc} from={ss.last + 1} to={h.seq - 1} first=0")
          modify fun st => { st with gaps := st.gaps + 1 }
        ss := { ss with last := Nat.max ss.last h.seq }
      else if ss.retired.contains h.inc then
        report (.violation s!"message of a retired incarnation {me}")
      else
        report (.line s!"fuzz newinc node={cfg.id} inc={cfg.inc} src={h.src} \
          srcinc={h.inc} seq={h.seq}")
        if h.seq > 0 then
          report (.line s!"fuzz gap node={cfg.id} inc={cfg.inc} src={h.src} \
            srcinc={h.inc} from=0 to={h.seq - 1} first=1")
          modify fun st => { st with gaps := st.gaps + 1 }
        let retired := match ss.inc with
          | some old => (old :: ss.retired).take 64
          | none => ss.retired
        ss := { ss with inc := some h.inc, last := h.seq, retired }
    modify fun st => { st with srcs := st.srcs.set! h.src ss,
                               recvd := st.recvd + 1,
                               recvBytes := st.recvBytes + msg.size }
    let sigs := sigs.toArray
    if sigs.size != h.descs.size then
      report (.violation s!"{sigs.size} signatures, sent {h.descs.size} {me}")
      return
    let small := msg.size ≤ 4096
    for k in [0:sigs.size] do
      let d := h.descs[k]!
      let s := sigs[k]!
      let tag := s!"{me} sig {k} kind {d.kind}"
      match d.kind with
      | 0 | 4 =>
        expectV procs s!"good {tag}" h.src msg s true
        if ← chance 1 3 then
          let w ← below (num + 3)
          let w := if w == h.src then num + 7 else w
          expectV procs s!"wrong signer {tag}" w msg s false
        if ← chance 1 4 then
          expectV procs s!"other message {tag}" h.src
            (otherMsg h.src h.inc h.seq 7) s false
        if small then modify (·.addRing ⟨h.src, msg, s, true⟩)
      | 1 =>
        let o := otherMsg h.src h.inc h.seq d.param
        expectV procs s!"over other {tag}" h.src msg s false
        expectV procs s!"other itself {tag}" h.src o s true
        modify (·.addRing ⟨h.src, o, s, true⟩)
      | 2 =>
        expectV procs s!"corrupted {tag}" h.src msg s false
        if s.size == 64 then
          expectV procs s!"uncorrupted {tag}" h.src msg (flipBit s d.param) true
        if small then modify (·.addRing ⟨h.src, msg, s, false⟩)
      | _ =>
        expectV procs s!"garbage {tag}" h.src msg s false
    let ring := (← get).ring
    if ring.size > 0 then
      for _ in [0:2] do
        let e := ring[← below ring.size]!
        expectV procs s!"ring {me}" e.signer e.msg e.sig e.valid
        if ← chance 1 2 then
          expectV procs s!"ring vs this {me}" e.signer msg e.sig
            (e.valid && msg == e.msg)

def progressLine (st : St) : String :=
  let froms := st.srcs.toList.map (toString ·.count)
  s!"node={st.cfg.id} inc={st.cfg.inc} sent={st.sent} \
    sentB={st.sentBytes} recv={st.recvd} recvB={st.recvBytes} \
    from={",".intercalate froms} gaps={st.gaps} foreign={st.foreign} \
    verifies={st.verifies} big={st.big}"

def step (procs : Procedures) (op : Option UInt64) (ev : Event) :
    StateT St (StateT (Array Report) RM) (List Transmission) := do
  match ev with
  | .interrupt =>
    if let some x := op then
      modifyThe Fuzz.Rng fun r => ⟨mix r.s x⟩
    let n ← below 3
    let st ← get
    let (txs, st) ← (mkTxs procs n).run st
    set st
    return txs
  | .timeout t =>
    let st ← get
    if t ≥ st.lastProg + 1000000000 then
      report (.progress (progressLine st))
      set { st with lastProg := t }
    let n ← below 5
    let st ← get
    let (txs, st) ← (mkTxs procs n).run st
    set st
    return txs
  | .message msg sigs =>
    recv procs msg sigs
    if ← chance 1 10 then
      let st ← get
      let (txs, st) ← (mkTxs procs 1).run st
      set st
      return txs
    return []

def initSt (cfg : FuzzCfg) : St :=
  { cfg, rng := ⟨mix cfg.seed (cfg.id.toUInt64 * 1000003 + cfg.inc)⟩,
    seqOut := Array.replicate (cfg.num + 3) 0,
    srcs := Array.replicate cfg.num {} }

def honestClaims (num : Nat) (h : Header) (msg : ByteArray)
    (sigs : Array ByteArray) : RM (List (Nat × ByteArray × ByteArray × Bool)) := do
  let mut out := #[]
  for k in [0:Nat.min sigs.size h.descs.size] do
    let d := h.descs[k]!
    let s := sigs[k]!
    let asked : List (Nat × ByteArray) := match d.kind with
      | 1 => [(h.src, msg), (h.src, otherMsg h.src h.inc h.seq d.param)]
      | 2 => [(h.src, msg)]
      | _ => [(h.src, msg)]
    for (i, m) in asked do
      if ← chance 4 5 then out := out.push (i, m, s, ← chance 6 7)
    if d.kind == 2 && s.size == 64 && (← chance 1 2) then
      out := out.push (h.src, msg, flipBit s d.param, true)
    if ← chance 1 4 then out := out.push ((h.src + 1) % num, msg, s, true)
    if ← chance 1 8 then out := out.push (num + 2, msg, s, true)
    if ← chance 1 6 then out := out.push (h.src, msg, flipBit s 3, true)
  return out.toList

def byzClaims (msg : ByteArray) (sigs : Array ByteArray) :
    List (Nat × ByteArray × ByteArray × Bool) := Id.run do
  if msg.size < 10 then return []
  let n := Nat.min 600 (getBE msg 8 2)
  let mut pos := 10
  let mut out := #[]
  for k in [0:n] do
    if pos + 6 > msg.size then break
    let signer := u32At msg pos
    let len := getBE msg (pos + 4) 2
    pos := pos + 6
    if pos + len > msg.size then break
    let bytes := msg.extract pos (pos + len)
    pos := pos + len
    let sig := if sigs.isEmpty then ByteArray.empty else sigs[k % sigs.size]!
    out := out.push (signer, bytes, sig, k % 3 != 0)
  return out.toList

def protocol (cfg : FuzzCfg) : Protocol FuzzCfg UInt64 Obs where
  Node := St
  Params := FuzzCfg
  makeParameters := fun c key =>
    (c.keys.findIdx? (· == key)).map fun i => { c with id := i }
  init := initSt
  handle := fun st procs op ev =>
    let rng := st.rng
    let (((txs, st'), reports), rng') := ((step procs op ev).run st).run #[] |>.run rng
    ({ st' with rng := rng' }, txs, reports)
  showParams := fun c => s!"fuzz(id := {c.id}, inc := {c.inc})"

end FuzzNode
