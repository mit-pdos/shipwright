import ABC.AC.Main
import ABC.ABC.Main

open Runtime (NodeID PublicKey Address)

namespace ABCSmoke

abbrev Sig := ByteArray
abbrev Env := List (Address × Runtime.Message × List Sig)

def num : Nat := 4
def threshold : Nat := ABCCommon.quorum num

def dir : Runtime.Directory.Indexed :=
  (Runtime.Directory.Indexed.ofEntries? ((List.range num).toArray.map fun i =>
    ((⟨s!"key{i}".toUTF8⟩ : PublicKey), s!"node{i}"))).getD default

def tagged (tag : UInt8) (k : PublicKey) (msg : ByteArray) : ByteArray :=
  ByteArray.mk #[tag] ++ k.bytes ++ msg

def forge (tag : UInt8) (j : NodeID) (msg : ByteArray) : ByteArray :=
  tagged tag (dir.key! j) msg

def thresh (i : NodeID) : Async.Runtime.Threshold Sig :=
  { signShare := tagged 1 (dir.key! i),
    verifyShare := fun k msg s => { force := fun () => s == tagged 1 k msg },
    combine := fun msg shares =>
      let ids := shares.keys.filter fun k =>
        shares.get? k == some (tagged 1 k msg)
      if threshold ≤ ids.card then some (tagged 2 default msg) else none,
    verifyThreshold := fun msg ts =>
      { force := fun () => ts == tagged 2 default msg } }

def procs (i : NodeID) : Async.Runtime.Procedures Env Sig :=
  { sign := tagged 0 (dir.key! i),
    verify := fun k msg sig => { force := fun () => sig == tagged 0 k msg },
    hash := id,
    transmit := fun env dst msg sigs => env ++ [(dst, msg, sigs)],
    threshold := thresh i }

def qprocs (i : NodeID) : Async.Runtime.QueryProcedures Sig :=
  { sign := tagged 0 (dir.key! i),
    verify := fun k msg sig => { force := fun () => sig == tagged 0 k msg },
    hash := id, threshold := thresh i }

def run {P N C : Type} [Inhabited N]
    (prog : Async.Runtime.Program P N Env C Sig)
    (params : List P) (ctx : NodeID → C) (live : NodeID → Bool)
    (inject : Env) (fuel : Nat := 10000) : Array N := Id.run do
  let mut nodes := (params.map prog.init).toArray
  let mut queue : Env := inject
  for i in [0:num] do
    if live i then
      let (n', env) := prog.handle nodes[i]!
        { sys := procs i, env := [], ctx := ctx i, evt := .interrupt }
      nodes := nodes.set! i n'
      queue := queue ++ env
  for _ in [0:fuel] do
    match queue with
    | [] => break
    | (addr, msg, sigs) :: rest =>
      queue := rest
      match dir.idOfAddress? addr with
      | some dst =>
        if live dst then
          let (n', env) := prog.handle nodes[dst]!
            { sys := procs dst, env := [], ctx := ctx dst,
              evt := .message msg sigs }
          nodes := nodes.set! dst n'
          queue := queue ++ env
      | none => pure ()
  return nodes

def mark (b : Bool) : String := if b then "ok" else "WRONG"

def a : ByteArray := "value-a".toUTF8
def b : ByteArray := "value-b".toUTF8

def acParams : List ACAPI.Parameters :=
  (List.range num).map fun i => { dir, id := i }

def acCodec : Codec.Bytes ACMessage.Message := ACMessage.messageCodec

def byzantineSubmit (j : NodeID) (v : ByteArray) : Env :=
  let bytes := acCodec.enc (.submit j v)
  (List.range num).map fun dst =>
    (dir.address! dst, bytes,
      [forge 0 j bytes, forge 1 j (acCodec.enc (.target v))])

def checkSame (name : String) (live : NodeID → Bool) : IO Bool := do
  let (prog, queries) := ACMain.build (Env := Env) (LazySig := Sig)
  let nodes := run prog acParams
    (fun _ => ({ submit := fun () => some a } : ACAPI.Context)) live []
  let mut ok := true
  for i in [0:num] do
    if live i then
      let q := queries nodes[i]! { sys := qprocs i, evt := .interrupt }
      let confirmed := q.confirmed () == some a
      let detected := (q.detected ()).isNone
      IO.println (s!"ac {name}: node{i} confirmed {mark confirmed}" ++
        s!" no detection {mark detected}")
      unless confirmed && detected do ok := false
  return ok

def checkConflict : IO Bool := do
  let (prog, queries) := ACMain.build (Env := Env) (LazySig := Sig)
  let value (i : NodeID) : Option ByteArray :=
    if i == 0 then some a else if i == 1 then some b else none
  let live (i : NodeID) : Bool := i < 2
  let inject := byzantineSubmit 2 a ++ byzantineSubmit 2 b ++
    byzantineSubmit 3 b ++ byzantineSubmit 3 a
  let nodes := run prog acParams
    (fun i => ({ submit := fun () => value i } : ACAPI.Context)) live inject
  let forged := ACAPI.encodeProof
    { v1 := a, sig1 := forge 0 0 (acCodec.enc (.submit 0 a)),
      v2 := b, sig2 := forge 0 1 (acCodec.enc (.submit 0 b)) }
  let mut ok := true
  for i in [0:2] do
    let q := queries nodes[i]! { sys := qprocs i, evt := .interrupt }
    let confirmed := q.confirmed () == value i
    let detected := match q.detected () with
      | some F =>
        (F.map Prod.fst).mergeSort (· ≤ ·) == [2, 3] &&
          F.all fun (j, pf) => q.checkCulprit j pf
      | none => false
    let rejects := !q.checkCulprit 0 forged && !q.checkCulprit 1 forged
    IO.println (s!"ac conflict: node{i} confirmed {mark confirmed}" ++
      s!" detected {mark detected} rejects forgery {mark rejects}")
    unless confirmed && detected && rejects do ok := false
  return ok

def abcParams (leader : NodeID) : List ABCAPI.Parameters :=
  (List.range num).map fun i => { leader := leader, dir, id := i }

def proposal (i : NodeID) : ByteArray := s!"proposal-{i}".toUTF8

def checkHonestLeader (name : String) (live : NodeID → Bool) : IO Bool := do
  let (prog, queries) := ABCMain.build (Env := Env) (LazySig := Sig)
  let nodes := run prog (abcParams 0)
    (fun i => ({ propose := fun () => some (proposal i) } : ABCAPI.Context))
    live []
  let mut ok := true
  for i in [0:num] do
    if live i then
      let q := queries nodes[i]! { sys := qprocs i, evt := .interrupt }
      let decided := q.decided () == some (proposal 0)
      let detected := (q.detected ()).isNone
      IO.println (s!"abc {name}: node{i} decided the leader's value" ++
        s!" {mark decided} no detection {mark detected}")
      unless decided && detected do ok := false
  return ok

def abcCodec : Codec.Bytes ABCImplementation.Message :=
  (ABCImplementation.program (Env := Env) (LazySig := Sig)).codec

def dissemBytes (m : DissemMessage.Message) : ByteArray :=
  abcCodec.enc (.first (.first m))

def innerBytes (m : ACMessage.Message) : ByteArray :=
  abcCodec.enc (.first (.second m))

def outerBytes (m : ACMessage.Message) : ByteArray :=
  abcCodec.enc (.second m)

def byzantineSubmitAt (bytes : ACMessage.Message → ByteArray) (j : NodeID)
    (v : ByteArray) : Env :=
  let m := bytes (.submit j v)
  (List.range num).map fun dst =>
    (dir.address! dst, m, [forge 0 j m, forge 1 j (bytes (.target v))])

def byzantinePropose (dst : NodeID) (v : ByteArray) : Env :=
  let m := dissemBytes (.propose v)
  [(dir.address! dst, m, [forge 0 0 m])]

def checkEquivocation : IO Bool := do
  let (prog, queries) := ABCMain.build (Env := Env) (LazySig := Sig)
  let live (i : NodeID) : Bool := 2 ≤ i
  let submits (bytes : ACMessage.Message → ByteArray) : Env :=
    byzantineSubmitAt bytes 0 a ++ byzantineSubmitAt bytes 0 b ++
      byzantineSubmitAt bytes 1 b ++ byzantineSubmitAt bytes 1 a
  let inject := byzantinePropose 2 a ++ byzantinePropose 3 b ++
    submits innerBytes ++ submits outerBytes
  let nodes := run prog (abcParams 0)
    (fun i => ({ propose := fun () => some (proposal i) } : ABCAPI.Context))
    live inject
  let expect (i : NodeID) : ByteArray := if i == 2 then a else b
  let mut ok := true
  for i in [2:num] do
    let q := queries nodes[i]! { sys := qprocs i, evt := .interrupt }
    let decided := q.decided () == some (expect i)
    let detected := match q.detected () with
      | some F =>
        (F.map Prod.fst).mergeSort (· ≤ ·) == [0, 1] &&
          F.all fun (j, pf) => q.checkCulprit j pf
      | none => false
    IO.println (s!"abc equivocation: node{i} decided its value" ++
      s!" {mark decided} detected {mark detected}")
    unless decided && detected do ok := false
  return ok

end ABCSmoke

def main : IO UInt32 := do
  let mut ok := true
  unless ← ABCSmoke.checkSame "all live" (fun _ => true) do ok := false
  unless ← ABCSmoke.checkSame "node 3 crashed" (fun i => i != 3) do ok := false
  unless ← ABCSmoke.checkConflict do ok := false
  unless ← ABCSmoke.checkHonestLeader "honest leader" (fun _ => true) do
    ok := false
  unless ← ABCSmoke.checkHonestLeader "node 3 crashed" (fun i => i != 3) do
    ok := false
  unless ← ABCSmoke.checkEquivocation do ok := false
  IO.println (if ok then "ok" else "MISMATCH")
  return (if ok then 0 else 1)
