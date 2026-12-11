import PB.Main
import PB.LB.Main

open Runtime (NodeID PublicKey Address)

namespace PBSmoke

abbrev Sig := ByteArray
abbrev Env := List (Address × Runtime.Message × List Sig)

def num : Nat := 4
def sender : NodeID := 1
def threshold : Nat := PBAPI.quorum num

def dir : Runtime.Directory.Indexed :=
  (Runtime.Directory.Indexed.ofEntries? ((List.range num).toArray.map fun i =>
    ((⟨s!"key{i}".toUTF8⟩ : PublicKey), s!"node{i}"))).getD default

def tagged (tag : UInt8) (k : PublicKey) (msg : ByteArray) : ByteArray :=
  ByteArray.mk #[tag] ++ k.bytes ++ msg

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
    (params : List P) (ctx : Bool → C) (live : NodeID → Bool)
    (fuel : Nat := 10000) : Array N := Id.run do
  let mut nodes := (params.map prog.init).toArray
  let mut queue : Env := []
  for i in [0:num] do
    if live i then
      let (n', env) := prog.handle nodes[i]!
        { sys := procs i, env := [], ctx := ctx (i == sender),
          evt := .interrupt }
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
            { sys := procs dst, env := [], ctx := ctx false,
              evt := .message msg sigs }
          nodes := nodes.set! dst n'
          queue := queue ++ env
      | none => pure ()
  return nodes

def params : List PBAPI.Parameters :=
  (List.range num).map fun i => { sender, dir, id := i }

def scenarios : List (String × (NodeID → Bool) × Bool) :=
  [("all live", fun _ => true, true), ("node 3 crashed", fun i => i != 3, true),
   ("nodes 2, 3 crashed", fun i => i != 2 && i != 3, false)]

def mark (b : Bool) : String := if b then "ok" else "WRONG"

def v : ByteArray := "value".toUTF8
def p : ByteArray := "proof".toUTF8

def checkPB (name : String) (live : NodeID → Bool) (quorum : Bool) :
    IO Bool := do
  let (prog, queries) := PBMain.build (Env := Env) (LazySig := Sig)
  let nodes := run prog params
    (fun s => ({ propose := fun () => if s then some (v, p) else none } :
      PBAPI.Input)) live
  let mut ok := true
  for i in [0:num] do
    let q := queries nodes[i]! { sys := qprocs i, evt := .interrupt }
    let echoed := q.echoed () == if live i then some (v, p) else none
    let cert := match q.cert () with
      | some (v', p', ts) =>
        i == sender && quorum && v' == v && p' == p && q.verifyCert v p ts
      | none => !(i == sender && quorum)
    IO.println s!"pb {name}: node{i} echoed {mark echoed} cert {mark cert}"
    unless echoed && cert do ok := false
  return ok

def checkLB (name : String) (live : NodeID → Bool) (quorum : Bool) :
    IO Bool := do
  let (prog, queries) := LBMain.build (Env := Env) (LazySig := Sig)
  let codec := (LBImplementation.program (Env := Env) (LazySig := Sig)).codec
  let lbParams := params.map fun q =>
    ({ sender := q.sender, dir := q.dir, id := q.id } : LBAPI.Parameters)
  let nodes := run prog lbParams
    (fun s => ({ propose := fun () => if s then some v else none } :
      LBAPI.Context)) live
  let ts1Ok (ts1 : ByteArray) := (thresh 0).verifyThreshold
      (codec.enc (.first (.propose v ByteArray.empty))) ts1 ()
  let ts2Ok (ts1 ts2 : ByteArray) :=
    (thresh 0).verifyThreshold (codec.enc (.second (.propose v ts1))) ts2 ()
  let mut ok := true
  for i in [0:num] do
    let q := queries nodes[i]! { sys := qprocs i, evt := .interrupt }
    let lock := match q.lock () with
      | some (v', ts1) => live i && quorum && v' == v && ts1Ok ts1
      | none => !(live i && quorum)
    let cert := match q.cert () with
      | some (v', ts1, ts2) =>
        i == sender && quorum && v' == v && ts1Ok ts1 && ts2Ok ts1 ts2
      | none => !(i == sender && quorum)
    IO.println s!"lb {name}: node{i} lock {mark lock} cert {mark cert}"
    unless lock && cert do ok := false
  return ok

end PBSmoke

def main : IO UInt32 := do
  let mut ok := true
  for (name, live, quorum) in PBSmoke.scenarios do
    unless ← PBSmoke.checkPB name live quorum do ok := false
    unless ← PBSmoke.checkLB name live quorum do ok := false
  IO.println (if ok then "ok" else "MISMATCH")
  return (if ok then 0 else 1)
