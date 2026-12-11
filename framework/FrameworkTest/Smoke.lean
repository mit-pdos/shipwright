import FrameworkTest.LatchMain

open Runtime (NodeID)
open LatchMain

abbrev Env := List (Runtime.Address × Runtime.Message)
abbrev Sig := Unit

def procs : Runtime.Procedures Env Sig :=
  { sign := fun _ => (), verify := fun _ _ _ => { force := fun () => true }, hash := id,
    transmit := fun env dst msg _ => env ++ [(dst, msg)],
    clock := fun () => 0 }

def qprocs : Runtime.QueryProcedures Sig :=
  { sign := fun _ => (), verify := fun _ _ _ => { force := fun () => true }, hash := id }

def write (v : Option Bool) : LatchAPI.Context := { write := fun () => v }

def ctx (v1 v2 v3 vk : Option Bool) :=
  ({ first := ({ pp := write v1, p := write v2, c := write v3 } :
      JoinProgram3.X3 _ _ _),
     second := ({ iter := [0, 2], kctx := fun _ => write vk } :
         JoinProgram.MapContext Nat _) } :
    JoinProgram2Sum.X2 _ _)

def main : IO UInt32 := do
  let (prog, queries) := build (Env := Env) (LazySig := Sig)
  let p : LatchAPI.Parameters := { user := 1, id := 1 }
  let mut node := prog.init (((p, p), p), p)
  let mut ok := true
  let steps :=
      [(ctx (some true) none (some true) (some true), Runtime.Event.interrupt),
                (ctx (some false) (some false) none none,
                    Runtime.Event.interrupt),
                (ctx (some false) (some false) (some false) (some false),
                    Runtime.Event.timeout 5)]
  let expect := [[true, false, true, true, false, true],
                 [false, false, true, true, false, true],
                 [false, false, true, true, false, true]]
  for ((c, ev), want) in steps.zip expect do
    let (node', env) :=
        prog.handle node { sys := procs, env := [], ctx := c, evt := ev }
    node := node'
    let q := queries node { sys := qprocs, evt := .interrupt }
    let got := [q.first.pp.busy (), q.first.p.busy (), q.first.c.busy (),
                (q.second.fn 0).busy (), (q.second.fn 1).busy (),
                  (q.second.fn 2).busy ()]
    let owner := q.first.pp.owner ()
    IO.println s!"busy {got} owner {owner} sent {env.length}"
    unless got == want && owner && env.isEmpty do ok := false
  let (zprog, zqueries) := zeroExtensionBuild (Env := Env) (LazySig := Sig)
  let member : ZeroExtensionProgram.Record LatchAPI.Parameters NodeID :=
    { members := Runtime.Directory.empty, role := .inl { user := 1, id := 1 } }
  let zero : ZeroExtensionProgram.Record LatchAPI.Parameters NodeID :=
    { members := Runtime.Directory.empty, role := .inr 1 }
  let mut zm := zprog.init member
  let mut zz := zprog.init zero
  for (v, ev) in [(some true, Runtime.Event.interrupt),
      (some false, Runtime.Event.timeout 3),
      (some false, Runtime.Event.interrupt)] do
    let (zm', envm) :=
        zprog.handle zm { sys := procs, env := [], ctx := write v, evt := ev }
    let (zz', envz) :=
        zprog.handle zz { sys := procs, env := [], ctx := write v, evt := ev }
    zm := zm'
    zz := zz'
    let qm := zqueries zm { sys := qprocs, evt := .interrupt }
    let qz := zqueries zz { sys := qprocs, evt := .interrupt }
    let busy := qm.map (·.busy ())
    IO.println s!"zero: member busy {busy} zero node query {qz.isSome}"
    let want := match ev with
      | .timeout _ => some true
      | _ => some (v == some true)
    unless busy == want && qz.isNone && zz.isNone && envm.isEmpty &&
        envz.isEmpty do ok := false
  IO.println (if ok then "ok" else "MISMATCH")
  return (if ok then 0 else 1)
