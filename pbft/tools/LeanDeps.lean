import Lean
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Lib4 }, { module := `Framework },
    { module := `FrameworkTest }] {} (loadExts := false)
  let names := env.header.moduleNames
  let out ← IO.FS.Handle.mk args[0]! .write
  let gr ← IO.FS.Handle.mk args[1]! .write
  for i in [:names.size] do
    let imps := env.header.moduleData[i]!.imports.map (toString ·.module)
    gr.putStrLn s!"{names[i]!}: {" ".intercalate imps.toList}"
  for i in [:names.size] do
    let m := names[i]!
    unless (`Lib4).isPrefixOf m || (`Framework).isPrefixOf m ||
        (`FrameworkTest).isPrefixOf m do
      continue
    let mut used : Std.HashSet String := {}
    for c in env.header.moduleData[i]!.constNames do
      let some ci := env.find? c | continue
      for u in ci.getUsedConstantsAsSet do
        let mut cands : Array String := #[]
        for start in [u, privateToUserName u] do
          let mut n := start
          while !n.isAnonymous do
            if let some j := env.getModuleIdxFor? n then
              cands := cands.push (toString names[j.toNat]!)
            n := n.getPrefix
        if cands.size > 0 && cands[0]! != toString m then
          used := used.insert ("|".intercalate cands.toList)
    out.putStrLn s!"{m}: {" ".intercalate used.toList}"
