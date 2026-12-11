import Framework.Server.Crypto
import Framework.Server.Flags

namespace Server.Keygen

structure Config where
  num : Nat := 4
  outdir : String := "keys"

def table : List (Flags.Flag Config) := [
  .nat "num" "number of nodes (default 4)" fun c v => { c with num := v },
  .str "outdir" "directory for node<i>.key and pub.json (default \"keys\")"
    fun c v => { c with outdir := v }]

def main (args : List String) : IO Unit := do
  let (cfg, _) ← Flags.parse "keygen" table args {}
  let dir := System.FilePath.mk cfg.outdir
  IO.FS.createDirAll dir
  let mut pubs : Array String := #[]
  for i in [0:cfg.num] do
    let seed ← IO.getRandomBytes 32
    let pub := Crypto.ed25519PublicKey seed
    unless pub.size == 32 do
      throw <| IO.userError s!"keygen: no public key of node {i}'s seed"
    IO.FS.writeFile (dir / s!"node{i}.key") (Crypto.toHex seed ++ "\n")
    pubs := pubs.push s!"  \"{Crypto.toHex pub}\""
  IO.FS.writeFile (dir / "pub.json") s!"[\n{",\n".intercalate pubs.toList}\n]\n"
  IO.println s!"keygen: {cfg.num} keys in {cfg.outdir}: node<i>.key, pub.json"

end Server.Keygen

def main (args : List String) : IO Unit := Server.Keygen.main args
