import Framework.NodeRuntime

namespace Server

def intn (g : StdGen) (n : Nat) : Nat × StdGen := randNat g 0 (n - 1)

def showKey (k : Runtime.PublicKey) : String :=
  String.ofList (k.toHex.toList.take 8)

end Server
