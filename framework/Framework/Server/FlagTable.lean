namespace Server.Flags

inductive Kind where
  | nat | int | str | float | bool

structure Flag (C : Type) where
  name : String
  kind : Kind
  help : String
  apply : C → String → Option C

def parseFloat (s : String) : Option Float := Id.run do
  let cs := s.toList
  let (neg, cs) := match cs with
    | '-' :: r => (true, r) | '+' :: r => (false, r) | r => (false, r)
  let intPart := cs.takeWhile Char.isDigit
  let cs := cs.drop intPart.length
  let (frac, cs) := match cs with
    | '.' :: r => let f := r.takeWhile Char.isDigit; (f, r.drop f.length)
    | r => ([], r)
  if intPart.isEmpty && frac.isEmpty then return none
  let (ex, cs) : Int × List Char := match cs with
    | c :: r =>
      if c == 'e' || c == 'E' then
        let (eneg, r) := match r with
          | '-' :: r => (true, r) | '+' :: r => (false, r) | r => (false, r)
        let d := r.takeWhile Char.isDigit
        let v : Int := (String.ofList d).toNat!
        (if d.isEmpty then
            (0, c :: r) else (if eneg then -v else v, r.drop d.length))
      else (0, c :: r)
    | [] => (0, [])
  unless cs.isEmpty do return none
  let mant := (String.ofList (intPart ++ frac)).toNat!
  let e : Int := ex - frac.length
  let m := Float.ofScientific mant (e < 0) e.natAbs
  return some (if neg then -m else m)

def parseBool : String → Option Bool
  | "1" | "t" | "T" | "true" | "TRUE" | "True" => some true
  | "0" | "f" | "F" | "false" | "FALSE" | "False" => some false
  | _ => none

namespace Flag

def nat {C} (name help : String) (set : C → Nat → C) : Flag C :=
  ⟨name, .nat, help, fun c v => (set c) <$> v.toNat?⟩

def int {C} (name help : String) (set : C → Int → C) : Flag C :=
  ⟨name, .int, help, fun c v => (set c) <$> v.toInt?⟩

def str {C} (name help : String) (set : C → String → C) : Flag C :=
  ⟨name, .str, help, fun c v => some (set c v)⟩

def float {C} (name help : String) (set : C → Float → C) : Flag C :=
  ⟨name, .float, help, fun c v => (set c) <$> parseFloat v⟩

def bool {C} (name help : String) (set : C → Bool → C) : Flag C :=
  ⟨name, .bool, help, fun c v => (set c) <$> parseBool v⟩

def lift {C D} (get : D → C) (put : D → C → D) (f : Flag C) : Flag D :=
  { f with apply := fun d v => (put d) <$> f.apply (get d) v }

end Flag

structure Config where
  num : Nat := 4
  timeout : Nat := 10
  port : Int := -1
  id : Int := -1
  addrbook : String := ""
  key : String := ""
  pubkeys : String := ""
  dialwait : Nat := 60
  outdir : String := "bench"
  chatty : Bool := false
  pool : Nat := 0
  profile : Bool := false
  unsafeMacs : Bool := false
  unsafeRsaRequests : Bool := false
  unsafeAcceptMacs : Bool := false
  unsafeDigestMacs : Bool := false
  rsaDir : String := "rsa"
  sparseClients : Bool := false
  eagerDial : Bool := false
  readers : Nat := 0
  readersSpinUs : Nat := 0
  lazyMacs : Bool := false
  poolRing : Nat := 0
  rsaRing : Nat := 0
  selfPrecheck : Bool := false
  ownvec : Nat := 0
  poolSpinUs : Nat := 0
  poolGraceUs : Nat := 20
  poolSpinners : Nat := 0
  poolHelp : Nat := 1
  poolEagerWake : Nat := 1
  clients : Nat := 0
  set : List String := []

def Config.replicaCount (c : Config) (num : Nat) : Nat :=
  if c.clients > 0 then num - c.clients else 0

def num : Flag Config :=
    .nat "num" "number of nodes (default 4)" fun c v => { c with num := v }
def timeout : Flag Config :=
  .nat "timeout"
    "if nonzero, always timeout after this many seconds (default 10)"
    fun c v => { c with timeout := v }
def port : Flag Config :=
    .int "port" "base local port number (default -1)" fun c v =>
    { c with port := v }
def id : Flag Config :=
    .int "id" "node ID (default -1)" fun c v => { c with id := v }
def addrbook : Flag Config :=
  .str "addrbook" "address book: a JSON list with one address per node id"
    fun c v => { c with addrbook := v }
def key : Flag Config :=
  .str "key"
    ("this node's private key: a file holding its 32-byte ed25519 seed as 64 "
    ++ "hex characters (required)") fun c v => { c with key := v }
def pubkeys : Flag Config :=
  .str "pubkeys"
    ("the nodes' public keys: a JSON list of 64-hex-character strings, entry "
    ++ "i node i's (required)") fun c v => { c with pubkeys := v }
def dialwait : Flag Config :=
  .nat "dialwait"
    "seconds to keep dialing a peer that is not listening yet (default 60)"
    fun c v => { c with dialwait := v }
def outdir : Flag Config :=
  .str "outdir" "directory for this node's output files (default \"bench\")"
    fun c v => { c with outdir := v }
def chatty : Flag Config :=
  .bool "chatty" "print every message and timeout (Lean server only)" fun c v =>
    { c with chatty := v }
def pool : Flag Config :=
  .nat "pool"
    "threads to sign and verify on (0 does both on the protocol thread)"
    fun c v => { c with pool := v }
def profile : Flag Config :=
  .bool "profile"
    ("write node<i>.prof, heap<i>.prof and alloc<i>.prof: what the protocol's "
    ++ "steps cost, and what it holds (Lean server only)") fun c v =>
      { c with profile := v }

def unsafe2014Warning : String :=
  "BENCHMARK-ONLY, UNVERIFIED, deliberately BFT-SMaRt 2014's security model " ++
  "(\"non-malicious Byzantine\"; reply keys anyone can compute; no " ++
  "transferable authentication) with deprecated primitives (RSA-1024, SHA-1, " ++
  "MD5, 1024-bit Diffie-Hellman), for a performance comparison only"

def unsafeMacs : Flag Config :=
  .bool "unsafe-macs"
    ("BFTSMART-COMPARE, default off; also LIVEBFT_UNSAFE_MACS=1: BFT-SMaRt "
    ++ "2014 (v0.8, useMACs = 1).  Replica links: HMAC-MD5 on every frame, "
    ++ "keys from 1024-bit Diffie-Hellman (RFC 2409, g = 2) whose exponents "
    ++ "are the replicas' RSA-1024 private keys and whose public values are "
    ++ "signed with SHA1withRSA, the secret through PBEWithMD5AndDES; and every "
    ++ "replica statement (pre-prepare, votes, checkpoints, view change, new "
    ++ "view) carries a MAC vector, one HMAC-MD5 a replica, each receiver "
    ++ "checking its own entry, received directly or in a forwarded "
    ++ "certificate.  Client links: HMAC-SHA1 on every frame under "
    ++ "PBEWithMD5AndDES(\"client:replica\"), a key anyone can compute.  "
    ++ "Replies unsigned (their link MAC only); requests unsigned too unless "
    ++ "--unsafe-rsa-requests; batch digests MD5; clients wait for f+1 "
    ++ "matching replies, as in every mode (and as the BFT-SMaRt client it is "
    ++ "compared with, changed to f+1).  The view change may be UNSAFE: a vector can verify "
    ++ "at some replicas and not at others, and Castro and Liskov's MAC-based "
    ++ "PBFT needed extra view-change acknowledgements for this, not added.  "
    ++ unsafe2014Warning)
    fun c v => { c with unsafeMacs := v }

def unsafeRsaRequests : Flag Config :=
  .bool "unsafe-rsa-requests"
    ("BFTSMART-COMPARE, with --unsafe-macs: clients sign every request with "
    ++ "SHA1withRSA, RSA-1024, and every replica verifies it (BFT-SMaRt 2014's "
    ++ "useSignatures = 1).  " ++ unsafe2014Warning)
    fun c v => { c with unsafeRsaRequests := v }

def unsafeAcceptMacs : Flag Config :=
  .bool "unsafe-accept-macs"
    ("BFTSMART-COMPARE (ACCEPTMAC), with --unsafe-macs (ignored otherwise), "
    ++ "given to every replica: MAC vectors only where BFT-SMaRt 2014 has "
    ++ "them, on commit votes (its ACCEPT), and kept on checkpoints, view "
    ++ "change and new view; pre-prepares and prepares (its PROPOSE and "
    ++ "WRITE) carry no vector, only the link MAC, their claimed signer "
    ++ "checked against the link's peer where received directly, not in a "
    ++ "forwarded certificate (default off).  " ++ unsafe2014Warning)
    fun c v => { c with unsafeAcceptMacs := v }

def unsafeDigestMacs : Flag Config :=
  .bool "unsafe-digest-macs"
    ("BFTSMART-COMPARE (DIGESTMAC), with --unsafe-macs (ignored otherwise), "
    ++ "given to every replica: a pre-prepare's MAC vector entries are "
    ++ "HMAC-MD5 of \"PPD1\" and the MD5 digest of the statement, not of its "
    ++ "bytes: one MD5 pass over the batch a signature, and a check, instead "
    ++ "of one a replica; rests on MD5's collision resistance, as 2014's MD5 "
    ++ "batch digest does (default off).  " ++ unsafe2014Warning)
    fun c v => { c with unsafeDigestMacs := v }

def rsaDir : Flag Config :=
  .str "rsa-dir"
    ("BFTSMART-COMPARE: --unsafe-macs' keys: rsa<entry>.der (this node's "
    ++ "PKCS#8 RSA-1024 key), rsapub.json and dh.json (default \"rsa\")")
    fun c v => { c with rsaDir := v }

def sparseClients : Flag Config :=
  .bool "sparse-clients"
    ("BFTSMART-COMPARE: a client node dials the replicas only, not the other "
    ++ "clients (default off: every node dials every node)")
    fun c v => { c with sparseClients := v }

def eagerDial : Flag Config :=
  .bool "eager-dial"
    ("dial every node at setup (default off: with clients, a node dials the "
    ++ "replicas at setup and the other nodes when it first sends them "
    ++ "something)")
    fun c v => { c with eagerDial := v }

def readersSpinUs : Flag Config :=
  .nat "readers-spin-us"
    ("LOOPMOVE: with --readers, how long the protocol thread looks for the "
    ++ "ingress thread's next batch before it sleeps, in µs (default 0)")
    fun c v => { c with readersSpinUs := v }

def poolRing : Flag Config :=
  .nat "pool-ring"
    ("POOLRING: how the protocol thread hands the pool its work: 0 as before "
    ++ "(default), 1 wakes deferred to the step's flush, 2 a C ring with "
    ++ "spinning workers, 3 as 2 with the signature's digest on the pool")
    fun c v => { c with poolRing := min v 3 }

def poolSpinUs : Flag Config :=
  .nat "pool-spin-us"
    ("POOLRING: with --pool-ring 2 or 3, how long a worker looks for a job "
    ++ "before it parks, in µs (default 0: park at once; v2/v3 had 1000)")
    fun c v => { c with poolSpinUs := v }

def poolGraceUs : Flag Config :=
  .nat "pool-grace-us"
    ("POOLRING: with --pool-ring 2 or 3, how long a job is queued before a "
    ++ "worker may take it, in µs (default 20; 0: at once)")
    fun c v => { c with poolGraceUs := v }

def poolSpinners : Flag Config :=
  .nat "pool-spinners"
    ("POOLRING: with --pool-ring 2 or 3, how many workers may spin for a job "
    ++ "at once; the others park at once (default 0: any number)")
    fun c v => { c with poolSpinners := v }

def poolHelp : Flag Config :=
  .nat "pool-help"
    ("POOLRING: with --pool-ring 2 or 3, 1 (default): the protocol thread makes "
    ++ "queued jobs while it waits for one a worker is making; 0: it only waits")
    fun c v => { c with poolHelp := v }

def poolEagerWake : Flag Config :=
  .nat "pool-eager-wake"
    ("POOLRING: with --pool-ring 2 or 3, 1 (default): a job queued while no "
    ++ "worker spins wakes one at once; 0: wakes wait for the step's flush")
    fun c v => { c with poolEagerWake := v }

def rsaRing : Flag Config :=
  .nat "rsa-ring"
    ("RSARING: with --unsafe-macs --unsafe-rsa-requests --pool N --pool-ring "
    ++ "2/3, requests' RSA checks on the ring: 1 queued by the protocol thread, "
    ++ "2 started by the ingress thread (--readers) as they arrive (default 0: "
    ++ "on the protocol thread)")
    fun c v => { c with rsaRing := v }

def selfPrecheck : Flag Config :=
  .bool "self-precheck"
    ("MD5V: with --unsafe-macs --lazy-macs, the node's own statements' MACs "
    ++ "checked by the loopback thread, off the protocol thread (default off)")
    fun c v => { c with selfPrecheck := v }

def ownvec : Flag Config :=
  .nat "ownvec"
    ("OWNVEC: with --unsafe-macs --lazy-macs, large statements' MAC vectors made "
    ++ "as parallel HMACs when signed and the own entry sealed (1); also their "
    ++ "link MACs in parallel (2) (default 0: off)")
    fun c v => { c with ownvec := v }

def readers : Flag Config :=
  .nat "readers"
    ("LOOPMOVE: read, frame and gate inbound connections on an ingress thread "
    ++ "(1; default 0: on the protocol thread, as before)")
    fun c v => { c with readers := v }

def lazyMacs : Flag Config :=
  .bool "lazy-macs"
    ("LAZYMAC: with --unsafe-macs, MAC vectors made by the egress thread, off "
    ++ "the protocol thread, and verification memoized (default off)")
    fun c v => { c with lazyMacs := v }

def clients : Flag Config :=
  .nat "clients"
    "the address book's last n entries are clients, the others replicas (default 0: every node a replica)"
    fun c v => { c with clients := v }

def runtimeFlags : List (Flag Config) :=
  [num, timeout, port, id, addrbook, key, pubkeys, dialwait, outdir, chatty,
   pool, profile, unsafeMacs, unsafeRsaRequests, unsafeAcceptMacs, unsafeDigestMacs,
   rsaDir, sparseClients, eagerDial, readers, readersSpinUs, lazyMacs,
   poolRing, poolSpinUs, poolGraceUs, poolSpinners, poolHelp,
   poolEagerWake, rsaRing, selfPrecheck, ownvec, clients]

inductive Stop where
  | help
  | error (msg : String)
  deriving Inhabited

def parseArgs {C} (table : List (Flag C)) (args : List String) (c : C)
    (set : List String := []) : Except Stop (C × List String) :=
  match hargs : args with
  | [] => .ok (c, set)
  | "--" :: _ => .ok (c, set)
  | a :: rest =>
    if !a.startsWith "-" || a == "-" then .ok (c, set) else
    let body := (if a.startsWith "--" then a.drop 2 else a.drop 1).toString
    let (name, val?) := match body.splitOn "=" with
      | [n] => (n, none)
      | n :: vs => (n, some ("=".intercalate vs))
      | [] => (body, none)
    if name == "h" || name == "help" then .error .help else
    let apply (f : Flag C) (v : String) : Except Stop C :=
      match f.apply c v with
      | some c' => .ok c'
      | none => .error (.error s!"invalid value \"{v}\" for flag -{name}")
    match table.find? (·.name == name) with
    | none => .error (.error s!"flag provided but not defined: -{name}")
    | some f =>
      match f.kind, val?, _hrest : rest with
      | .bool, v, _ => do
        parseArgs table rest (← apply f (v.getD "true")) (name :: set)
      | _, some v, _ => do parseArgs table rest (← apply f v) (name :: set)
      | _, none, v :: rest' => do
        parseArgs table rest' (← apply f v) (name :: set)
      | _, none, [] => .error (.error s!"flag needs an argument: -{name}")
termination_by args.length
decreasing_by all_goals (subst_vars; simp; try omega)

class HasRuntime (D : Type) where
  rt : D → Config
  setRt : D → Config → D

def runtimeFlagsOf {D} [HasRuntime D] : List (Flag D) :=
  runtimeFlags.map (Flag.lift HasRuntime.rt HasRuntime.setRt)

end Server.Flags
