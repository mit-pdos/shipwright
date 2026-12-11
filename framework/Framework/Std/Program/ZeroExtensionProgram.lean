import Framework.Std.Program.ProgramBuilder
import Framework.Directory

open Runtime (PublicKey)

namespace ZeroExtensionProgram

structure Record (PP Pub : Type) where
  members : Runtime.Directory
  role : PP ⊕ Pub

def Record.member? {PP Pub : Type} (r : Record PP Pub) : Option PP :=
  match r.role with
  | .inl p => some p
  | .inr _ => none

abbrev Node (N : Type) := Option (Runtime.Directory × N)

def restrict (d : Runtime.Directory) (p : PublicKey → Bool) :
    Runtime.Directory :=
  { keys := d.keys.filter (fun k => p k = true),
    addr := ⟨fun k => d.addr ⟨k.1, (Finset.mem_filter.1 k.2).1⟩, fun a b h =>
        Subtype.ext (by have := d.addr.injective h; simpa using this)⟩ }

def filterVerify (F : Finset PublicKey) (v : Runtime.Verifier) :
    Runtime.Verifier :=
  fun k m s => if k ∈ F then v k m s else { force := fun () => false }

def filterSys {E L : Type} (F : Finset PublicKey)
    (sys : Runtime.Procedures E L) : Runtime.Procedures E L :=
  { sys with verify := filterVerify F sys.verify }

def filterCrypto {L : Type} (F : Finset PublicKey)
    (sys : ProgramQuery.Cryptography L) : ProgramQuery.Cryptography L :=
  { sys with verify := filterVerify F sys.verify }

section
variable {PP Pub N E M C L Q : Type}

def init (init : Runtime.Initializer PP N) (r : Record PP Pub) : Node N :=
  match r.role with
  | .inl p => some (r.members, init p)
  | .inr _ => none

def handle (handle : Codec.Bytes M → Runtime.Handler N E C L)
    (codec : Codec.Bytes M) : Runtime.Handler (Node N) E C L :=
  fun node input =>
    match node with
    | some (d, n) =>
      let r := handle codec n { input with sys := filterSys d.keys input.sys }
      (some (d, r.1), r.2)
    | none => (none, input.env)

def iface (iface : Codec.Bytes M → N → ProgramQuery.Input L → Q)
    (codec : Codec.Bytes M) (node : Node N) (input : ProgramQuery.Input L) :
    Option Q :=
  match node with
  | some (d, n) =>
    some (iface codec n { input with sys := filterCrypto d.keys input.sys })
  | none => none

@[inline]
def leaf (l : ProgramBuilder.Leaf PP N E M C L Q) :
    ProgramBuilder.Leaf (Record PP Pub) (Node N) E M C L (Option Q) :=
  { pp0 := { members := Runtime.Directory.empty, role := .inl l.pp0 },
    init := init l.init,
    empty := fun _ _ => false,
    handle := handle l.handle,
    iface := iface l.iface,
    codec := l.codec }

end

end ZeroExtensionProgram
