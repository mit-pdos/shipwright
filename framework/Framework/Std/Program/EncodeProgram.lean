import Framework.Codec

namespace EncodeProgram

def encode {M M' : Type} (menc : M → M') (benc : M' → _root_.Codec.BytesT)
    (msg : M) : _root_.Codec.BytesT :=
  benc (menc msg)

def decode {M M' : Type} (mdec : M' → Option M)
    (bdec : _root_.Codec.BytesT → Option M') (data : _root_.Codec.BytesT) :
    Option M :=
  let omsg := bdec data
  match omsg with
  | some v => mdec v
  | none => none

def codec {M M' : Type} (mcodec : _root_.Codec.Codec M M')
    (bcodec : _root_.Codec.Bytes M') : _root_.Codec.Bytes M :=
  ⟨encode mcodec.enc bcodec.enc, decode mcodec.dec bcodec.dec⟩

def handle {N E M M' C L : Type} (mcodec : _root_.Codec.Codec M M')
    (handle : _root_.Codec.Bytes M → Runtime.Handler N E C L)
    (codec : _root_.Codec.Bytes M') : Runtime.Handler N E C L :=
  fun (node : N) (input : Runtime.Input E C L) =>
    handle (EncodeProgram.codec mcodec codec) node input

def program {P N E M M' C L : Type} (mcodec : _root_.Codec.Codec M M')
    (prog : ProgramCodec.ProgramT P N E M C L) :
    ProgramCodec.ProgramT P N E M' C L :=
  { init := prog.init, empty := prog.empty, handle := EncodeProgram.handle
      mcodec prog.handle }

end EncodeProgram
