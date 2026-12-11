import Framework.NoPanic
import Lean

open Lean

namespace GenRegistry

initialize decatLeafExt : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (· ++ ·) #[] }

initialize cachedSideExt : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (· ++ ·) #[] }

initialize registerBuiltinAttribute {
    name := `decat_leaf
    descr := "a leaf codec's in-place decoder or encoder (DecAt.Spec / DecAt.ESpec), for derive_codec"
    add := fun decl _ _ => modifyEnv (decatLeafExt.addEntry · decl) }

initialize registerBuiltinAttribute {
    name := `cached_side
    descr := "a side condition of an optimized compiled twin, for derive_cached"
    add := fun decl _ _ => modifyEnv (cachedSideExt.addEntry · decl) }

def decatLeaves (env : Environment) : Array Name := decatLeafExt.getState env
def cachedSides (env : Environment) : Array Name := cachedSideExt.getState env

end GenRegistry
