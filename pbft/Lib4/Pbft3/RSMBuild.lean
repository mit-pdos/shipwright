import Lib4.Pbft3.RSMGenRoot
import Framework.Std.Program.ProgramExt

namespace RSMMain

def execStep {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :
    StepBox Env LazySig A.Machine A.Operation A.Result :=
  buildStepRLXKM A init0

@[inline]
def build {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :
    Runtime.Program
        (ReplicationServiceAPI.Parameters RSMImplementation.Private A.Machine)
        (Node LazySig A.Machine A.Result) Env
        (ReplicationServiceAPI.Context A.Operation) LazySig ×
      Runtime.QueryHandler (Node LazySig A.Machine A.Result) LazySig
        (ReplicationServiceAPI.Query A.Operation A.Result) :=
  ({ init := (treeBuild (Env := Env) (LazySig := LazySig) A init0).1.init,
     handle := fun node input => ((execStep A init0).fn node input).1 },
   (treeBuild (Env := Env) (LazySig := LazySig) A init0).2)

theorem build_eq_treeBuild {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :
    build (Env := Env) (LazySig := LazySig) A init0 = treeBuild A init0 :=
  ProgramExt.program_ext rfl
    (fun node input => congrArg Prod.fst (buildStepRLXKM_eq A init0 node input))
    (fun _ _ => rfl)

def runStep {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :
    StepBox Env LazySig A.Machine A.Operation A.Result :=
  { fn := fun node input =>
      ((build (Env := Env) (LazySig := LazySig) A init0).1.handle node input,
       (build (Env := Env) (LazySig := LazySig) A init0).2 node
         { sys := { sign := input.sys.sign, verify := input.sys.verify,
                    hash := input.sys.hash },
           evt := input.evt }),
    dummy := 0 }

theorem runStep_eq {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :
    runStep (Env := Env) (LazySig := LazySig) A init0 = execStep A init0 := by
  have hf : (runStep (Env := Env) (LazySig := LazySig) A init0).fn =
      (execStep A init0).fn := by
    funext node input
    show ((build A init0).1.handle node input, (build A init0).2 node _) = _
    rw [build_eq_treeBuild]
    exact (buildStepRLXKM_eq A init0 node input).symm
  have hd : (execStep (Env := Env) (LazySig := LazySig) A init0).dummy = 0 := rfl
  revert hf hd
  generalize execStep (Env := Env) (LazySig := LazySig) A init0 = s
  intro hf hd
  cases s
  simp only at hf hd
  simp only [runStep, ← hf, hd]

@[csimp]
theorem runStep_eq_impl : @runStep = @execStep := by
  funext Env LazySig A _ _ init0
  exact runStep_eq A init0

end RSMMain
