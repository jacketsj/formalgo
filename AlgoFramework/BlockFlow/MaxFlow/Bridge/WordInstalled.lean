import BlockFlow.MaxFlow.Bridge.WordCertificate
import BlockFlow.Impl.CMGGame.LocalNodeRegion
import BlockFlow.Impl.CMGGame.LocalNodeLive
import BlockFlow.Impl.Finite.StageWords.Controller.NumericalCode

/-! # The installed public max-flow word machine

Use the compact local game, sparse hierarchy, fixed-grid retry
and physical search in the same program. Choose the two guard
coefficients once from the compiled step's metric certificate.
No callback or per-instance program is supplied by the caller.
-/
namespace BlockFlow.MaxFlow.WordFlow.Installed
open Engine MachineKit.Control BlockFlow.Impl.CMGGame BlockFlow.Impl.Hierarchy
open BlockFlow.Impl.Finite.Outer.StageWords.Controller

def graph := GraphMachine.output LocalNodeWords.output
noncomputable def graphRegion : VerifiedRegion graph :=
  GraphMachine.region LocalNodeWords.region LocalNodeWords.node_live

theorem guards : ∃ D d, StepMetric (Refine.output graph) D d :=
  NumericalController.installedMetric_exists graph graphRegion

noncomputable def coeff := guards.choose
noncomputable def degree := guards.choose_spec.choose
theorem metric : StepMetric (Refine.output graph) coeff degree :=
  guards.choose_spec.choose_spec

noncomputable def call : Call := NumericalController.output graph coeff degree
noncomputable def search : VerifiedRegion call :=
  NumericalController.installedRegion graph graphRegion coeff degree

theorem compiled :
    ∃ K : Nat, (Formalgo.tdWordRAM MachineKit.Portable.wordArithmetic).SolvableWithin
      ⟨fun (x : Raw) (y : Return.Output) => y = WordFlow.output call x⟩
      (fun x => K * total (charge search.plan) x) :=
  WordFlow.compiled search

theorem sound (P : Input) (a C : Nat) (xs : List (Fin 2)) (o : P.MaxFlowResult)
    (h : answer P call a C xs = some o) : P.MaxFlowSolved o :=
  WordFlow.sound P call a C xs o h

theorem certified (h : GraphMachine.CompactReplay LocalNodeWords.output)
    (p : ∀ a, SearchPrice search a) : Certified call :=
  certify LocalNodeWords.node_live h coeff degree metric search p

end BlockFlow.MaxFlow.WordFlow.Installed
