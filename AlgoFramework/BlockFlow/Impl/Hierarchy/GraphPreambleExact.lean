import BlockFlow.Impl.Hierarchy.GraphPreambleSize
import BlockFlow.Impl.Hierarchy.GraphInputExact
import BlockFlow.Impl.Hierarchy.ControlExact

/-! The raw endpoint and common-grid numerator request yields the
actual static hierarchy graph, exact public controls, and its
original tape and index. No semantic graph traversal is hidden
inside the source representation. -/
namespace BlockFlow.Impl.Hierarchy.GraphPreambleWords

open Engine Engine.Library MachineKit.Control Formalgo Formalgo.Lib.IR
open BlockFlow.Approx.Level

variable {N M : Nat} (G : Digraph N M)

theorem output_source {B r ell S C : Nat} (u : Fin M → Nat) (xs : List Nat) (i : Nat)
    (h : ControlWords.Adequate (N,M,B,r,ell,S,C)) :
    output (sourceInput G B r ell S C u xs i)=
      ((hierarchyStepsPlan N M B).value,C,ControlWords.sourceControl (N,M,B,r,ell,S,C),
        DriverWords.graph G (fun e => (2:ℚ)^(25*ell)*((u e:ℚ)/S)),xs,i) := by
  let x := sourceInput G B r ell S C u xs i
  have hc := ControlWords.output_source h
  change ControlWords.output (controlInput x)=_ at hc
  unfold output graphStage controlled
  rw [hc]
  change ((hierarchyStepsPlan N M B).value,C,ControlWords.sourceControl (N,M,B,r,ell,S,C),
      GraphInputWords.output (GraphInputWords.sourceInput G (2^(25*ell)) S u),xs,i)=_
  rw [GraphInputWords.output_source,Nat.cast_pow,Nat.cast_ofNat]

end BlockFlow.Impl.Hierarchy.GraphPreambleWords
