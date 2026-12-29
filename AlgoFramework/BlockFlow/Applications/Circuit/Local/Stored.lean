import BlockFlow.Applications.Circuit.Local.FamilyAt
import BlockFlow.Applications.Circuit.Local.Final.Provider
import BlockFlow.Ipm.Nonlinear.Cache.Live.Canonical
import BlockFlow.Ipm.Nonlinear.Words.Runtime.Answer
import BlockFlow.Block.Law

/-! # Stored nonlinear trials for circuit costs
For every adaptive call, fix a common grid, derive the grouped response
and install the absolute F estimate. These two providers are mathematical
observations. The trial loop updates the packed integer state.
-/
namespace BlockFlow.Applications.Circuit.Local.Stored
open Engine BlockFlow.Spec BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Cache.Live BlockFlow.Ipm.Nonlinear.Words.Runtime
open BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup
open Rbcd Rbcd.Budget

variable {n m J K : ℕ} (P : Partition m J K) (N : Network n m)
  (C : ∀ B,BlockCost P.block B)

/-- Include even unused gates in the precision calculation. -/
def bound := max 1 (Finset.univ.sup fun B =>
  max (C B).circuit.size (Finset.univ.sup fun j : Fin (C B).circuit.size =>
    (C B).circuit.dag.degrees[j.val]))

theorem covers (B : Fin K) :
    (C B).circuit.size ≤ bound P C ∧
    ∀ j : Fin (C B).circuit.size, (C B).circuit.dag.degrees[j.val] ≤ bound P C := by
  have h := (Finset.le_sup (f:=fun B =>
    max (C B).circuit.size (Finset.univ.sup fun j : Fin (C B).circuit.size =>
      (C B).circuit.dag.degrees[j.val])) (Finset.mem_univ B)).trans (le_max_right 1 _)
  exact ⟨(le_max_left _ _).trans h, fun j =>
    (Finset.le_sup (f:=fun j : Fin (C B).circuit.size => (C B).circuit.dag.degrees[j.val])
      (Finset.mem_univ j)).trans ((le_max_right _ _).trans h)⟩

variable (p : Prepared P.block C)
  {d : Problem (problem P N C)} {q : ℝ} {overlap k : ℕ} (c : Call d q overlap)
  (hk : BlockWidth (problem P N C) k)

noncomputable def response (k : ℕ) :=
  familyResponseAt P N C p c k (bound P C) (storedTolerance c k)
    (Cache.Data.canonical c.saddle) (Cache.State.canonical c.saddle)

theorem grouped (hk : BlockWidth (problem P N C) k) :
    GroupedImplementation c k (storedTolerance c k) (response P N C p c k) :=
  family_grouped P N C p c k (bound P C) _ _ _ (le_max_left _ _)
    (storedTolerance_pos c k hk) (fun B => (covers P C B).1) (fun B => (covers P C B).2)
    (Cache.Data.canonical_rep c.saddle) (fun r v _ _ => Cache.State.canonical_rep c.saddle r v)

noncomputable def installed : CallSetup.Local c hk :=
  mount c hk (response P N C p c k) (slots c.saddle)
    (answer c.saddle (denominator c hk) (response P N C p c k))
    (Final.provider P N C p c (bound P C) (denominator c hk)
      (FinalCheck.toleranceHalf (reference c hk)/4)) (grouped P N C p c hk)

theorem ready : (installed P N C p c hk).Ready := by
  let l := installed P N C p c hk
  refine mount_ready c hk _ _ _ _ (grouped P N C p c hk) (answer_read c _ _) ?_
  exact Final.provider_accurate_grid P N C p c (t:=l.trial) (layout:=l.layout)
    (bound P C) (denominator c hk) (sample c hk) (residual c hk)
    (le_max_left _ _) (fun B => (covers P C B).1) (fun B => (covers P C B).2)

noncomputable def family (d : Problem (problem P N C)) (a : ℕ) :
    CallSetup.Family d a (Block.width (problem P N C)) where
  provide c := installed P N C p c (Block.width _)
  ready c := ready P N C p c (Block.width _)

end BlockFlow.Applications.Circuit.Local.Stored
