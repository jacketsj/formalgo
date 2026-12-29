import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.Stored
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.EdgeCosts
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.HighPowers

set_option linter.all false

/-! # Applications of the stored-trial solver
Each reduction uses its original cost and certificate comparison.
All calls use the same stored solver on the original directed graph.
-/
namespace Formalgo.Algorithms.BlockConvexFlow
open BlockFlow BlockFlow.Applications

namespace Stored
variable {I : BlockInstance} {f₀ : Fin I.m → ℝ} {L ε δ : ℝ}
    (h : Valid I f₀ L ε δ) (a : ℕ)

noncomputable def flows :=
  (solve h a).map (Option.map Ipm.Driver.ExitResult.flow)

theorem law : FlowLaw I ε δ a (flows h a) :=
  projectLaw h a _ (failure h a) (certified h a)

end Stored

section Powers
variable {n m J K r : ℕ} {N : Network n m} {P : Partition m J K}
    {ε δ : ℝ} (x : Request N ε δ) (W : Weights P r) {p : ℕ}

theorem storedWeightedPowers (hp : 1 ≤ p) (a : ℕ) :
    Optimizes N (W.energy N p) ε δ a (Stored.flows (validPowers x W hp) a) := by
  have law := Stored.law (validPowers x W hp) a
  refine ⟨law.failure,?_⟩
  intro f hf
  obtain ⟨_,hc⟩ := law.certified hf
  exact ⟨hc.1,(W.compare N hp x.relative.1.le hc).2⟩

variable (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)

theorem storedLinearCost (a : ℕ) :
    Optimizes N (fun f => ∑ e, w e * f e) ε δ a
      (Stored.flows (validPowers x (diagonal w hw) (p := 1) le_rfl) a) := by
  have law := Stored.law (validPowers x (diagonal w hw) (p := 1) le_rfl) a
  refine ⟨law.failure,?_⟩
  intro f hf
  obtain ⟨_,hc⟩ := law.certified hf
  exact ⟨hc.1,(linear_cost N w hw x.relative.1.le hc).2⟩

theorem storedQuadraticCost (a : ℕ) :
    Optimizes N (fun f => ∑ e, (w e * (f e - N.lower e)) ^ 2) ε δ a
      (Stored.flows (validPowers x (diagonal w hw) (p := 2) (by decide)) a) := by
  have law := Stored.law (validPowers x (diagonal w hw) (p := 2) (by decide)) a
  refine ⟨law.failure,?_⟩
  intro f hf
  obtain ⟨_,hc⟩ := law.certified hf
  exact ⟨hc.1,(quadratic_cost N w hw x.relative.1.le hc).2⟩

end Powers

open Scaling Scaling.Piecewise Engine
variable {n m J K : ℕ} {N : Network n m} {P : Partition m J K}
    {F : BaseFamily P} {p : ℕ} {L ε : ℝ}

noncomputable def PowerInput.storedQuery (x : PowerInput N F p L ε) (a : ℕ) (r : ℝ) :=
  if hr : 0 < r then (Stored.flows (x.valid hr) a).map (fun out => out.getD x.start)
  else PMF.pure x.start

/-- The scaled power guarantee has no additive term. -/
theorem storedHighPowers (x : PowerInput N F p L ε) (lower upper : ℝ) (a : ℕ)
    (hl : 0 < lower)
    (hb : (sInf (Search.costSet N.Feasible (F.loads N) p)) ^ (1 / (p : ℝ)) ∈
      Set.Icc lower upper) :
    Almost (searchWith x x.storedQuery lower upper a)
      (fun f => N.Feasible f ∧ ∀ g, N.Feasible g →
        ∑ B, (F.loads N f B) ^ p ≤ (1 + ε) * ∑ B, (F.loads N g B) ^ p)
      (ENNReal.ofReal (1 / max 2 (m : ℝ) ^ a)) := by
  apply highPowers_of_query x lower upper a x.storedQuery _ hl hb
  intro b r hr
  rw [PowerInput.storedQuery,dif_pos hr]
  exact x.query_of_flowLaw b r hr _ (Stored.law (x.valid hr) b)

end Formalgo.Algorithms.BlockConvexFlow
