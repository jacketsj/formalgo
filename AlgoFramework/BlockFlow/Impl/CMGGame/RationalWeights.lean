import BlockFlow.Impl.CMGGame.Weights
import BlockFlow.Impl.CMGPrep.RationalWeights

/-!
# Rational game preparation and balance

Weight preparation retains the same scalar tables and Boolean
positivity bits. The shared threshold and each later balance scan
use only basic rational operations.
-/

namespace BlockFlow.Impl.CMGGame

open Engine BlockFlow.Spec

variable {n m : ℕ} (G : Digraph n m)

/-- Prepared scalar tables and exact structural flags. -/
structure Prepared.RatRep (a : Prepared ℚ n) (b : Prepared ℝ n) : Prop where
  weights : CMGPrep.Weights.RatRep a.weights b.weights
  zero : ScalarRep a.zero b.zero
  threshold : ScalarRep a.threshold b.threshold
  positive : a.positive = b.positive

-- Sketch: The weight tables are related by their sparse preparation
-- theorem. Shared constants, division, and positivity comparisons
-- retain the related threshold and equal mask.
theorem prepareWeights_rat {c : Fin m → ℚ} {d : Fin m → ℝ} (hc : IndexedRep ScalarRep c d)
    (P : Fin n → ℕ) (parent : Fin n → Bool) (T : ℕ) :
    RatLink Prepared.RatRep (prepareWeights G c P parent T) (prepareWeights G d P parent T) := by
  unfold prepareWeights
  refine (CMGPrep.weightsM_rat G hc P parent).bind fun a b h => ?_
  refine (ratLink_const 0).bind fun z w hz => ?_
  refine (ratLink_const (6 * T)).bind fun t u ht => ?_
  refine (ratLink_div h.total ht).bind fun th uh hth => ?_
  have hpos : ∀ v, RatLink Eq
      (do let nonpos : Bool ← Method.ask (R := OpRet ℚ) (.le (a.actual v) z); pure !nonpos)
      (do let nonpos : Bool ← Method.ask (R := OpRet ℝ) (.le (b.actual v) w); pure !nonpos) := by
    intro v
    exact (ratLink_le (h.actual v) hz).bind_eq fun (_ : Bool) => RatLink.pure rfl
  exact (RatLink.gather rfl hpos).bind fun pa pb hp => RatLink.pure ⟨h, hz, hth, hp.eq⟩

-- Sketch: Balance uses a sum over one shared mask. Related terms
-- yield a related mass and hence the same threshold comparison.
theorem balancedM_rat {a : Prepared ℚ n} {b : Prepared ℝ n} (h : Prepared.RatRep a b)
    (removed : Fin n → Bool) : RatLink Eq (balancedM a removed) (balancedM b removed) := by
  unfold balancedM
  have hm : ∀ v, ScalarRep (if removed v then a.weights.actual v else a.zero)
      (if removed v then b.weights.actual v else b.zero) :=
    fun v => related_ite (removed v = true) (h.weights.actual v) h.zero
  exact (ratLink_sumFold (List.finRange n) h.zero hm).bind fun x y hxy => ratLink_le h.threshold hxy

-- Sketch: Positivity is stored as the same Boolean, so all local
-- active-list filters read identical input flags.
theorem Prepared.RatRep.active {a : Prepared ℚ n} {b : Prepared ℝ n} (h : Prepared.RatRep a b)
    (parent removed : Fin n → Bool) : activeBit a parent removed = activeBit b parent removed := by
  funext v; simp [activeBit, h.positive]

end BlockFlow.Impl.CMGGame
