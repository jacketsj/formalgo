import BlockFlow.Impl.CMGPrep.RationalIncidenceBound
import BlockFlow.Spec.GridWidthBounds
import BlockFlow.Spec.RationalFixedBound

/-!
# Width of prepared game degree tables

The original capacity grid is retained by the incidence scan,
masking, padding and parent-volume sum. The padding constant is
integral, so no extra denominator is introduced by it.
-/

namespace BlockFlow.Impl.CMGPrep

open Engine BlockFlow.Spec BlockFlow.Gen

variable {n m D M : ℕ}

/-- Magnitude allowance for either actual or padded degrees. -/
def degreeMass (m M : ℕ) : ℕ := m*(2*M)+1

/-- Common query magnitude allowance including parent volume. -/
def weightsMass (n m M : ℕ) : ℕ := (n+1)*degreeMass m M

/-- Prepared degree and total fields on the original grid. -/
structure Weights.Bound (D M : ℕ) (m : ℕ) (w : Weights ℚ n) : Prop where
  actual : ∀ v, GridBound D (degreeMass m M) (w.actual v)
  padded : ∀ v, GridBound D (degreeMass m M) (w.padded v)
  total : GridBound D (weightsMass n m M) w.total

-- Sketch: The weighted-degree scan preserves the original grid.
-- Padding selects one of two checked grid values. The total
-- is a same-grid sum of at most n masked degrees.
theorem weightsM_bound (G : Digraph n m) (c : Fin m → ℚ) (P : Fin n → ℕ)
    (parent : Fin n → Bool) (hc : ∀ e, GridBound D M (c e)) (hD : 0 < D) :
    WidthBounded (gridWidth D (weightsMass n m M)) (weightsM G c P parent)
      (Weights.Bound D M m) := by
  let J := degreeMass m M
  let K := weightsMass n m M
  have hJ : J ≤ K := by unfold K weightsMass; exact Nat.le_mul_of_pos_left _ (by omega)
  have hm : m*(2*M) ≤ J := by unfold J degreeMass; omega
  have h1 : 1 ≤ J := by unfold J degreeMass; omega
  have hn : n*J ≤ K := by unfold K weightsMass; exact Nat.mul_le_mul_right _ (by omega)
  unfold weightsM
  refine ((degreeM_bound G c (selectedEdge G P parent) hc hD).widen
    (gridWidth_le le_rfl (hm.trans hJ))).bind fun d hd => ?_
  have hzero := gridWidth_of (GridBound.zero D K) hD
  have hone := (GridBound.one D).mono dvd_rfl (h1.trans hJ)
  refine (widthBounded_ask _ (.const 0) hzero rfl).bind fun z hz => ?_
  subst z
  refine (widthBounded_ask _ (.const 1) (gridWidth_of hone hD) rfl).bind fun o ho => ?_
  subst o
  have ha (v : Fin n) : GridBound D J (if parent v then d v else 0) := by
    split
    · exact (hd v).mono dvd_rfl hm
    · exact GridBound.zero _ _
  have hp (v : Fin n) : WidthBounded (gridWidth D K)
      (pad (1:ℚ) (if parent v then d v else 0)) (GridBound D J) := by
    unfold pad
    refine (fixedLe (gridWidth_of ((ha v).mono dvd_rfl hJ) hD) (gridWidth_of hone hD) le_rfl).bind
      fun small _ => ?_
    cases small
    · exact RatBounded.pure (ha v)
    · exact RatBounded.pure ((GridBound.one D).mono dvd_rfl h1)
  refine (RatBounded.gather (by exact GridBound.zero D J) hp).bind fun padded hp' => ?_
  have ht := gridSum (List.finRange n) (fun v => if parent v then d v else 0) ha hD
  refine (ht.widen (gridWidth_le le_rfl (by simpa using hn))).bind fun total htotal => ?_
  refine RatBounded.pure ⟨ha,hp',?_,⟩
  exact htotal.mono dvd_rfl (by simpa using hn)

end BlockFlow.Impl.CMGPrep
