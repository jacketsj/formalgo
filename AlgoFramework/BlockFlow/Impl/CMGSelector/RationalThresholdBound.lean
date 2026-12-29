import BlockFlow.Impl.CMGSelector.RationalEnergyBound
import BlockFlow.Impl.CMGSelector.Method

/-!
# Width of the threshold classification scans

The centered coordinate has the same denominator at every visited
vertex. Its square is a fixed-depth expression; the near-side mass
adds original degree amounts on their common grid. Far and sign
classification only collect indices and do not create numerical sums.
-/

namespace BlockFlow.Impl.CMGSelector

open Engine BlockFlow.Spec BlockFlow.Gen

variable {n D F U M N H J K W R : ℕ}

-- Sketch: Centering and one squaring fit the supplied width.
-- The two comparisons use these checked scalar operands, and the
-- mass addition retains the original degree denominator.
theorem nearStep_bound (d p : Fin n → ℚ) (μ radius : ℚ) (reflect : Bool)
    (acc : ℚ × List (Fin n)) (v : Fin n)
    (hd : GridBound D M (d v)) (hp : GridBound F N (p v)) (hμ : GridBound U H μ)
    (ha : GridBound D J acc.1) (hD : 0 < D) (hF : 0 < F) (hU : 0 < U)
    (hK : J+M ≤ K) (hW : gridWidth D K ≤ W)
    (hSq : 4*gridWidth (centerGrid F U) (N+H)+1 ≤ W)
    (hRadius : RatWidth W radius) (hz : RatWidth W 0) :
    WidthBounded W (nearStep d p μ 0 radius reflect acc v)
      (fun out => GridBound D (J+M) out.1) := by
  unfold nearStep
  let C := gridWidth (centerGrid F U) (N+H)
  have hC : C ≤ W := by dsimp [C]; omega
  have hCU : 0 < centerGrid F U := Nat.mul_pos hF hU
  refine ((centered_bound p μ reflect v hp hμ hF hU).widen hC).bind fun q hq => ?_
  have hqw : RatWidth C q := gridWidth_of hq hCU
  refine (fixedMul hqw hqw hC).bind fun sq hs => ?_
  refine (fixedLe hz (hqw.mono hC) le_rfl).bind fun _ _ => ?_
  refine (fixedLe (hs.mono hSq) hRadius le_rfl).bind fun _ _ => ?_
  split
  · exact ((gridAdd ha hd hD hK).widen hW).bind fun mass hm => RatBounded.pure hm
  · exact RatBounded.pure (ha.mono dvd_rfl (by omega))

-- Sketch: One exact centered square feeds the two Boolean tests.
theorem farStep_bound (p : Fin n → ℚ) (μ threshold : ℚ) (reflect : Bool)
    (acc : List (Fin n)) (v : Fin n) (hp : GridBound F N (p v)) (hμ : GridBound U H μ)
    (hF : 0 < F) (hU : 0 < U)
    (hSq : 4*gridWidth (centerGrid F U) (N+H)+1 ≤ W)
    (hThreshold : RatWidth W threshold) (hz : RatWidth W 0) :
    WidthBounded W (farStep p μ 0 threshold reflect acc v) (fun _ => True) := by
  unfold farStep
  let C := gridWidth (centerGrid F U) (N+H)
  have hC : C ≤ W := by dsimp [C]; omega
  have hCU : 0 < centerGrid F U := Nat.mul_pos hF hU
  refine ((centered_bound p μ reflect v hp hμ hF hU).widen hC).bind fun q hq => ?_
  have hqw : RatWidth C q := gridWidth_of hq hCU
  refine (fixedMul hqw hqw hC).bind fun sq hs => ?_
  refine (fixedLe hz (hqw.mono hC) le_rfl).bind fun _ _ => ?_
  exact (fixedLe hThreshold (hs.mono hSq) le_rfl).bind fun _ _ => RatBounded.pure trivial

-- Sketch: The sign branch only compares the checked centered value.
theorem signStep_bound (p : Fin n → ℚ) (μ : ℚ) (reflect : Bool)
    (acc : CutLists n) (v : Fin n) (hp : GridBound F N (p v)) (hμ : GridBound U H μ)
    (hF : 0 < F) (hU : 0 < U)
    (hC : gridWidth (centerGrid F U) (N+H) ≤ W) (hz : RatWidth W 0) :
    WidthBounded W (signStep p μ 0 reflect acc v) (fun _ => True) := by
  unfold signStep
  refine ((centered_bound p μ reflect v hp hμ hF hU).widen hC).bind fun q hq => ?_
  exact (fixedLe ((gridWidth_of hq (Nat.mul_pos hF hU)).mono hC) hz le_rfl).bind
    fun _ _ => RatBounded.pure trivial

-- Sketch: At prefix j the near-mass sum has magnitude at most jM.
-- The active-list length gives a uniform scan width.
theorem nearScan_bound (d p : Fin n → ℚ) (μ radius : ℚ) (reflect : Bool)
    (active : List (Fin n)) (hd : ∀ v, GridBound D M (d v))
    (hp : ∀ v, GridBound F N (p v)) (hμ : GridBound U H μ)
    (hD : 0 < D) (hF : 0 < F) (hU : 0 < U) (hlen : active.length ≤ R)
    (hW : gridWidth D (R*M) ≤ W)
    (hSq : 4*gridWidth (centerGrid F U) (N+H)+1 ≤ W)
    (hRadius : RatWidth W radius) (hz : RatWidth W 0) :
    WidthBounded W (active.foldlM (nearStep d p μ 0 radius reflect) (0,[]))
      (fun out => GridBound D (R*M) out.1) := by
  have h := RatBounded.foldCount (P := OpWidth W)
    (inv := fun j (acc : ℚ × List (Fin n)) => GridBound D (j*M) acc.1)
    R 0 active (by simpa using hlen)
    (fun j hj acc v ha => (nearStep_bound d p μ radius reflect acc v (hd v)
      (hp v) hμ ha hD hF hU (by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)) hW hSq hRadius hz).mono
      (fun out ho => by simpa [Nat.add_mul] using ho))
    (a := (0,[])) (by exact GridBound.zero _ _)
  exact h.mono fun out ho => ho.mono dvd_rfl (by simpa using Nat.mul_le_mul_right M hlen)

-- Sketch: Far-side classification has no scalar state.
theorem farScan_trace (p : Fin n → ℚ) (μ threshold : ℚ) (reflect : Bool)
    (active : List (Fin n)) (hp : ∀ v, GridBound F N (p v)) (hμ : GridBound U H μ)
    (hF : 0 < F) (hU : 0 < U)
    (hSq : 4*gridWidth (centerGrid F U) (N+H)+1 ≤ W)
    (hThreshold : RatWidth W threshold) (hz : RatWidth W 0) :
    RatWidthTrace W (active.foldlM (farStep p μ 0 threshold reflect) []) :=
  RatTrace.fold (inv := fun _ => True)
    (fun acc v _ => (farStep_bound p μ threshold reflect acc v (hp v) hμ hF hU hSq hThreshold hz).1)
    (fun _ _ _ _ _ => trivial) trivial active

-- Sketch: The sign split also carries only index lists.
theorem signScan_trace (p : Fin n → ℚ) (μ : ℚ) (reflect : Bool)
    (active : List (Fin n)) (hp : ∀ v, GridBound F N (p v)) (hμ : GridBound U H μ)
    (hF : 0 < F) (hU : 0 < U) (hC : gridWidth (centerGrid F U) (N+H) ≤ W)
    (hz : RatWidth W 0) :
    RatWidthTrace W (active.foldlM (signStep p μ 0 reflect) ⟨[],[]⟩) :=
  RatTrace.fold (inv := fun _ => True)
    (fun acc v _ => (signStep_bound p μ reflect acc v (hp v) hμ hF hU hC hz).1)
    (fun _ _ _ _ _ => trivial) trivial active

end BlockFlow.Impl.CMGSelector
