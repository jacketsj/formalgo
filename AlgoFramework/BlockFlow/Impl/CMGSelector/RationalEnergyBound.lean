import BlockFlow.Impl.CMGSelector.RationalMomentBound
import BlockFlow.Spec.RationalFixedBound

/-!
# Width of the centered energy scan

Every centered coordinate uses the same mean and thus the same
product denominator. Squaring and weighting combine this denominator
a constant number of times, and the sparse energy accumulators sum
on that shared grid.
-/

namespace BlockFlow.Impl.CMGSelector

open Engine BlockFlow.Spec BlockFlow.Gen

variable {n D F U M N H J K R : ℕ}

/-- Common denominator of centered coordinates. -/
def centerGrid (F U : ℕ) : ℕ := F*U

/-- Common denominator of weighted squared deviations. -/
def energyGrid (D F U : ℕ) : ℕ := (centerGrid F U)^2*D

/-- Magnitude allowance for a weighted squared deviation. -/
def energyTerm (M N H : ℕ) : ℕ := (N+H)^2*M

/-- Full scan magnitude also covers center, square and weight
operands, even when the active list is empty. -/
def energyMass (M N H R : ℕ) : ℕ := (R+1)*energyTerm M N H + (N+H)^2 + N+H+M

-- Sketch: Center by the shared mean; reflecting it just negates
-- the already bounded coordinate.
theorem centered_bound (p : Fin n → ℚ) (μ : ℚ) (reflect : Bool) (v : Fin n)
    (hp : GridBound F N (p v)) (hμ : GridBound U H μ)
    (hF : 0 < F) (hU : 0 < U) :
    WidthBounded (gridWidth (centerGrid F U) (N+H)) (centered p μ 0 reflect v)
      (GridBound (centerGrid F U) (N+H)) := by
  let C := centerGrid F U
  have hC : 0 < C := Nat.mul_pos hF hU
  have hp' : GridBound C N (p v) := hp.mono (dvd_mul_right _ _) le_rfl
  have hm' : GridBound C H μ := hμ.mono (dvd_mul_left _ _) le_rfl
  unfold centered
  refine (gridSub hp' hm' hC le_rfl).bind fun q hq => ?_
  split
  · exact (gridSub (GridBound.zero C 0) hq hC (by simp)).mono (fun _ h => by simpa only [Nat.zero_add] using h)
  · exact RatBounded.pure hq

-- Sketch: One weighted square has the common energy grid and fixed
-- magnitude allowance. Both accumulators retain that grid; the
-- negative-side test only determines whether to add the same term.
theorem energyStep_bound (d p : Fin n → ℚ) (μ : ℚ) (acc : ℚ × ℚ) (v : Fin n)
    (hd : GridBound D M (d v)) (hp : GridBound F N (p v)) (hμ : GridBound U H μ)
    (ha : GridBound (energyGrid D F U) J acc.1 ∧ GridBound (energyGrid D F U) J acc.2)
    (hD : 0 < D) (hF : 0 < F) (hU : 0 < U)
    (hK : J+energyTerm M N H ≤ K) (hC : N+H ≤ K)
    (hSq : (N+H)^2 ≤ K) (hM : M ≤ K) :
    WidthBounded (gridWidth (energyGrid D F U) K) (energyStep d p μ 0 acc v)
      (fun out => GridBound (energyGrid D F U) (J+energyTerm M N H) out.1 ∧
        GridBound (energyGrid D F U) (J+energyTerm M N H) out.2) := by
  let C := centerGrid F U
  let E := energyGrid D F U
  have hE : 0 < E := by unfold E energyGrid centerGrid; positivity
  have hCE : C ∣ E := by unfold E energyGrid; rw [pow_two]; exact
    (dvd_mul_right C C).trans (dvd_mul_right _ _)
  have hC2E : C*C ∣ E := by unfold E energyGrid; rw [pow_two]; exact dvd_mul_right _ _
  have hDE : D ∣ E := by unfold E energyGrid; exact dvd_mul_left _ _
  have hq0 := hp.mono ((dvd_mul_right F U).trans hCE) le_rfl
  have hμ0 := hμ.mono ((dvd_mul_left U F).trans hCE) le_rfl
  unfold energyStep
  refine (widthBounded_ask _ (.sub (p v) μ)
    ⟨gridWidth_of (hq0.mono dvd_rfl (by omega : N ≤ K)) hE,
      gridWidth_of (hμ0.mono dvd_rfl (by omega : H ≤ K)) hE⟩ rfl).bind fun q hq' => ?_
  subst q
  have hq : GridBound C (N+H) (p v-μ) :=
    (hp.mono (dvd_mul_right _ _) le_rfl).sub (hμ.mono (dvd_mul_left _ _) le_rfl)
  have hqw := gridWidth_of (hq.mono hCE hC) hE
  refine (widthBounded_ask _ (.mul (p v-μ) (p v-μ)) ⟨hqw,hqw⟩ rfl).bind fun sq hsq => ?_
  subst sq
  have hsq : GridBound (C*C) ((N+H)^2) ((p v-μ)*(p v-μ)) := by
    simpa [pow_two] using hq.mul hq
  refine (widthBounded_ask _ (.mul (d v) ((p v-μ)*(p v-μ)))
    ⟨gridWidth_of (hd.mono hDE hM) hE,gridWidth_of (hsq.mono hC2E hSq) hE⟩ rfl).bind
    fun weight hw => ?_
  subst weight
  have hw : GridBound E (energyTerm M N H) (d v*((p v-μ)*(p v-μ))) := by
    have h := hd.mul hsq
    rw [mul_comm D, ← pow_two, mul_comm M] at h
    exact h
  refine (gridAdd ha.1 hw hE hK).bind fun total htotal => ?_
  refine (fixedLe (gridWidth_of (GridBound.zero E K) hE) hqw le_rfl).bind fun nonneg _ => ?_
  split
  · exact RatBounded.pure ⟨htotal,ha.2.mono dvd_rfl (by omega)⟩
  · exact (gridAdd ha.2 hw hE hK).bind fun neg hneg => RatBounded.pure ⟨htotal,hneg⟩

-- Sketch: At the j-th vertex both energy sums have magnitude
-- bounded by j times the fixed weighted-square allowance.
theorem energyScan_bound (d p : Fin n → ℚ) (μ : ℚ) (active : List (Fin n))
    (hd : ∀ v, GridBound D M (d v)) (hp : ∀ v, GridBound F N (p v)) (hμ : GridBound U H μ)
    (hD : 0 < D) (hF : 0 < F) (hU : 0 < U) (hlen : active.length ≤ R) :
    WidthBounded (gridWidth (energyGrid D F U) (energyMass M N H R))
      (active.foldlM (energyStep d p μ 0) (0,0))
      (fun out => GridBound (energyGrid D F U) (energyMass M N H R) out.1 ∧
        GridBound (energyGrid D F U) (energyMass M N H R) out.2) := by
  let E := energyGrid D F U
  let I := energyTerm M N H
  let K := energyMass M N H R
  have hbound (j : ℕ) (hj : j ≤ R+1) : j*I ≤ K := by
    change j*I ≤ (R+1)*I + (N+H)^2 + N+H+M
    have h := Nat.mul_le_mul_right I hj
    omega
  have hC : N+H ≤ K := by unfold K energyMass; omega
  have hSq : (N+H)^2 ≤ K := by unfold K energyMass; omega
  have hM : M ≤ K := by unfold K energyMass; omega
  have h := RatBounded.foldCount (P := OpWidth (gridWidth E K))
    (inv := fun j (acc : ℚ × ℚ) => GridBound E (j*I) acc.1 ∧ GridBound E (j*I) acc.2)
    R 0 active (by simpa using hlen)
    (fun j hj acc v ha => (energyStep_bound d p μ acc v (hd v) (hp v) hμ ha hD hF hU
      (by change j*I+I ≤ K; rw [← Nat.succ_mul]; exact hbound (j+1) (by omega))
      hC hSq hM).mono (fun out ho => by simpa [Nat.add_mul] using ho))
    (a := (0,0)) (by exact ⟨GridBound.zero _ _,GridBound.zero _ _⟩)
  exact h.mono fun out ho =>
    ⟨ho.1.mono dvd_rfl (by simpa using hbound active.length (by omega)),
      ho.2.mono dvd_rfl (by simpa using hbound active.length (by omega))⟩

end BlockFlow.Impl.CMGSelector
