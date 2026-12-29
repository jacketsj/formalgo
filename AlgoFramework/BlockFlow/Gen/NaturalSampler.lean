import Engine.NaturalMassTreePlan
import BlockFlow.Impl.SumTree

/-! The integer sum-tree query realizes the original threshold rule
for weights stored over any common positive denominator. Padding adds
zero mass, and rounding a positive real ticket upwards to its integer
numerator preserves the paper's `(prefix,prefix+weight]` convention. -/

namespace BlockFlow.Gen.NaturalSampler
open BlockFlow.Spec BlockFlow.Impl Engine.NaturalMassTree Finset

/-- Padded integer weight function. -/
def padded {n : Nat} (w : Fin n → Nat) (j : Nat) : Nat := if h : j<n then w ⟨j,h⟩ else 0

theorem padded_prefix {n : Nat} (w : Fin n → Nat) {σ : ℝ} (k : Nat) :
    (mass (padded w) 0 k : ℝ)/σ = prefixSum (fun j => (w j : ℝ)/σ) k := by
  rw [← STPrefix_eq_prefixSum]
  unfold mass STPrefix
  push_cast
  rw [sum_div]
  apply sum_congr rfl
  intro j _
  simp only [zero_add]
  unfold STLeafVal padded
  split <;> simp

/-- The compiled selector's sentinel (and any padded leaf) decodes as
idle. This is the exact original threshold selector at the decoded
integer weights and cap. -/
theorem select_eq_threshold {n D B N h : Nat} [NeZero D] (hB : 0 < B)
    (t : List Nat) (w : Fin n → Nat) (hN : N=2^h) (hn : n≤N) (hsize : 2*N≤t.length)
    (hv : Valid t (padded w) h 1 0) {σ : ℝ} (hσ : 0 < σ) (x : Fin D) :
    let k := select (h,N,t,B,D,x.val)
    (if hk : k<n then some (⟨k,hk⟩ : Fin n) else none) =
      Gen.Selection.select D ((B : ℝ)/σ) (fun j => (w j : ℝ)/σ) x := by
  classical
  intro k
  let u := ticket B D x.val
  let wr : Fin n → ℝ := fun j => (w j : ℝ)/σ
  let uR := ((x.val : ℝ)+1)*((B : ℝ)/σ)/D
  have hD : 0 < D := NeZero.pos _
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hwr (j : Fin n) : 0 ≤ wr j := div_nonneg (Nat.cast_nonneg _) hσ.le
  have he (m : Nat) : u ≤ mass (padded w) 0 m ↔ uR ≤ prefixSum wr m := by
    change ticket B D x.val ≤ _ ↔ _
    rw [ticket_le_iff hB hD,← padded_prefix (σ := σ)]
    unfold uR
    rw [div_le_iff₀ hDr,← mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hσ]
    rw [mul_comm (mass (padded w) 0 m : ℝ) (D : ℝ)]
    exact_mod_cast Iff.rfl
  have hlt (m : Nat) : mass (padded w) 0 m < u ↔ prefixSum wr m < uR := by
    simpa only [not_le] using not_congr (he m)
  have hs := select_spec (h,N,t,B,D,x.val) (padded w) hN hv hsize
  change (k=N ∧ mass (padded w) 0 N < u) ∨
    (k<N ∧ mass (padded w) 0 k < u ∧ u ≤ mass (padded w) 0 (k+1)) at hs
  rw [BlockFlow.Spec.select_eq_draw (div_pos (by exact_mod_cast hB) hσ) wr hwr]
  change (if hk : k<n then some (⟨k,hk⟩ : Fin n) else none) = drawSpec wr uR
  rcases hs with ⟨hk,hu⟩ | ⟨hk,hlo,hhi⟩
  · have hkn : ¬ k<n := by omega
    rw [dif_neg hkn,eq_comm,drawSpec_eq_none_iff]
    intro j hj
    have hmono : prefixSum wr (j.val+1) ≤ prefixSum wr N := by
      rw [← STPrefix_eq_prefixSum,← STPrefix_eq_prefixSum]
      exact STPrefix_mono hwr (by omega)
    exact (not_le.mpr ((hmono.trans_lt ((hlt N).mp hu)))) hj.2
  · have hkn : k<n := by
      by_contra hh
      have hzero : padded w k = 0 := by simp [padded,hh]
      have hm : mass (padded w) 0 (k+1) = mass (padded w) 0 k := by
        rw [mass_add,mass_one,zero_add,hzero,add_zero]
      omega
    rw [dif_pos hkn,eq_comm,drawSpec_eq_some_iff wr hwr]
    exact ⟨(hlt k).mp hlo,(he (k+1)).mp hhi⟩

end BlockFlow.Gen.NaturalSampler
