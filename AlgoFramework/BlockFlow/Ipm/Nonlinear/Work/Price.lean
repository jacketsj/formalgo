import BlockFlow.Ipm.Nonlinear.Work.Response

/-! # Sum of the response allowances on the logged run -/
namespace BlockFlow.Ipm.Nonlinear.Work

open Gen OracleWork Refine

variable {I : BlockInstance} (d : Problem I) (a k T : ℕ)

/-- Provision every permitted local response, including failed attempts. -/
noncomputable def responseCount (l : Path d a) :=
  blockCount d a k l * responseFee k (bitBudget d a) T

-- Sketch: Each vertex is an endpoint. If it differs from the tail
-- of the first edge, take the last edge of a connecting path.
theorem size_le (hg : I.G.Connected) (he : 1 ≤ I.m) : I.n ≤ 2 * I.m := by
  let f := Sum.elim I.G.tail I.G.head
  have h : Function.Surjective f := by
    intro v
    cases hg (I.G.tail ⟨0,he⟩) v with
    | refl => exact ⟨.inl ⟨0,he⟩, rfl⟩
    | tail _ ha =>
      obtain ⟨e, ⟨_,h⟩ | ⟨h,_⟩⟩ := ha
      · exact ⟨.inr e,h⟩
      · exact ⟨.inl e,h⟩
  simpa [two_mul] using Fintype.card_le_of_surjective f h

theorem width_le (he : 1 ≤ I.m) : max 1 I.arity ≤ I.m := by
  have hJ : I.J ≤ I.m := by simpa using Fintype.card_le_of_surjective I.group I.group_nonempty
  refine max_le he (Finset.sup_le fun b _ => ?_)
  exact le_trans (Finset.card_filter_le _ _) (by simpa using hJ)

noncomputable def priceFactor (a : ℕ) : ℝ :=
  8 * factor a * 3 * 400000 * (precisionFactor a : ℝ)^2

-- Sketch: Multiply the block count by the verified uniform price,
-- substitute n ≤ 2m and collect the two extra precision factors.
theorem responseCount_le (hk : 1 ≤ k) (l : Path d a) :
    (responseCount d a k T l : ℝ) ≤ priceFactor a * I.m * (d.L / Real.sqrt d.ε) *
      (k:ℝ)^2 * ((k:ℝ)^2 + T) * (scaleBits d.R : ℝ)^29 := by
  have hsize : (I.n : ℝ) + I.m ≤ 3 * I.m := by
    have hm : 1 ≤ I.m := by exact_mod_cast d.edges
    exact_mod_cast (show I.n + I.m ≤ 3*I.m by have := size_le d.connected hm; omega)
  have hL : 0 ≤ d.L := zero_le_one.trans d.curvature.1
  have hf : 0 ≤ factor a := by
    unfold factor Size.hierarchyTrialConstant Size.trialConstant
    positivity
  unfold responseCount
  rw [Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right (blocks_le d a k hk l) (by positivity :
    (0 : ℝ) ≤ responseFee k (bitBudget d a) T)).trans ?_
  unfold allowance
  apply le_trans (b := 8 * (factor a * (3 * I.m) * (d.L / Real.sqrt d.ε) *
    (scaleBits d.R : ℝ)^27) * responseFee k (bitBudget d a) T)
  · gcongr
  · unfold priceFactor responseFee bitBudget
    push_cast
    exact le_of_eq (by ring)

end BlockFlow.Ipm.Nonlinear.Work
