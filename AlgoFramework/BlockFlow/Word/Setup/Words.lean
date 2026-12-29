import BlockFlow.Word.BlockStep
import BlockFlow.Word.Refine
import BlockFlow.Impl.BuildData

/-!
# Satisfiability helpers for `Setup.exists_words`

Constructs `StaticWords`, `PointWords`, `StageWords`, `CutWords`, `ScaleWords`, `ResWords`,
and bit widths `w, v` on any `FiniteCall c 0 0` with rational curvature `d.L`.
-/

set_option autoImplicit false

namespace BlockFlow.Word.Setup.WordsHelp

open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.SignedRatio
open Engine.RationalWords (encode decode)
open BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Impl BlockFlow.Impl.Finite
open BlockFlow.Applications.Circuit.Precision
open BlockFlow.Word.BlockStep BlockFlow.Word.Trial
open BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Cache.Live BlockFlow.Ipm.Nonlinear.Words.Runtime
open BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Saddle BlockFlow.Ipm.Driver BlockFlow.Ipm.PriceRep
open SaddleSystem BlockSolver Finset

set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096

noncomputable section

/-- Extract a rational witness from `r ∈ ratField`. -/
theorem rat_of_mem {r : ℝ} (hr : r ∈ ratField) : ∃ q : ℚ, (q : ℝ) = r := by
  simpa [ratField] using hr

/-- Every nonnegative real in `ratField` is `(num : ℝ) / den` with `0 < den`. -/
theorem exists_nonneg_frac {r : ℝ} (hr : r ∈ ratField) (h0 : 0 ≤ r) :
    ∃ p : ℕ × ℕ, 0 < p.2 ∧ r = (p.1 : ℝ) / p.2 := by
  obtain ⟨q, rfl⟩ := rat_of_mem hr
  have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast h0
  have hnum0 : 0 ≤ q.num := Rat.num_nonneg.mpr hq0
  refine ⟨(q.num.toNat, q.den), q.den_pos, ?_⟩
  have hcast : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum0
  rw [hcast, ← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]

/-- Encode an integer as `Parts` with `raw (intParts z) = z`. -/
def intParts (z : ℤ) : Parts := (z.toNat, (-z).toNat)

theorem value_intParts (D : ℕ) (z : ℤ) :
    FixedGrid.value D (intParts z) = (z : ℝ) / D := by
  unfold FixedGrid.value raw intParts
  by_cases hz : 0 ≤ z
  · have h1 : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz
    have h2 : ((-z).toNat : ℤ) = 0 := by omega
    have h1' : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast h1
    have h2' : ((-z).toNat : ℝ) = 0 := by exact_mod_cast h2
    rw [h1', h2', sub_zero]
  · have h1 : (z.toNat : ℤ) = 0 := by omega
    have h2 : ((-z).toNat : ℤ) = -z := by omega
    have h1' : (z.toNat : ℝ) = 0 := by exact_mod_cast h1
    have h2' : ((-z).toNat : ℝ) = -(z : ℝ) := by exact_mod_cast h2
    rw [h1', h2']
    ring

/-- Any finite family of reals in `ratField` shares a single positive denominator `D`. -/
theorem exists_common_denom {ι : Type} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, f i ∈ ratField) :
    ∃ D : ℕ, 0 < D ∧ ∀ i, ∃ z : ℤ, f i = (z : ℝ) / D := by
  classical
  choose q hq using fun i => rat_of_mem (hf i)
  let D : ℕ := ∏ i : ι, (q i).den
  have hD : 0 < D := Finset.prod_pos fun i _ => (q i).den_pos
  refine ⟨D, hD, fun i => ?_⟩
  have hdvd : (q i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  obtain ⟨k, hk⟩ := hdvd
  have hk0 : (k : ℝ) ≠ 0 := by
    have : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ hD)
    exact Nat.cast_ne_zero.mpr this.ne'
  refine ⟨(q i).num * k, ?_⟩
  rw [← hq i, Rat.cast_def]
  have hk' : (D : ℝ) = ((q i).den : ℝ) * (k : ℝ) := by exact_mod_cast hk
  rw [hk']
  push_cast
  field_simp [hk0]

/-- Common denominator for 3 finite families simultaneously. -/
theorem exists_common_denom3 {ι₁ ι₂ ι₃ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (f₁ : ι₁ → ℝ) (f₂ : ι₂ → ℝ) (f₃ : ι₃ → ℝ)
    (h₁ : ∀ i, f₁ i ∈ ratField) (h₂ : ∀ i, f₂ i ∈ ratField) (h₃ : ∀ i, f₃ i ∈ ratField) :
    ∃ D : ℕ, 0 < D ∧
      (∀ i, ∃ z : ℤ, f₁ i = (z : ℝ) / D) ∧
      (∀ i, ∃ z : ℤ, f₂ i = (z : ℝ) / D) ∧
      (∀ i, ∃ z : ℤ, f₃ i = (z : ℝ) / D) := by
  let g : ι₁ ⊕ ι₂ ⊕ ι₃ → ℝ := Sum.elim f₁ (Sum.elim f₂ f₃)
  have hg : ∀ x, g x ∈ ratField := by
    rintro (i | i | i)
    · exact h₁ i
    · exact h₂ i
    · exact h₃ i
  obtain ⟨D, hD, h⟩ := exists_common_denom g hg
  exact ⟨D, hD, fun i => h (.inl i), fun i => h (.inr (.inl i)), fun i => h (.inr (.inr i))⟩

/-- `Segments.encode` of a family of `Finset (Fin M)` satisfies `Represents.inc` / `cuts`. -/
def finsetSegments {m M : ℕ} (f : Fin m → Finset (Fin M)) : List ℕ × List ℕ :=
  Segments.encode (List.ofFn fun j : Fin m => (f j).toList.map Fin.val)

theorem finsetSegments_length {m M : ℕ} (f : Fin m → Finset (Fin M)) :
    (finsetSegments f).1.length = m := by
  unfold finsetSegments
  simp [Segments.encode]

theorem finsetSegments_slice {m M : ℕ} (f : Fin m → Finset (Fin M)) (j : Fin m) :
    (Segments.slice (finsetSegments f) j.val).Nodup ∧
    (∀ v ∈ Segments.slice (finsetSegments f) j.val, v < M) ∧
    ∀ v : Fin M, v.val ∈ Segments.slice (finsetSegments f) j.val ↔ v ∈ f j := by
  have hsl : Segments.slice (finsetSegments f) j.val = (f j).toList.map Fin.val := by
    unfold finsetSegments
    rw [Segments.slice_encode (by simp)]
    simp
  rw [hsl]
  refine ⟨(f j).nodup_toList.map Fin.val_injective, ?_, ?_⟩
  · intro v hv
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
    exact u.isLt
  · intro v
    simp [Fin.val_injective.eq_iff]

/-- Every `List ℕ` is bounded by `2 ^ w` for some `w`. -/
theorem exists_pow_bound (l : List ℕ) : ∃ w : ℕ, ∀ a ∈ l, a ≤ 2 ^ w := by
  refine ⟨Nat.clog 2 (l.foldr max 0 + 1), fun a ha => ?_⟩
  have h1 : a ≤ l.foldr max 0 := by
    induction l with
    | nil => simp at ha
    | cons x t ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp ha with rfl | ht
      · exact le_max_left _ _
      · exact (ih ht).trans (le_max_right _ _)
  exact h1.trans ((Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _))

/-- Monotonicity of `SignedRatio.Fits` in width. -/
theorem fits_mono {r : Ratio} {w w' : ℕ} (h : SignedRatio.Fits r w) (hle : w ≤ w') :
    SignedRatio.Fits r w' where
  num := h.num.trans (Nat.pow_le_pow_right (by decide) hle)
  den := h.den.trans (Nat.pow_le_pow_right (by decide) hle)

/-- Every encoded rational fits in some width `w`. -/
theorem exists_fits (q : ℚ) : ∃ w : ℕ, SignedRatio.Fits (encode q) w := by
  obtain ⟨w, hw⟩ := exists_pow_bound [magnitude (encode q).1, (encode q).2]
  exact ⟨w, hw _ (by simp), hw _ (by simp)⟩

/-- Monotonicity of `DataWidths` in `w`. -/
theorem dataWidths_mono {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap k : ℕ}
    {c : Call d q overlap} {size : Fin c.saddle.q → ℕ}
    {order : ∀ i, Fiber c.saddle i ≃ Fin (size i)} {w w' : ℕ}
    (h : DataWidths c k size order w) (hle : w ≤ w') :
    DataWidths c k size order w' := by
  refine ⟨fun i j a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨r, hr, hf⟩ := h.1 i j a ha
    exact ⟨r, hr, fits_mono hf hle⟩
  · obtain ⟨r, hr, hf⟩ := h.2 a ha
    exact ⟨r, hr, fits_mono hf hle⟩

/-- On any `FiniteCall c 0 0`, `DataWidths` holds for some finite `w`. -/
theorem exists_dataWidths_of_finite {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap k : ℕ}
    (c : Call d q overlap) (size : Fin c.saddle.q → ℕ)
    (order : ∀ i, Fiber c.saddle i ≃ Fin (size i))
    (hfin : FiniteCall c 0 0) :
    ∃ w : ℕ, DataWidths c k size order w := by
  classical
  have hrat : ∀ i : Fin c.saddle.q, RationalData c k i (order i) 0 0 :=
    fun i => rationalData_of_finite c k i (order i) hfin
  have h1 : ∀ (i : Fin c.saddle.q) (j : Fin (size i)),
      ∃ w : ℕ, ∀ a ∈ [(src c i (order i)).base j, (src c i (order i)).linear j,
          (src c i (order i)).price j, (src c i (order i)).mult j, (src c i (order i)).h,
          (src c i (order i)).alpha, (src c i (order i)).tau],
        ∃ r : ℚ, (r : ℝ) = a ∧ SignedRatio.Fits (encode r) w := by
    intro i j
    obtain ⟨q1, hq1⟩ := (hrat i).base j
    obtain ⟨q2, hq2⟩ := (hrat i).linear j
    obtain ⟨q3, hq3⟩ := (hrat i).price j
    obtain ⟨q4, hq4⟩ := (hrat i).mult j
    obtain ⟨q5, hq5⟩ := (hrat i).h
    obtain ⟨q6, hq6⟩ := (hrat i).alpha
    obtain ⟨q7, hq7⟩ := (hrat i).tau
    obtain ⟨w1, hw1⟩ := exists_fits q1
    obtain ⟨w2, hw2⟩ := exists_fits q2
    obtain ⟨w3, hw3⟩ := exists_fits q3
    obtain ⟨w4, hw4⟩ := exists_fits q4
    obtain ⟨w5, hw5⟩ := exists_fits q5
    obtain ⟨w6, hw6⟩ := exists_fits q6
    obtain ⟨w7, hw7⟩ := exists_fits q7
    let w := max w1 (max w2 (max w3 (max w4 (max w5 (max w6 w7)))))
    refine ⟨w, fun a ha => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨q1, hq1, fits_mono hw1 (by omega)⟩
    · exact ⟨q2, hq2, fits_mono hw2 (by omega)⟩
    · exact ⟨q3, hq3, fits_mono hw3 (by omega)⟩
    · exact ⟨q4, hq4, fits_mono hw4 (by omega)⟩
    · exact ⟨q5, hq5, fits_mono hw5 (by omega)⟩
    · exact ⟨q6, hq6, fits_mono hw6 (by omega)⟩
    · exact ⟨q7, hq7, fits_mono hw7 (by omega)⟩
  have h2 : ∃ w : ℕ, ∀ a ∈ [R c, margin c k, storedTolerance c k],
      ∃ r : ℚ, (r : ℝ) = a ∧ SignedRatio.Fits (encode r) w := by
    have hq_pos : 0 < c.saddle.q := by
      have hm : 1 ≤ I.m := by exact_mod_cast d.edges
      change 0 < Fintype.card (Fin I.m ⊕ Fin I.m ⊕ Fin I.K)
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    let i0 : Fin c.saddle.q := ⟨0, hq_pos⟩
    obtain ⟨q1, hq1⟩ := (hrat i0).radius
    obtain ⟨q2, hq2⟩ := (hrat i0).guard
    obtain ⟨q3, hq3⟩ := (hrat i0).omega
    obtain ⟨w1, hw1⟩ := exists_fits q1
    obtain ⟨w2, hw2⟩ := exists_fits q2
    obtain ⟨w3, hw3⟩ := exists_fits q3
    refine ⟨max w1 (max w2 w3), fun a ha => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨q1, hq1, fits_mono hw1 (by omega)⟩
    · exact ⟨q2, hq2, fits_mono hw2 (by omega)⟩
    · exact ⟨q3, hq3, fits_mono hw3 (by omega)⟩
  choose wij hwij using h1
  obtain ⟨w0, hw0⟩ := h2
  let W : ℕ := max w0 (∑ i : Fin c.saddle.q, ∑ j : Fin (size i), wij i j)
  refine ⟨W, fun i j a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨r, hr, hf⟩ := hwij i j a ha
    have hle : wij i j ≤ W := by
      have h1' : wij i j ≤ ∑ j' : Fin (size i), wij i j' :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have h2' : ∑ j' : Fin (size i), wij i j' ≤
          ∑ i' : Fin c.saddle.q, ∑ j' : Fin (size i'), wij i' j' :=
        Finset.single_le_sum (f := fun i' => ∑ j' : Fin (size i'), wij i' j')
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      exact (h1'.trans h2').trans (le_max_right _ _)
    exact ⟨r, hr, fits_mono hf hle⟩
  · obtain ⟨r, hr, hf⟩ := hw0 a ha
    exact ⟨r, hr, fits_mono hf (le_max_left _ _)⟩

/-- `I.shiftedDemand v` and `I.cap e` lie in `ratField` on any `FiniteCall`. -/
theorem shiftedDemand_mem_ratField {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    {c : Call d q overlap} (hfin : FiniteCall c 0 0) (v : Fin I.n) :
    I.shiftedDemand v ∈ ratField := by
  unfold BlockInstance.shiftedDemand Digraph.inflow
  refine sub_mem (hfin.demand v) (sum_mem fun e _ => sub_mem ?_ ?_)
  · split_ifs
    · exact hfin.lower e
    · exact zero_mem _
  · split_ifs
    · exact hfin.lower e
    · exact zero_mem _

theorem cap_mem_ratField {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    {c : Call d q overlap} (hfin : FiniteCall c 0 0) (e : Fin I.m) :
    I.cap e ∈ ratField := by
  unfold BlockInstance.cap
  exact sub_mem (hfin.upper e) (hfin.lower e)

/-- `c.saddle.mu`, `c.params.h`, `c.params.alpha` are positive rationals on `FiniteCall`. -/
theorem call_scalars_rat {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap k : ℕ}
    (c : Call d q overlap) (hfin : FiniteCall c 0 0) :
    c.saddle.mu ∈ ratField ∧ c.params.h ∈ ratField ∧ c.params.alpha ∈ ratField ∧
    R c ∈ ratField ∧ storedTolerance c k ∈ ratField ∧ margin c k ∈ ratField := by
  have hm : 1 ≤ I.m := by exact_mod_cast d.edges
  have hq_pos : 0 < c.saddle.q := by
    change 0 < Fintype.card (Fin I.m ⊕ Fin I.m ⊕ Fin I.K)
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  let i0 : Fin c.saddle.q := ⟨0, hq_pos⟩
  let ord0 : Fiber c.saddle i0 ≃ Fin (Fintype.card (Fiber c.saddle i0)) :=
    (Fintype.orderIsoFinOfCardEq (Fiber c.saddle i0) rfl).symm.toEquiv
  have hrat := rationalData_of_finite c k i0 ord0 hfin
  have hmu : c.saddle.mu ∈ ratField := by
    have h1 : c.saddle.mu = c.params.mu := rfl
    rw [h1]
    unfold RefineParameters.mu kappa
    obtain ⟨qα, hqα⟩ := hrat.alpha
    have hα : c.params.alpha ∈ ratField := ⟨qα, hqα⟩
    have hell : (c.params.ell : ℝ) ∈ ratField := natCast_mem _ _
    exact div_mem (div_mem (one_mem _) (ofNat_mem _ 10000)) (mul_mem hα (pow_mem hell 3))
  obtain ⟨qh, hqh⟩ := hrat.h
  obtain ⟨qα, hqα⟩ := hrat.alpha
  obtain ⟨qR, hqR⟩ := hrat.radius
  obtain ⟨qω, hqω⟩ := hrat.omega
  obtain ⟨qρ, hqρ⟩ := hrat.guard
  exact ⟨hmu, ⟨qh, hqh⟩, ⟨qα, hqα⟩, ⟨qR, hqR⟩, ⟨qω, hqω⟩, ⟨qρ, hqρ⟩⟩

/-- Existence of `c.t.X` and `c.s.y` on a common positive grid `S`. -/
theorem exists_point_grid {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (hfin : FiniteCall c 0 0) :
    ∃ S : ℕ, 0 < S ∧
      (∀ e : Fin I.m, ∃ a : ℕ, c.t.X (.inl e) = (a : ℝ) / S) ∧
      (∀ e : Fin I.m, ∃ a : ℕ, c.t.X (.inr (.inl e)) = (a : ℝ) / S) ∧
      (∀ j : Fin I.J, ∃ a : ℕ, c.t.X (.inr (.inr j)) = (a : ℝ) / S) ∧
      (∀ v : Fin I.n, ∃ p : Parts, c.s.y (.inl v) = FixedGrid.value S p) ∧
      (∀ e : Fin I.m, ∃ p : Parts, c.s.y (.inr (.inl e)) = FixedGrid.value S p) ∧
      (∀ j : Fin I.J, ∃ p : Parts, c.s.y (.inr (.inr j)) = FixedGrid.value S p) := by
  obtain ⟨G, hG⟩ := hfin.trim
  have hGpos : 0 < G := by
    have hm : 0 < I.m := by exact_mod_cast lt_of_lt_of_le zero_lt_one d.edges
    obtain ⟨z, hz⟩ := hG (.inl ⟨0, hm⟩)
    have hpos : 0 < c.t.X (.inl ⟨0, hm⟩) := c.trimmedInv.pos (.inl ⟨0, hm⟩)
    by_contra h0
    have hG0 : G = 0 := by omega
    rw [hG0, Nat.cast_zero, div_zero] at hz
    change c.trimmed.X (.inl ⟨0, hm⟩) > 0 at hpos
    linarith
  obtain ⟨Gy, hGy, hy⟩ := exists_common_denom c.s.y hfin.prices
  let S := G * Gy
  have hS : 0 < S := Nat.mul_pos hGpos hGy
  have hGy0 : (Gy : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hGy.ne'
  have hG0 : (G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hGpos.ne'
  have hX : ∀ a : I.Coord, ∃ n : ℕ, c.t.X a = (n : ℝ) / S := by
    intro a
    obtain ⟨z, hz⟩ := hG a
    have hpos : 0 < c.t.X a := c.trimmedInv.pos a
    have hz_pos : 0 ≤ z := by
      rw [hz] at hpos
      have : (0 : ℝ) < (z : ℝ) := (div_pos_iff_of_pos_right (by exact_mod_cast hGpos)).mp hpos
      exact_mod_cast this.le
    refine ⟨z.toNat * Gy, ?_⟩
    have hcast : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz_pos
    change c.trimmed.X a = _
    rw [hz]
    push_cast [S, hcast]
    field_simp [hG0, hGy0]
  have hyP : ∀ a, ∃ p : Parts, c.s.y a = FixedGrid.value S p := by
    intro a
    obtain ⟨z, hz⟩ := hy a
    refine ⟨intParts (z * G), ?_⟩
    rw [value_intParts, hz]
    push_cast [S]
    field_simp [hG0, hGy0]
  exact ⟨S, hS, fun e => hX (.inl e), fun e => hX (.inr (.inl e)), fun j => hX (.inr (.inr j)),
    fun v => hyP (.inl v), fun e => hyP (.inr (.inl e)), fun j => hyP (.inr (.inr j))⟩

end

end BlockFlow.Word.Setup.WordsHelp
