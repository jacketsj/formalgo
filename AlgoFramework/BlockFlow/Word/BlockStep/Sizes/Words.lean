import BlockFlow.Word.BlockStep.Rhs

/-! Word widths of rationals with a common denominator, and the values that
`gather` computes from the words. -/

namespace BlockFlow.Word.BlockStep.Sizes

open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.SignedRatio
open Engine.RationalWords (encode decode)
open BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Cache.Live BlockFlow.Ipm.Nonlinear.Words.Runtime
open BlockFlow.Ipm.Nonlinear.Execution.Regularizer
open BlockFlow.Word BlockFlow.Gen.Curvature
open SaddleSystem BlockSolver Finset

set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096

/-- `q` is a multiple of `1 / D`. -/
def OnGrid (D : ℕ) (q : ℚ) : Prop := ∃ z : ℤ, q = z / D

theorem OnGrid.add {D : ℕ} {a b : ℚ} (ha : OnGrid D a) (hb : OnGrid D b) : OnGrid D (a + b) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  exact ⟨x + y, by push_cast; ring⟩

theorem OnGrid.neg {D : ℕ} {a : ℚ} (ha : OnGrid D a) : OnGrid D (-a) := by
  obtain ⟨x, rfl⟩ := ha
  exact ⟨-x, by push_cast; ring⟩

theorem OnGrid.sub {D : ℕ} {a b : ℚ} (ha : OnGrid D a) (hb : OnGrid D b) : OnGrid D (a - b) := by
  simpa only [sub_eq_add_neg] using ha.add hb.neg

theorem OnGrid.abs {D : ℕ} {a : ℚ} (ha : OnGrid D a) : OnGrid D |a| := by
  rcases abs_choice a with h | h <;> rw [h]
  exacts [ha, ha.neg]

theorem OnGrid.int (z : ℤ) : OnGrid 1 (z : ℚ) := ⟨z, by simp⟩

theorem OnGrid.nat (n : ℕ) : OnGrid 1 (n : ℚ) := ⟨n, by simp⟩

theorem OnGrid.mul {D E : ℕ} {a b : ℚ} (ha : OnGrid D a) (hb : OnGrid E b) :
    OnGrid (D * E) (a * b) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  exact ⟨x * y, by push_cast; rw [div_mul_div_comm]⟩

theorem OnGrid.mono {D E : ℕ} {a : ℚ} (ha : OnGrid D a) (h : D ∣ E) (hE : 0 < E) :
    OnGrid E a := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨m, rfl⟩ := h
  have hm : (m : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.pos_of_mul_pos_left hE).ne'
  refine ⟨x * m, ?_⟩
  push_cast
  rw [mul_div_mul_right _ _ hm]

theorem OnGrid.sum {ι : Type} {D : ℕ} {s : Finset ι} {f : ι → ℚ}
    (h : ∀ i ∈ s, OnGrid D (f i)) : OnGrid D (∑ i ∈ s, f i) :=
  Finset.sum_induction f (OnGrid D) (fun _ _ => OnGrid.add) ⟨0, by simp⟩ h

theorem OnGrid.list_sum {D : ℕ} : ∀ {l : List ℚ}, (∀ a ∈ l, OnGrid D a) → OnGrid D l.sum
  | [], _ => ⟨0, by simp⟩
  | a :: l, h => by
    rw [List.sum_cons]
    exact (h a List.mem_cons_self).add
      (OnGrid.list_sum fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem onGrid_gridVal (n : ℕ) (p : Parts) : OnGrid n (gridVal n p) :=
  ⟨(p.1 : ℤ) - p.2, by unfold gridVal; push_cast; rfl⟩

theorem onGrid_gridQ (n : ℕ) (a : ℚ) : OnGrid n (gridQ n a) := ⟨_, rfl⟩

theorem magnitude_encode (q : ℚ) : magnitude (encode q).1 = q.num.natAbs :=
  (MachineKit.Signed.abs_eq q.num).symm

/-- A common denominator and a magnitude bound give a width. -/
theorem fits_of_grid {q : ℚ} {D g h w : ℕ} (hq : OnGrid D q) (hD0 : 0 < D) (hD : D ≤ 2 ^ g)
    (ha : |(q : ℝ)| ≤ 2 ^ h) (hw : g + h ≤ w) : Fits (encode q) w := by
  obtain ⟨z, hz⟩ := hq
  have hden : q.den ∣ D := by
    have h1 := Rat.den_dvd z (D : ℤ)
    rw [Rat.divInt_eq_div] at h1
    rw [hz]
    exact_mod_cast h1
  have hden' : q.den ≤ 2 ^ g := (Nat.le_of_dvd hD0 hden).trans hD
  have habs : |q| ≤ 2 ^ h := by exact_mod_cast ha
  have hnum : (q.num.natAbs : ℚ) = |q| * q.den := by
    rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul, Nat.abs_cast]
  have hn : q.num.natAbs ≤ 2 ^ (g + h) := by
    have : (q.num.natAbs : ℚ) ≤ 2 ^ h * 2 ^ g := by
      rw [hnum]
      exact mul_le_mul habs (by exact_mod_cast hden') (Nat.cast_nonneg _) (by positivity)
    rw [pow_add, mul_comm]
    exact_mod_cast this
  refine ⟨?_, ?_⟩
  · rw [magnitude_encode]
    exact hn.trans (Nat.pow_le_pow_right (by decide) hw)
  · exact hden'.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem abs_le_of_fits {q : ℚ} {w : ℕ} (h : Fits (encode q) w) : |(q : ℝ)| ≤ 2 ^ w := by
  have hn : q.num.natAbs ≤ 2 ^ w := magnitude_encode q ▸ h.num
  have h1 : |q| ≤ 2 ^ w := by
    rw [Rat.abs_def, Rat.divInt_eq_div]
    refine (div_le_self (by positivity) (by exact_mod_cast q.den_pos)).trans ?_
    exact_mod_cast hn
  exact_mod_cast h1

theorem le_of_fits_pos {q : ℚ} {w : ℕ} (h : Fits (encode q) w) (hq : 0 < (q : ℝ)) :
    1 / 2 ^ w ≤ (q : ℝ) := by
  have hq' : 0 < q := by exact_mod_cast hq
  have hd : q.den ≤ 2 ^ w := h.den
  have h1 : (1 : ℚ) / 2 ^ w ≤ q := by
    have hnum : (1 : ℚ) ≤ q.num := by exact_mod_cast Rat.num_pos.2 hq'
    have hdp : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
    conv_rhs => rw [← Rat.num_div_den q]
    calc (1 : ℚ) / 2 ^ w ≤ 1 / q.den := one_div_le_one_div_of_le hdp (by exact_mod_cast hd)
      _ ≤ _ := div_le_div_of_nonneg_right hnum hdp.le
  have := (Rat.cast_le (K := ℝ)).2 h1
  simpa using this

/-- The exact value of `qH` on a grid point has a short denominator. -/
theorem onGrid_qH {n f m : ℕ} {y : ℚ} (hn : 0 < n) (hy : OnGrid n y)
    (hcap : |(y : ℝ)| + 1 ≤ (2 : ℝ) ^ exponentCap f) (hm : |(y : ℝ)| + 1 ≤ 2 ^ m) :
    OnGrid (n * 2 ^ m) (qH f y) := by
  have hE : 0 < n * 2 ^ m := by positivity
  have pos : ∀ t : ℚ, 0 ≤ t → OnGrid n t → (t : ℝ) + 1 ≤ (2 : ℝ) ^ exponentCap f →
      (t : ℝ) + 1 ≤ 2 ^ m → OnGrid (n * 2 ^ m) (qH f t) := by
    intro t ht htg htc htm
    have ht' : (0 : ℝ) ≤ t := by exact_mod_cast ht
    have hb := dyadic_branch ht'
    set e := scaleBits ((t : ℝ) + 1) - 1 with he
    have hH := BlockFlow.Gen.BregGrid.H_affine e ht' hb.1 hb.2
    have hq : qH f t = (t + 1) * (1 / (2 : ℚ) ^ e) + (((e : ℤ) - 1 : ℤ) : ℚ) := by
      apply Rat.cast_injective (α := ℝ)
      rw [qH_cast f t (by rwa [abs_of_nonneg ht']), hH]
      push_cast
      ring
    have hem : e ≤ m := by
      have := hb.1.trans htm
      exact (pow_le_pow_iff_right₀ one_lt_two).1 this
    rw [hq]
    refine OnGrid.add ?_ ((OnGrid.int _).mono (one_dvd _) hE)
    have hone : OnGrid n 1 := ⟨n, by
      have : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [Int.cast_natCast, div_self this]⟩
    have h1 : OnGrid n (t + 1) := htg.add hone
    have h2 : OnGrid (2 ^ e) (1 / (2 : ℚ) ^ e) := ⟨1, by push_cast; rfl⟩
    exact (h1.mul h2).mono (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ hem)) hE
  rcases le_total 0 y with h | h
  · have h' : (0 : ℝ) ≤ y := by exact_mod_cast h
    rw [abs_of_nonneg h'] at hcap hm
    exact pos y h hy hcap hm
  · have h' : (y : ℝ) ≤ 0 := by exact_mod_cast h
    have hneg : qH f y = -qH f (-y) := by
      apply Rat.cast_injective (α := ℝ)
      rw [Rat.cast_neg, qH_cast f y hcap, qH_cast f (-y) (by simpa using hcap),
        Rat.cast_neg, H_neg, neg_neg]
    rw [abs_of_nonpos h'] at hcap hm
    rw [hneg]
    exact (pos (-y) (neg_nonneg.2 h) hy.neg (by simpa using hcap) (by simpa using hm)).neg

theorem onGrid_numerQ {n f m : ℕ} (hn : 0 < n) (pt : PriceTable)
    (cols : List Incident.Column) (z : Mutable) (j a : ℕ)
    (hH : OnGrid (n * 2 ^ m) (qH f (gridVal n (Storage.read z.1.1 a)))) :
    OnGrid (n * n * 2 ^ m) (numerQ f n pt cols z j a) := by
  have hE : 0 < n * n * 2 ^ m := by positivity
  unfold numerQ
  refine OnGrid.sub (OnGrid.list_sum fun t ht => ?_) ?_
  · obtain ⟨col, _, rfl⟩ := List.mem_map.1 ht
    refine OnGrid.list_sum fun u hu => ?_
    obtain ⟨row, _, rfl⟩ := List.mem_map.1 hu
    have : OnGrid n (predictQ f n pt z col.1) := by
      unfold predictQ
      exact onGrid_gridQ _ _
    exact ((onGrid_gridVal n row.2.2).mul this).mono (dvd_mul_right _ _) hE
  · rw [mul_assoc]
    exact (onGrid_gridVal n pt.2.1).mul hH

theorem onGrid_rateQ {n : ℕ} (hn : 0 < n) (f0 : ℕ) (ms : List CtxMember)
    (cols : List Incident.Column) (z : Mutable) : OnGrid (n * n) (rateQ n f0 ms cols z) := by
  have hE : 0 < n * n := Nat.mul_pos hn hn
  have low : ∀ {a : ℚ}, OnGrid n a → OnGrid (n * n) a := fun h => h.mono (dvd_mul_right _ _) hE
  have int : ∀ {a : ℚ}, OnGrid 1 a → OnGrid (n * n) a := fun h => h.mono (one_dvd _) hE
  have one : OnGrid 1 (1 : ℚ) := by simpa using OnGrid.nat 1
  unfold rateQ
  have h200 : OnGrid 1 (200 : ℚ) := by simpa using OnGrid.nat 200
  refine (h200.mul (E := n * n) (((int (OnGrid.nat _)).add ?_ |>.add ?_) |>.add ?_)).mono
    (by rw [one_mul]) hE
  · refine OnGrid.list_sum fun t ht => ?_
    obtain ⟨m, _, rfl⟩ := List.mem_map.1 ht
    exact low (onGrid_gridVal _ _).abs
  · exact low ⟨f0, by push_cast; rfl⟩
  · refine OnGrid.list_sum fun t ht => ?_
    obtain ⟨col, _, rfl⟩ := List.mem_map.1 ht
    have h1 : OnGrid n ((col.2.1 : ℚ) / n) := ⟨col.2.1, by push_cast; rfl⟩
    have h2 : OnGrid n (1 + |gridVal n (Storage.read z.1.2.1 col.1).1|) :=
      (one.mono (one_dvd _) hn).add (onGrid_gridVal _ _).abs
    exact h1.mul h2

theorem sum_mass_le {p : ℕ} (m v : Fin p → ℝ) (hm : ∀ j, m j ≤ 1) :
    ∑ j, m j * (1 + |v j|) ≤ p + ∑ j, |v j| := by
  refine (sum_le_sum fun j _ => mul_le_of_le_one_left
    (add_nonneg zero_le_one (abs_nonneg (v j))) (hm j)).trans_eq ?_
  simp [sum_add_distrib]

theorem rate_lower {ι κ : Type} [Fintype κ] (l n : ℕ) (F : Finset ι) (r : ι → ℝ) (pr : ι → ℕ)
    (m : κ → ℕ) (v : κ → ℝ) : 200 * (l : ℝ) ≤ 200 * ((l : ℝ) + (∑ a ∈ F, |r a|) +
      (∑ a ∈ F, (pr a : ℝ) / n) + ∑ j, (m j : ℝ) / n * (1 + |v j|)) := by
  have h1 : 0 ≤ ∑ a ∈ F, |r a| := sum_nonneg fun _ _ => abs_nonneg _
  have h2 : 0 ≤ ∑ a ∈ F, (pr a : ℝ) / n :=
    sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h3 : 0 ≤ ∑ j, (m j : ℝ) / n * (1 + |v j|) := sum_nonneg fun _ _ =>
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (add_nonneg zero_le_one (abs_nonneg _))
  linarith

theorem onGrid_self (q : ℚ) : OnGrid q.den q := ⟨q.num, (Rat.num_div_den q).symm⟩

/-- The final inequality of `Slack` with power-of-two words `P = M`. -/
theorem final_budget {Z τ s ω η : ℝ} (hZ : 2 ≤ Z) (hs0 : 0 ≤ s) (hs : s ≤ Z ^ 25)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ η / 2) (hω0 : 0 ≤ ω) (hω : ω ≤ 1) (hη : η ≤ 1 / 2)
    (hηl : 1 / Z ^ 4669 ≤ η) :
    τ + s / Z ^ 5000 * (1 + Z ^ 80 / (Z ^ 44)⁻¹) +
      (s / (Z ^ 5000 * (Z ^ 44)⁻¹) + 2 * Z ^ 80 / ((Z ^ 44)⁻¹ * Z ^ 5000)) * (ω / 2 + τ) ≤ η := by
  have hZ0 : (0 : ℝ) < Z := by linarith
  have hZ1 : (1 : ℝ) ≤ Z := by linarith
  have mono : ∀ {a b : ℕ}, a ≤ b → Z ^ a ≤ Z ^ b := fun h => pow_le_pow_right₀ hZ1 h
  have double : ∀ a : ℕ, 2 * Z ^ a ≤ Z ^ (a + 1) := fun a => by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right hZ (pow_nonneg hZ0.le _)
  have hP : (0 : ℝ) < Z ^ 5000 := pow_pos hZ0 _
  have h1 : s / Z ^ 5000 * (1 + Z ^ 80 / (Z ^ 44)⁻¹) ≤ Z ^ 150 / Z ^ 5000 := by
    rw [div_inv_eq_mul, ← pow_add, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hP.le
    have h2 : 1 + Z ^ (80 + 44) ≤ Z ^ 125 := by
      have a1 : 2 * Z ^ 124 ≤ Z ^ 125 := double 124
      have a2 : (1 : ℝ) ≤ Z ^ 124 := one_le_pow₀ hZ1
      change 1 + Z ^ 124 ≤ Z ^ 125
      linarith
    refine (mul_le_mul hs h2 (add_nonneg zero_le_one (pow_nonneg hZ0.le _))
      (pow_nonneg hZ0.le _)).trans_eq ?_
    rw [← pow_add]
  have h2 : s / (Z ^ 5000 * (Z ^ 44)⁻¹) ≤ Z ^ 69 / Z ^ 5000 := by
    rw [← div_div, div_inv_eq_mul, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hP.le
    refine (mul_le_mul_of_nonneg_right hs (pow_nonneg hZ0.le _)).trans_eq ?_
    rw [← pow_add]
  have h3 : 2 * Z ^ 80 / ((Z ^ 44)⁻¹ * Z ^ 5000) ≤ Z ^ 125 / Z ^ 5000 := by
    rw [← div_div, div_inv_eq_mul]
    refine div_le_div_of_nonneg_right ?_ hP.le
    rw [mul_assoc, ← pow_add]
    exact double 124
  have hsum : Z ^ 150 / Z ^ 5000 + (Z ^ 69 / Z ^ 5000 + Z ^ 125 / Z ^ 5000) ≤ η / 2 := by
    have h4 : Z ^ 150 + Z ^ 69 + Z ^ 125 ≤ Z ^ 152 := by
      have a1 : Z ^ 69 ≤ Z ^ 150 := mono (by norm_num)
      have a2 : Z ^ 125 ≤ Z ^ 150 := mono (by norm_num)
      have a3 : 2 * Z ^ 150 ≤ Z ^ 151 := double 150
      have a4 : 2 * Z ^ 151 ≤ Z ^ 152 := double 151
      have a5 : 0 ≤ Z ^ 150 := pow_nonneg hZ0.le _
      linarith
    have h5 : Z ^ 152 / Z ^ 5000 ≤ 1 / Z ^ 4669 / 2 := by
      rw [div_div, div_le_div_iff₀ hP (mul_pos (pow_pos hZ0 _) two_pos), one_mul, ← mul_assoc,
        ← pow_add, mul_comm]
      exact (double _).trans (mono (by norm_num))
    rw [← add_div, ← add_div, ← add_assoc]
    exact ((div_le_div_of_nonneg_right h4 hP.le).trans h5).trans
      (div_le_div_of_nonneg_right hηl two_pos.le)
  have hW : ω / 2 + τ ≤ 1 := by linarith
  have h6 : (s / (Z ^ 5000 * (Z ^ 44)⁻¹) + 2 * Z ^ 80 / ((Z ^ 44)⁻¹ * Z ^ 5000)) *
      (ω / 2 + τ) ≤ Z ^ 69 / Z ^ 5000 + Z ^ 125 / Z ^ 5000 := by
    refine (mul_le_of_le_one_right (add_nonneg ?_ ?_) hW).trans (add_le_add h2 h3)
    · exact div_nonneg hs0 (mul_nonneg hP.le (inv_nonneg.2 (pow_nonneg hZ0.le _)))
    · exact div_nonneg (mul_nonneg zero_le_two (pow_nonneg hZ0.le _))
        (mul_nonneg (inv_nonneg.2 (pow_nonneg hZ0.le _)) hP.le)
  linarith

/-- A point `b (1 + h t/G)`, or `b` off the domain, fits `g + 36 U` bits when
`G ≤ 2 ^ g`. -/
theorem fits_point {qb qh zq : ℚ} {t : ℤ} {G g U W : ℕ} {b h : ℝ} (hU : 1 ≤ U)
    (hqb : (qb : ℝ) = b) (hqh : (qh : ℝ) = h) (hb : Fits (encode qb) U)
    (hh : Fits (encode qh) U) (h0 : 0 < h) (hG0 : 0 < G) (hG : G ≤ 2 ^ g)
    (ht : |(t : ℝ) / G| ≤ 2 ^ (31 * U))
    (hz : (zq : ℝ) = b * (if 0 < 1 + h * ((t : ℝ) / G) then 1 + h * ((t : ℝ) / G) else 1))
    (hW : g + 36 * U ≤ W) : Fits (encode zq) W := by
  set D := qb.den * (qh.den * G) with hD
  have hD0 : 0 < D := Nat.mul_pos qb.den_pos (Nat.mul_pos qh.den_pos hG0)
  have hm : 0 < qh.den * G := Nat.mul_pos qh.den_pos hG0
  have one : OnGrid (qh.den * G) 1 :=
    OnGrid.mono (D := 1) (by simpa using OnGrid.nat 1) (one_dvd _) hm
  have hstep : OnGrid (qh.den * G) (qh * ((t : ℚ) / (G : ℚ))) :=
    (onGrid_self qh).mul ⟨t, rfl⟩
  have hgrid : OnGrid D zq := by
    by_cases hpos : 0 < 1 + h * ((t : ℝ) / G)
    · have : zq = qb * (1 + qh * ((t : ℚ) / (G : ℚ))) := by
        apply Rat.cast_injective (α := ℝ)
        rw [hz, if_pos hpos]
        push_cast
        rw [hqb, hqh]
      rw [this]
      exact (onGrid_self qb).mul (one.add hstep)
    · have : zq = qb * 1 := by
        apply Rat.cast_injective (α := ℝ)
        rw [hz, if_neg hpos]
        push_cast
        rw [hqb]
      rw [this]
      exact (onGrid_self qb).mul one
  have hDle : D ≤ 2 ^ (g + 2 * U) := by
    refine (Nat.mul_le_mul hb.den (Nat.mul_le_mul hh.den hG)).trans ?_
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  have habs : |(zq : ℝ)| ≤ 2 ^ (34 * U) := by
    have h2U : (2 : ℝ) ≤ 2 ^ U := by
      simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) hU
    have hb' : |b| ≤ 2 ^ U := hqb ▸ abs_le_of_fits hb
    have hh' : h ≤ 2 ^ U := hqh ▸ (le_abs_self _).trans (abs_le_of_fits hh)
    have h3 : |(if 0 < 1 + h * ((t : ℝ) / G) then 1 + h * ((t : ℝ) / G) else 1)| ≤
        2 ^ (33 * U) := by
      have h4 : |h * ((t : ℝ) / G)| ≤ 2 ^ (32 * U) := by
        rw [abs_mul, abs_of_pos h0, show 32 * U = U + 31 * U by ring, pow_add]
        exact mul_le_mul hh' ht (abs_nonneg _) (pow_nonneg zero_le_two _)
      have h5 : (1 : ℝ) ≤ 2 ^ (32 * U) := one_le_pow₀ one_le_two
      have h6 : 1 + (2 : ℝ) ^ (32 * U) ≤ 2 ^ (33 * U) := by
        rw [show 33 * U = U + 32 * U by ring, pow_add]
        have := mul_le_mul_of_nonneg_right h2U (pow_nonneg (zero_le_two (α := ℝ)) (32 * U))
        linarith
      split
      · rename_i hpos
        rw [abs_of_pos hpos]
        linarith [le_abs_self (h * ((t : ℝ) / G))]
      · rw [abs_one]
        exact one_le_pow₀ one_le_two
    rw [hz, abs_mul, show 34 * U = U + 33 * U by ring, pow_add]
    exact mul_le_mul hb' h3 (abs_nonneg _) (pow_nonneg zero_le_two _)
  exact fits_of_grid hgrid hD0 hDle habs (by omega)

/-- The `Slack` expression only decreases when the words `P` and `M` grow. -/
theorem budget_mono {τ s O κ W P M P₀ M₀ η : ℝ} (hP0 : 0 < P₀) (hM0 : 0 < M₀) (hP : P₀ ≤ P)
    (hM : M₀ ≤ M) (hs : 0 ≤ s) (hO : 0 ≤ O) (hκ : 0 < κ) (hτ : 0 ≤ τ) (hW : 0 ≤ W)
    (h : τ + s / P₀ * (1 + O / κ) + (s / (P₀ * κ) + 2 * O / (κ * M₀)) * W ≤ η) :
    τ + s / P * (1 + O / κ) + (s / (P * κ) + 2 * O / (κ * M)) * W ≤ η := by
  refine le_trans ?_ h
  have h1 : s / P ≤ s / P₀ := div_le_div_of_nonneg_left hs hP0 hP
  have h2 : s / (P * κ) ≤ s / (P₀ * κ) :=
    div_le_div_of_nonneg_left hs (mul_pos hP0 hκ) (mul_le_mul_of_nonneg_right hP hκ.le)
  have h3 : 2 * O / (κ * M) ≤ 2 * O / (κ * M₀) :=
    div_le_div_of_nonneg_left (mul_nonneg zero_le_two hO) (mul_pos hκ hM0)
      (mul_le_mul_of_nonneg_left hM hκ.le)
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right h1
    (add_nonneg zero_le_one (div_nonneg hO hκ.le))))
    (mul_le_mul_of_nonneg_right (add_le_add h2 h3) hW)

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ} (c : Call d q overlap)

/-- The columns that `gather` reads are the source columns of the block. -/
theorem columnsAt_static (n : ℕ) (slot : LocalBlock.Slots c.saddle)
    (offset : Fin c.saddle.N → Parts) (i : Fin c.saddle.q) :
    columnsAt (staticOf c n slot offset) i.val =
      Incident.columns c.saddle n i (slot i) := by
  have hi : i.val < (LocalBlock.rowsWith c.saddle n slot offset).length := by
    simp [LocalBlock.rowsWith]
  unfold columnsAt staticOf
  simp only [GlobalBlockTable.output_of _ hi]
  have hrow : ((LocalBlock.rowsWith c.saddle n slot offset)[i.val]).2 =
      Incident.columns c.saddle n i (slot i) := by
    simp [LocalBlock.rowsWith]
  rw [hrow]
  generalize Incident.columns c.saddle n i (slot i) = cols
  refine List.ext_getElem (by simp [IncidentWords.tableOf]) fun m h₁ h₂ => ?_
  have hm : m < (cols.map fun col => col.2.2).length := by simpa using h₂
  simp only [IncidentWords.tableOf, List.getElem_map, List.getElem_range]
  rw [Segments.slice_encode hm]
  simp [List.getD_eq_getElem?_getD, h₂]

theorem mass_le_mBlock {n : ℕ} (hn : 0 < n) (i : Fin c.saddle.q) (j : Fin c.saddle.p) :
    (Words.Sampler.blockGridMass c.saddle n i j : ℝ) / n ≤ c.saddle.mBlock i j ∧
      c.saddle.mBlock i j ≤ (Words.Sampler.blockGridMass c.saddle n i j : ℝ) / n +
        (univ.filter fun a => c.saddle.blk a = i).card / n := by
  set F := univ.filter fun a => c.saddle.blk a = i with hF
  have hmass : (Words.Sampler.blockGridMass c.saddle n i j : ℝ) / n =
      ∑ a ∈ F, |value n (truncateReal n (c.saddle.M a j))| := by
    unfold Words.Sampler.blockGridMass
    rw [Nat.cast_sum, sum_div]
    refine sum_congr rfl fun a _ => ?_
    rw [truncateReal_abs, truncateReal_magnitude]
  constructor
  · rw [hmass]
    exact sum_le_sum fun a _ => (truncateReal_bound hn _).1
  · rw [hmass, show (F.card : ℝ) / n = ∑ _a ∈ F, (1:ℝ) / n by
      rw [sum_const, nsmul_eq_mul, mul_one_div], ← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    have h := (truncateReal_bound hn (c.saddle.M a j)).2.le
    have h2 := abs_sub_abs_le_abs_sub (c.saddle.M a j) (value n (truncateReal n (c.saddle.M a j)))
    rw [abs_sub_comm] at h2
    linarith

theorem abs_M_le (a : Fin c.saddle.N) (j : Fin c.saddle.p) : |c.saddle.M a j| ≤ 1 :=
  (single_le_sum (f := fun b => |c.saddle.M b j|) (fun _ _ => abs_nonneg _) (mem_univ a)).trans
    (c.saddle.col_sum j)

theorem mBlock_le_one (i : Fin c.saddle.q) (j : Fin c.saddle.p) : c.saddle.mBlock i j ≤ 1 := by
  unfold SaddleSystem.mBlock
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)).trans
    (c.saddle.col_sum j)

theorem sum_fiber {l : ℕ} {i : Fin c.saddle.q} (order : Fiber c.saddle i ≃ Fin l)
    (g : Fin c.saddle.N → ℝ) :
    (∑ j : Fin l, g (order.symm j).val) = ∑ a with c.saddle.blk a = i, g a := by
  rw [order.symm.sum_comp (fun a : Fiber c.saddle i => g a.val)]
  exact (sum_subtype _ (fun a => by simp) g).symm

/-- On the words, `rateQ` is the block rate formed from the sampling words. -/
theorem rateQ_eq {n : ℕ} (hn : 0 < n) (primal : Fin c.saddle.N → ℕ)
    (slot : LocalBlock.Slots c.saddle) (z : Mutable) (i : Fin c.saddle.q) {l : ℕ}
    (order : Fiber c.saddle i ≃ Fin l) (ms : Fin l → CtxMember)
    (hms : ∀ j, (ms j).1 = (order.symm j).val.val) :
    (rateQ n (∑ a with c.saddle.blk a = i, primal a) (List.ofFn ms)
        (Incident.columns c.saddle n i (slot i)) z : ℝ) =
      200 * ((l : ℝ) + (∑ a with c.saddle.blk a = i, |(observe c.saddle n z).1 a|) +
        (∑ a with c.saddle.blk a = i, (primal a : ℝ) / n) +
        ∑ j, (Words.Sampler.blockGridMass c.saddle n i j : ℝ) / n *
          (1 + |(observe c.saddle n z).2 j|)) := by
  have cast : ∀ p : Parts, (gridVal n p : ℝ) = value n p := fun p => by
    unfold gridVal value raw
    push_cast
    rfl
  have h1 : (((List.ofFn ms).map fun m => |gridVal n (Storage.read z.1.1 m.1)|).sum : ℝ) =
      ∑ a with c.saddle.blk a = i, |(observe c.saddle n z).1 a| := by
    rw [List.map_ofFn, List.sum_ofFn, Rat.cast_sum,
      ← sum_fiber c order (fun a => |(observe c.saddle n z).1 a|)]
    refine sum_congr rfl fun j _ => ?_
    simp only [Function.comp_apply, hms, Rat.cast_abs, cast]
    rfl
  have h2 : (((Incident.columns c.saddle n i (slot i)).map fun col => (col.2.1 : ℚ) / n *
        (1 + |gridVal n (Storage.read z.1.2.1 col.1).1|)).sum : ℝ) =
      ∑ j, (Words.Sampler.blockGridMass c.saddle n i j : ℝ) / n *
        (1 + |(observe c.saddle n z).2 j|) := by
    set g : Fin c.saddle.p → ℚ := fun j =>
      (Words.Sampler.blockGridMass c.saddle n i j : ℚ) / n *
        (1 + |gridVal n (Storage.read z.1.2.1 j.val).1|) with hg
    have h3 : ((Incident.columns c.saddle n i (slot i)).map fun col => (col.2.1 : ℚ) / n *
          (1 + |gridVal n (Storage.read z.1.2.1 col.1).1|)) =
        (Incident.support c.saddle i).map g := by
      unfold Incident.columns
      rw [List.map_map]
      rfl
    have h4 : ((Incident.support c.saddle i).map g).sum = ∑ j, g j := by
      rw [← List.sum_toFinset g (Incident.support_nodup _ _)]
      refine sum_subset (subset_univ _) fun j _ hj => ?_
      have h0 : c.saddle.mBlock i j = 0 := by
        by_contra h
        exact hj (by simp [Incident.support, h])
      have hm : (Words.Sampler.blockGridMass c.saddle n i j : ℝ) / n = 0 :=
        le_antisymm (h0 ▸ (mass_le_mBlock c hn i j).1) (by positivity)
      have hm' : (Words.Sampler.blockGridMass c.saddle n i j : ℚ) / n = 0 := by
        apply Rat.cast_injective (α := ℝ)
        push_cast
        exact hm
      simp only [g, hm', zero_mul]
    rw [h3, h4, Rat.cast_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [hg, Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_abs,
      Rat.cast_natCast, cast]
    rfl
  unfold rateQ
  rw [List.length_ofFn]
  simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, h1, h2]
  rw [Nat.cast_sum, sum_div]

/-- The zero-gradient residual is bounded on the guarded ball by bounds on the
local data and the right side. -/
theorem residual_sum_le (k : ℕ) (i : Fin c.saddle.q) {l : ℕ} (order : Fiber c.saddle i ≃ Fin l)
    (rate : ℝ) (rhs : Fin l → ℝ) {M1 M2 M3 H1 : ℝ} (hrate : 1 ≤ rate)
    (hρ : 0 < margin c k)
    (hlin : ∀ j, |(src c i order).base j * (src c i order).linear j| ≤ M1)
    (hpri : ∀ j, |(src c i order).base j * (src c i order).price j| ≤ M1)
    (hmul : ∀ j, |(src c i order).mult j| ≤ M1)
    (h2 : 1 / ((src c i order).h * margin c k) ≤ M2)
    (h3 : 1 / ((src c i order).alpha * (src c i order).h) ≤ M3)
    (hrhs : ∀ j, |rhs j| ≤ H1) (hM1 : 0 ≤ M1) (hH1 : 0 ≤ H1)
    (y : BlockSolver.Space c.saddle i) (hy : ‖y‖ ≤ R c)
    (hin : Inexact.Inside (margin c k) y) :
    (∑ a, |probeResidual c i order rate rhs (fun _ _ => 0) y a|) ≤
      (Fintype.card (BlockSolver.Axis c.saddle i) : ℝ) *
        (R c + H1 + (M1 + M1 + M2 * M1) * M3) := by
  have hh : 0 < (src c i order).h := c.hyp.h_pos
  have hα : 0 < (src c i order).alpha := c.hyp.α_pos
  have hbase : ∀ j, 0 < (src c i order).base j :=
    Oracle.source_base_pos c.hyp c.active.ipm.1.tau_pos.le i order
  have hRv : 0 < R c := radius_pos c
  have hM2 : 0 ≤ M2 := le_trans (one_div_nonneg.2 (mul_nonneg hh.le hρ.le)) h2
  have hM3 : 0 ≤ M3 := le_trans (one_div_nonneg.2 (mul_nonneg hα.le hh.le)) h3
  have hE : 0 ≤ (M1 + M1 + M2 * M1) * M3 :=
    mul_nonneg (add_nonneg (add_nonneg hM1 hM1) (mul_nonneg hM2 hM1)) hM3
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun a _ => ?_
  have hHy : |H (y a)| ≤ R c := (abs_H_le_abs _).trans ((abs_coord y _).trans hy)
  rcases a with b | m
  · have : |H (y (.inl b))| ≤ R c + H1 + (M1 + M1 + M2 * M1) * M3 := by linarith
    simpa [probeResidual] using this
  set q : Fin l → ℝ := fun j => y (.inr (order.symm j)) with hqd
  have hq1 : ∀ j, |q j| ≤ R c := fun j => (abs_coord y _).trans hy
  have hq2 : ∀ j, -1 / (src c i order).h + margin c k ≤ q j := fun j =>
    (hin (order.symm j)).le
  have hmv := Oracle.ScaledProbe.moved_bounds (src c i order) q (R c) (margin c k)
    hh hρ hRv.le hbase hq1 hq2
  have hoth := Oracle.ScaledProbe.other_bound (src c i order) q (margin c k) M1 M1 M1
    hh hρ hbase (fun j => (hmv j).2) hlin hpri hmul (order m)
  have hoth' : Oracle.ScaledProbe.otherBound (src c i order) (margin c k) M1 M1 M1 ≤
      M1 + M1 + M2 * M1 := by
    unfold Oracle.ScaledProbe.otherBound Oracle.ScaledProbe.marginFactor
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h2 hM1)
  have hblock : |Oracle.blockValue (src c i order) (fun _ _ => 0) q (order m)| ≤
      (M1 + M1 + M2 * M1) * M3 := by
    unfold Oracle.blockValue
    simp only [ite_self, mul_zero, zero_add]
    rw [div_mul_eq_mul_div, abs_div, abs_of_pos (mul_pos hα hh), div_eq_mul_one_div]
    exact mul_le_mul (hoth.trans hoth') h3 (one_div_nonneg.2 (mul_nonneg hα.le hh.le))
      (add_nonneg (add_nonneg hM1 hM1) (mul_nonneg hM2 hM1))
  have hb0 : |Oracle.blockValue (src c i order) (fun _ _ => 0) q (order m) / rate| ≤
      (M1 + M1 + M2 * M1) * M3 := by
    rw [abs_div, abs_of_pos (zero_lt_one.trans_le hrate)]
    exact (div_le_self (abs_nonneg _) hrate).trans hblock
  change |H (y (.inr m)) +
    (Oracle.blockValue (src c i order) (fun _ _ => 0) q (order m) / rate - rhs (order m))| ≤ _
  have h4 := abs_add_le (H (y (.inr m)))
    (Oracle.blockValue (src c i order) (fun _ _ => 0) q (order m) / rate - rhs (order m))
  have h5 := abs_sub (Oracle.blockValue (src c i order) (fun _ _ => 0) q (order m) / rate)
    (rhs (order m))
  linarith [hrhs (order m)]

/-- The rate word of an empty block is its head mass alone. -/
theorem rateQ_empty (n : ℕ) (i : Fin c.saddle.q) {l : ℕ} (order : Fiber c.saddle i ≃ Fin l)
    (h0 : l = 0) (ms : Fin l → CtxMember) (slot : Fin c.saddle.N → ℕ) (f0 : ℕ) (z : Mutable) :
    rateQ n f0 (List.ofFn ms) (Incident.columns c.saddle n i slot) z = 200 * ((f0 : ℚ) / n) := by
  have : IsEmpty (Fiber c.saddle i) := ⟨fun a => (Fin.cast h0 (order a)).elim0⟩
  have hcols : Incident.columns c.saddle n i slot = [] := by
    have : Incident.support c.saddle i = [] := by
      refine List.filter_eq_nil_iff.2 fun j _ => ?_
      have : c.saddle.mBlock i j = 0 := by
        unfold SaddleSystem.mBlock
        refine sum_eq_zero fun a ha => ?_
        exact isEmptyElim (α := Fiber c.saddle i) ⟨a, (mem_filter.1 ha).2⟩
      simp [this]
    simp [Incident.columns, this]
  have hms : List.ofFn ms = [] := by
    rw [← List.length_eq_zero_iff, List.length_ofFn]
    exact h0
  simp [rateQ, hcols, hms]

/-- Curvature of the local cost does not depend on the type of the member
index. -/
theorem curvature_cast {k l : ℕ} (i : Fin c.saddle.q) (order : Fiber c.saddle i ≃ Fin k)
    (h : k = l) (hc : ∃ L₀, CurvatureBound L₀ (localC c i order)) :
    ∃ L₀, CurvatureBound L₀ (localC c i (order.trans (finCongr h))) := by
  subst h
  simpa using hc

theorem curvature_uncast {k l : ℕ} (i : Fin c.saddle.q) (order : Fiber c.saddle i ≃ Fin k)
    (h : k = l) (hc : ∃ L₀, CurvatureBound L₀ (localC c i (order.trans (finCongr h)))) :
    ∃ L₀, CurvatureBound L₀ (localC c i order) := by
  subst h
  simpa using hc

end BlockFlow.Word.BlockStep.Sizes
