import BlockFlow.Rbcd.Inexact

namespace BlockFlow.Rbcd.SaddleSystem

open BlockFlow Finset Engine.Independent Engine.Stochastic

variable {S : SaddleSystem}


lemma mBlock_nonneg_gen (S : SaddleSystem) (i : Fin S.q) (j : Fin S.p) :
    0 ≤ S.mBlock i j := by
  unfold SaddleSystem.mBlock
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma aCoef_nonneg_gen (S : SaddleSystem) (v : Fin S.p → ℝ) (j : Fin S.p) :
    0 ≤ S.aCoef v j := by
  unfold SaddleSystem.aCoef
  linarith [abs_nonneg (v j)]

lemma bCoef_nonneg_gen (S : SaddleSystem) (r : Fin S.N → ℝ) (i : Fin S.q) :
    0 ≤ S.bCoef r i := by
  unfold SaddleSystem.bCoef
  have h1 : (0 : ℝ) ≤ ((Finset.univ.filter fun c : Fin S.N => S.blk c = i).card : ℝ) :=
    Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ ∑ c with S.blk c = i, |r c| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  linarith

lemma priceRate_nonneg_gen (S : SaddleSystem) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ)
    (j : Fin S.p) : 0 ≤ S.priceRate r v j := by
  unfold SaddleSystem.priceRate
  have ha := aCoef_nonneg_gen S v j
  have hg : 0 ≤ |S.g j| := abs_nonneg _
  have hs : 0 ≤ ∑ i, S.mBlock i j * S.bCoef r i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (mBlock_nonneg_gen S i j) (bCoef_nonneg_gen S r i)
  positivity

lemma blockRate_nonneg_gen (S : SaddleSystem) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ)
    (i : Fin S.q) : 0 ≤ S.blockRate r v i := by
  unfold SaddleSystem.blockRate
  have hb := bCoef_nonneg_gen S r i
  have hf : 0 ≤ ∑ c with S.blk c = i, |S.F 0 c| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hs : 0 ≤ ∑ j, S.mBlock i j * S.aCoef v j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (mBlock_nonneg_gen S i j) (aCoef_nonneg_gen S v j)
  positivity

lemma optWeight_nonneg_gen (S : SaddleSystem) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) :
    ∀ k, 0 ≤ S.optWeight r v k := by
  intro k
  refine Fin.addCases (motive := fun k => 0 ≤ S.optWeight r v k) ?_ ?_ k
  · intro j
    simp only [SaddleSystem.optWeight, Fin.addCases_left]
    exact priceRate_nonneg_gen S r v j
  · intro i
    simp only [SaddleSystem.optWeight, Fin.addCases_right]
    exact blockRate_nonneg_gen S r v i

lemma sum_optWeight_gen (S : SaddleSystem) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) :
    ∑ k, S.optWeight r v k = S.totalRate r v := by
  unfold SaddleSystem.optWeight SaddleSystem.totalRate
  rw [Fin.sum_univ_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    simp only [Fin.addCases_left]
  · apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.addCases_right]

lemma lyap_nonneg_gen (S : SaddleSystem) (rs : Fin S.N → ℝ) (vs : Fin S.p → ℝ)
    (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) : 0 ≤ S.lyap rs vs r v := by
  unfold SaddleSystem.lyap
  exact add_nonneg (BlockFlow.D_nonneg vs v) (BlockFlow.D_nonneg rs r)

lemma D_eq_sum_D1_gen {d : ℕ} (x y : Fin d → ℝ) :
    BlockFlow.D x y = ∑ i, BlockFlow.D1 (x i) (y i) := by
  unfold BlockFlow.D BlockFlow.Phi BlockFlow.dot BlockFlow.HVec BlockFlow.D1
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp only [Pi.sub_apply]

lemma l2Norm_le_l1Norm_gen {d : ℕ} (x : Fin d → ℝ) :
    BlockFlow.l2Norm x ≤ ∑ i, |x i| := by
  unfold BlockFlow.l2Norm
  have hS : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  rw [Real.sqrt_le_left hS]
  have hterm : ∀ i, x i ^ 2 ≤ |x i| * ∑ j, |x j| := by
    intro i
    have hle : |x i| ≤ ∑ j, |x j| :=
      Finset.single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg _) (by simp)
    have hmul := mul_le_mul_of_nonneg_left hle (abs_nonneg (x i))
    calc
      x i ^ 2 = |x i| * |x i| := by rw [← sq_abs]; ring
      _ ≤ |x i| * ∑ j, |x j| := hmul
  calc
    ∑ i, x i ^ 2 ≤ ∑ i, |x i| * ∑ j, |x j| := Finset.sum_le_sum fun i _ => hterm i
    _ = (∑ i, |x i|) * (∑ j, |x j|) := by rw [Finset.sum_mul]
    _ = (∑ i, |x i|) ^ 2 := by ring

lemma D_le_sq_l1_half_gen {d : ℕ} (x y : Fin d → ℝ) :
    BlockFlow.D x y ≤ ((∑ i, |x i|) + (∑ i, |y i|)) ^ 2 / 2 := by
  have hlin : (∑ i, |x i - y i|) ≤ (∑ i, |x i|) + (∑ i, |y i|) := by
    calc
      ∑ i, |x i - y i| ≤ ∑ i, (|x i| + |y i|) :=
            Finset.sum_le_sum fun i _ => abs_sub _ _
      _ = (∑ i, |x i|) + (∑ i, |y i|) := Finset.sum_add_distrib
  have hlin0 : 0 ≤ ∑ i, |(x - y) i| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have hsqrt : BlockFlow.l2Norm (x - y) ≤ ∑ i, |(x - y) i| :=
    l2Norm_le_l1Norm_gen (x - y)
  have hup := BlockFlow.D_upper x y
  have hsq : BlockFlow.l2Norm (x - y) ^ 2 ≤ (∑ i, |(x - y) i|) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
  have hlin' : (∑ i, |(x - y) i|) = ∑ i, |x i - y i| := by
    apply Finset.sum_congr rfl
    intro i _
    rfl
  have hlin_sq : (∑ i, |x i - y i|) ^ 2 ≤ ((∑ i, |x i|) + (∑ i, |y i|)) ^ 2 := by
    apply pow_le_pow_left₀
    · exact Finset.sum_nonneg fun i _ => abs_nonneg _
    · exact hlin
  calc
    BlockFlow.D x y ≤ BlockFlow.l2Norm (x - y) ^ 2 / 2 := hup
    _ ≤ (∑ i, |x i - y i|) ^ 2 / 2 := by
          rw [hlin'] at hsq
          exact div_le_div_of_nonneg_right hsq (by norm_num)
    _ ≤ ((∑ i, |x i|) + (∑ i, |y i|)) ^ 2 / 2 :=
          div_le_div_of_nonneg_right hlin_sq (by norm_num)

lemma lyap_le_of_norms_gen (S : SaddleSystem) (rs r : Fin S.N → ℝ)
    (vs v : Fin S.p → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hr : (∑ c, |r c|) ≤ M) (hv : (∑ j, |v j|) ≤ M) :
    S.lyap rs vs r v ≤ ((∑ c, |rs c|) + (∑ j, |vs j|) + M) ^ 2 := by
  have hSr0 : 0 ≤ ∑ c, |rs c| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hSv0 : 0 ≤ ∑ j, |vs j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hDv := D_le_sq_l1_half_gen vs v
  have hDr := D_le_sq_l1_half_gen rs r
  have hv_le : (∑ j, |vs j|) + (∑ j, |v j|) ≤ (∑ j, |vs j|) + M := by linarith
  have hr_le : (∑ c, |rs c|) + (∑ c, |r c|) ≤ (∑ c, |rs c|) + M := by linarith
  have hDv2 : BlockFlow.D vs v ≤ ((∑ j, |vs j|) + M) ^ 2 / 2 := by
    refine le_trans hDv (div_le_div_of_nonneg_right ?_ (by norm_num))
    exact pow_le_pow_left₀ (by positivity) hv_le 2
  have hDr2 : BlockFlow.D rs r ≤ ((∑ c, |rs c|) + M) ^ 2 / 2 := by
    refine le_trans hDr (div_le_div_of_nonneg_right ?_ (by norm_num))
    exact pow_le_pow_left₀ (by positivity) hr_le 2
  have hDv3 : BlockFlow.D vs v ≤ ((∑ c, |rs c|) + (∑ j, |vs j|) + M) ^ 2 / 2 := by
    refine le_trans hDv2 (div_le_div_of_nonneg_right ?_ (by norm_num))
    have hle : (∑ j, |vs j|) + M ≤ (∑ c, |rs c|) + (∑ j, |vs j|) + M := by
      linarith
    exact pow_le_pow_left₀ (by positivity) hle 2
  have hDr3 : BlockFlow.D rs r ≤ ((∑ c, |rs c|) + (∑ j, |vs j|) + M) ^ 2 / 2 := by
    refine le_trans hDr2 (div_le_div_of_nonneg_right ?_ (by norm_num))
    have hle : (∑ c, |rs c|) + M ≤ (∑ c, |rs c|) + (∑ j, |vs j|) + M := by
      linarith
    exact pow_le_pow_left₀ (by positivity) hle 2
  unfold SaddleSystem.lyap
  have hhalf : ((∑ c, |rs c|) + (∑ j, |vs j|) + M) ^ 2 / 2 +
      ((∑ c, |rs c|) + (∑ j, |vs j|) + M) ^ 2 / 2 =
      ((∑ c, |rs c|) + (∑ j, |vs j|) + M) ^ 2 := by ring
  linarith

lemma uniform_mass_gen {Ω : Type} [Fintype Ω] [Nonempty Ω] (x : Ω) :
    ((Law.uniform Ω).mass x : ℝ) = 1 / (Fintype.card Ω : ℝ) := by
  rw [Law.uniform_mass]
  simp

lemma sum_uniform_mass_gen {Ω : Type} [Fintype Ω] [Nonempty Ω] :
    (∑ x : Ω, ((Law.uniform Ω).mass x : ℝ)) = 1 := by
  have hCpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Ω)
  calc
    (∑ x : Ω, ((Law.uniform Ω).mass x : ℝ)) =
        ∑ _x : Ω, (1 / (Fintype.card Ω : ℝ)) := by
          apply Finset.sum_congr rfl
          intro x _
          exact uniform_mass_gen x
    _ = (Fintype.card Ω : ℝ) * (1 / (Fintype.card Ω : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = 1 := by field_simp

theorem drift_general_exact {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {r : Fin S.N → ℝ} {v : Fin S.p → ℝ} (hr : S.Dom r)
    {rs : Fin S.N → ℝ} {vs : Fin S.p → ℝ} (hsol : S.IsSolution rs vs)
    (resp : Fin S.q → Fin S.N → ℝ) (hresp : ∀ i, S.IsBlockResponse r v i (resp i))
    {B' : ℝ} (hB'pos : 0 < B') (hB' : S.totalRate r v ≤ B')
    (sel : Ω → Option (Fin (S.p + S.q))) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsel : ∀ k, |((univ.filter fun x => sel x = some k).card : ℝ) -
      (Fintype.card Ω : ℝ) * S.optWeight r v k / B'| ≤ δ) :
    (∑ x : Ω, ((Law.uniform Ω).mass x : ℝ) *
        S.lyap rs vs (match sel x with
          | none => (r, v)
          | some k => S.optStep resp r v k).1
          (match sel x with
          | none => (r, v)
          | some k => S.optStep resp r v k).2) ≤
      (1 - S.mu / B') * S.lyap rs vs r v +
        (δ / Fintype.card Ω) * ∑ k, (S.lyap rs vs (S.optStep resp r v k).1
          (S.optStep resp r v k).2 + S.lyap rs vs r v) := by
  classical
  set C : ℝ := (Fintype.card Ω : ℝ) with hCdef
  have hCpos : 0 < C := by
    dsimp [C]
    exact_mod_cast Fintype.card_pos (α := Ω)
  have hCne : C ≠ 0 := hCpos.ne'
  set E : ℝ := S.lyap rs vs r v with hE
  set Ek : Fin (S.p + S.q) → ℝ := fun k =>
    S.lyap rs vs (S.optStep resp r v k).1 (S.optStep resp r v k).2 with hEk
  set w := S.optWeight r v with hwdef
  set c : Fin (S.p + S.q) → ℝ := fun k =>
    ((univ.filter fun x : Ω => sel x = some k).card : ℝ) with hc
  let f : Ω → ℝ := fun x =>
    S.lyap rs vs (match sel x with
      | none => (r, v)
      | some k => S.optStep resp r v k).1
      (match sel x with
      | none => (r, v)
      | some k => S.optStep resp r v k).2
  have hmass : ∀ x : Ω, ((Law.uniform Ω).mass x : ℝ) = 1 / C := by
    intro x
    rw [uniform_mass_gen]
  have hsum_mass : (∑ x : Ω, ((Law.uniform Ω).mass x : ℝ)) = 1 := by
    simpa [C] using sum_uniform_mass_gen (Ω := Ω)
  have hpoint : ∀ x : Ω,
      f x = E + ∑ k : Fin (S.p + S.q),
        if sel x = some k then Ek k - E else 0 := by
    intro x
    cases hselx : sel x with
    | none =>
      simp only [f, hselx, E]
      rw [Finset.sum_eq_zero]
      · ring
      · intro k _
        simp
    | some k0 =>
      simp only [f, hselx]
      rw [Finset.sum_eq_single k0]
      · simp [Ek, E]
      · intro k _ hk
        rw [if_neg]
        intro hh
        exact hk (Option.some.inj hh).symm
      · intro hk
        exact absurd (Finset.mem_univ k0) hk
  have hsum_id : (∑ x : Ω, f x) = C * E + ∑ k, c k * (Ek k - E) := by
    calc
      (∑ x : Ω, f x)
          = ∑ x : Ω, (E + ∑ k : Fin (S.p + S.q),
              if sel x = some k then Ek k - E else 0) := by
                apply Finset.sum_congr rfl
                intro x _
                exact hpoint x
      _ = (∑ x : Ω, E) + ∑ x : Ω, ∑ k : Fin (S.p + S.q),
              if sel x = some k then Ek k - E else 0 := by
                rw [Finset.sum_add_distrib]
      _ = C * E + ∑ k : Fin (S.p + S.q),
            c k * (Ek k - E) := by
              congr 1
              · simp [C]
              · rw [Finset.sum_comm]
                apply Finset.sum_congr rfl
                intro k _
                rw [← Finset.sum_filter]
                simp only [Finset.sum_const, nsmul_eq_mul]
                rfl
  have hEk_nonneg : ∀ k, 0 ≤ Ek k := by
    intro k
    exact lyap_nonneg_gen S rs vs _ _
  have hE_nonneg : 0 ≤ E := by
    dsimp [E]
    exact lyap_nonneg_gen S rs vs r v
  have hsumw : ∑ k, w k = S.totalRate r v := by
    dsimp [w]
    exact sum_optWeight_gen S r v
  have hstep_sum : ∑ k, w k * Ek k ≤ (S.totalRate r v - S.mu) * E := by
    have hone := S.one_step hr hsol resp hresp
    have hrewrite : ∑ k, w k * Ek k =
        (∑ j, S.priceRate r v j * S.lyap rs vs (S.priceStep r v j).1
            (S.priceStep r v j).2) +
          (∑ i, S.blockRate r v i * S.lyap rs vs (S.blockStep r v i (resp i)).1
            (S.blockStep r v i (resp i)).2) := by
      dsimp [w, Ek]
      unfold SaddleSystem.optWeight SaddleSystem.optStep
      rw [Fin.sum_univ_add]
      congr 1
      · apply Finset.sum_congr rfl
        intro j _
        simp only [Fin.addCases_left]
      · apply Finset.sum_congr rfl
        intro i _
        simp only [Fin.addCases_right]
    rw [hrewrite]
    simpa [E] using hone
  have hmain :
      C * E + (C / B') * (∑ k, w k * Ek k - (∑ k, w k) * E) ≤
        C * ((1 - S.mu / B') * E) := by
    have hdiff : ∑ k, w k * Ek k - (∑ k, w k) * E ≤ -S.mu * E := by
      have h1 := hstep_sum
      have h2 : (∑ k, w k * Ek k - (∑ k, w k) * E) =
          (∑ k, w k * Ek k) - S.totalRate r v * E := by
        rw [hsumw]
      rw [h2]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ C / B')
    have hcalc : C * E + (C / B') * (-S.mu * E) =
        C * ((1 - S.mu / B') * E) := by
      field_simp [hB'pos.ne']
      ring
    linarith
  have herror :
      ∑ k, (c k - C * w k / B') * (Ek k - E) ≤
        δ * ∑ k, (Ek k + E) := by
    calc
      (∑ k, (c k - C * w k / B') * (Ek k - E))
          ≤ ∑ k, δ * (Ek k + E) := by
            apply Finset.sum_le_sum
            intro k _
            have hck : |c k - C * w k / B'| ≤ δ := by
              simpa [c, w, C] using hsel k
            have hEkE : |Ek k - E| ≤ Ek k + E := by
              have h1 := abs_sub (Ek k) E
              have h2 : Ek k - E ≤ Ek k + E := by linarith [hEk_nonneg k, hE_nonneg]
              have h3 : -(Ek k - E) ≤ Ek k + E := by linarith [hEk_nonneg k, hE_nonneg]
              exact abs_le.mpr ⟨by linarith, h2⟩
            have hprod : (c k - C * w k / B') * (Ek k - E) ≤
                |c k - C * w k / B'| * |Ek k - E| := by
              have h := le_abs_self ((c k - C * w k / B') * (Ek k - E))
              rw [abs_mul] at h
              exact h
            have hmul := mul_le_mul hck hEkE (abs_nonneg _) hδ
            linarith
      _ = δ * ∑ k, (Ek k + E) := by rw [Finset.mul_sum]
  have hsplit :
      ∑ k, c k * (Ek k - E) =
        ∑ k, (C * w k / B') * (Ek k - E) +
          ∑ k, (c k - C * w k / B') * (Ek k - E) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hfirst_eq :
      ∑ k, (C * w k / B') * (Ek k - E) =
        (C / B') * (∑ k, w k * Ek k - (∑ k, w k) * E) := by
    rw [mul_sub, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    field_simp [hB'pos.ne']
  have hsum_bound :
      ∑ x : Ω, f x ≤ C * ((1 - S.mu / B') * E) + δ * ∑ k, (Ek k + E) := by
    rw [hsum_id, hsplit, hfirst_eq]
    linarith [hmain, herror]
  have hweighted : (∑ x : Ω, ((Law.uniform Ω).mass x : ℝ) * f x) =
      (1 / C) * ∑ x : Ω, f x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [hmass x]
  have hbound :
      (∑ x : Ω, ((Law.uniform Ω).mass x : ℝ) * f x) ≤
        (1 - S.mu / B') * E + (δ / C) * ∑ k, (Ek k + E) := by
    rw [hweighted]
    calc
      (1 / C) * ∑ x : Ω, f x
          ≤ (1 / C) * (C * ((1 - S.mu / B') * E) + δ * ∑ k, (Ek k + E)) :=
            mul_le_mul_of_nonneg_left hsum_bound (by positivity)
      _ = (1 - S.mu / B') * E + (δ / C) * ∑ k, (Ek k + E) := by
            field_simp [hCne]
  simpa [C, E, Ek, w, c, f] using hbound


end BlockFlow.Rbcd.SaddleSystem
