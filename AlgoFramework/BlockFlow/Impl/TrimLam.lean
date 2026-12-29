import BlockFlow.Impl.BuildData
import BlockFlow.Ipm.Trim

/-!
# P4b: computing the trimming parameters λ (task P4b; part of C-A3, A3b)

Paper Lemma 3.1 / §3 "Trimming": for each group `j`, `φ_j(l) = Σ_{e ∈ j} a_e f_e / (1 + l a_e f_e)`
(`a = coeff`, `f = flow`) is decreasing with `φ_j(0) = P_j`. If `P_j ≤ 3 z_j` take `λ_j = 0`;
otherwise bisect `n` times on `[0, k_j / z_j]` keeping the end where `φ_j ≤ 3 z_j` (`φ_j(k_j/z_j)
≤ 3 z_j` by `Trim.exists_lambda` and monotonicity) and return it. Since `|φ_j'| ≤ P_j²`, after
`n` steps with `P_j² (k_j/z_j) / 2^n ≤ z_j` the result satisfies `2 z_j ≤ φ_j(λ_j) ≤ 3 z_j`.
`trimLamM` (yours) is generic over the opaque scalar type (D12), reading the IPM input `IpmIn`.

Frozen statements; `trimLamM` is yours.
-/

namespace BlockFlow.Impl

open Engine BlockFlow.Spec BlockFlow.Ipm.Trim Finset

/-! ### Implementation helpers -/

/-- Sum of the trimming fractions `Σ_e coeff e * (flow e / (1 + l coeff e flow e))` over a list. -/
private def p4b_sumPhi {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (l : V) : List (Fin m) → Method (OpRet V) V
  | [] => l3a_const 0
  | e :: rest => do
      let p ← l3a_mul (x.coeff e) (x.flow e)
      let lp ← l3a_mul l p
      let one ← l3a_const 1
      let den ← l3a_add one lp
      let term ← l3a_div p den
      let r ← p4b_sumPhi x l rest
      l3a_add term r

/-- `n` bisections, returning the upper endpoint. -/
private def p4b_bisectM {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (es : List (Fin m)) (th : V) : ℕ → V → V → Method (OpRet V) V
  | 0, _, hi => pure hi
  | nb + 1, lo, hi => do
      let s ← l3a_add lo hi
      let two ← l3a_const 2
      let mid ← l3a_div s two
      let pm ← p4b_sumPhi x mid es
      let b ← l3a_le pm th
      match b with
      | true => p4b_bisectM x es th nb lo mid
      | false => p4b_bisectM x es th nb mid hi

/-- The trimming parameter for one group. -/
private def p4b_groupM {V : Type} [Inhabited V] {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (j : Fin J) (nb : ℕ) : Method (OpRet V) V := do
  let zero ← l3a_const 0
  let c3 ← l3a_const 3
  let z := x.load j
  let th ← l3a_mul c3 z
  let Pval ← l3a_Pmembers x zero (x.members j)
  let test ← l3a_le Pval th
  match test with
  | true => pure zero
  | false =>
      let kq ← l3a_const ((x.groupSize j : ℕ) : ℚ)
      let hi ← l3a_div kq z
      p4b_bisectM x (x.members j) th nb zero hi

/-- The trimming parameters (yours). -/
def trimLamM {V : Type} [Inhabited V] {n m J L K : ℕ} (x : IpmIn V n m J L K) (nb : ℕ) :
    Method (OpRet V) (Fin J → V) :=
  l3a_buildFinArray (fun j => p4b_groupM x j nb) (fun _ => default) (List.finRange J)

/-! ### Pure mathematical functions -/

private noncomputable def p4b_phiList {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (es : List (Fin m)) (l : ℝ) : ℝ :=
  (es.map (fun e => x.coeff e * (x.flow e / (1 + l * x.coeff e * x.flow e)))).sum

private noncomputable def p4b_phiI (I : BlockInstance) (X : I.Coord → ℝ) (j : Fin I.J)
    (l : ℝ) : ℝ :=
  ∑ e with I.group e = j, I.coeff e * (X (.inl e) / (1 + l * I.coeff e * X (.inl e)))

private noncomputable def p4b_bisInterval (lo hi : ℝ) (P : ℝ → Prop) (n : ℕ) : ℝ × ℝ :=
  @BlockFlow.Gen.Bisection.bisectInterval ℝ _ lo hi P (Classical.decPred P) n

private noncomputable def p4b_bisUpper (lo hi : ℝ) (P : ℝ → Prop) (n : ℕ) : ℝ :=
  (p4b_bisInterval lo hi P n).2

private noncomputable def p4b_groupValX {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (j : Fin J) (nb : ℕ) : ℝ :=
  if ((x.members j).map (fun e => x.coeff e * x.flow e)).sum ≤ 3 * x.load j then 0
  else p4b_bisUpper 0 ((x.groupSize j : ℝ) / x.load j)
    (fun t => 3 * x.load j < p4b_phiList x (x.members j) t) nb

/-! ### Specifications for the implementation helpers -/

private lemma p4b_sumPhi_within {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (l : V) (hCost : ℕ) :
    ∀ es : List (Fin m),
      (p4b_sumPhi x l es).Within (opFee hCost) (1 + 6 * es.length) := by
  intro es
  induction es with
  | nil => exact l3a_const_within 0 hCost
  | cons e es ih =>
      unfold p4b_sumPhi
      simp only [List.length_cons]
      refine ((l3a_mul_within (x.coeff e) (x.flow e) hCost).bind
        (m := 6 + 6 * es.length) ?_).mono (by omega)
      intro p
      refine ((l3a_mul_within l p hCost).bind
        (m := 5 + 6 * es.length) ?_).mono (by omega)
      intro lp
      refine ((l3a_const_within (V := V) 1 hCost).bind
        (m := 4 + 6 * es.length) ?_).mono (by omega)
      intro one
      refine ((l3a_add_within one lp hCost).bind
        (m := 3 + 6 * es.length) ?_).mono (by omega)
      intro den
      refine ((l3a_div_within p den hCost).bind
        (m := 2 + 6 * es.length) ?_).mono (by omega)
      intro term
      refine ((ih.bind (m := 1) ?_).mono (by omega))
      intro r
      exact l3a_add_within term r hCost

private lemma p4b_sumPhi_spec {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (l : ℝ) (es : List (Fin m)) :
    ((p4b_sumPhi x l es).link exact).Ensures
      (fun r => r = p4b_phiList x es l) := by
  induction es with
  | nil =>
      unfold p4b_sumPhi p4b_phiList
      refine (l3a_const_spec (0 : ℚ)).weaken ?_
      intro z hz
      simp [hz]
  | cons e es ih =>
      unfold p4b_sumPhi p4b_phiList
      simp only [Method.link_bind, Method.ensures_bind, List.map_cons, List.sum_cons]
      refine (l3a_mul_spec (x.coeff e) (x.flow e)).weaken ?_
      intro p hp
      refine (l3a_mul_spec l p).weaken ?_
      intro lp hlp
      refine (l3a_const_spec (1 : ℚ)).weaken ?_
      intro one hone
      refine (l3a_add_spec one lp).weaken ?_
      intro den hden
      refine (l3a_div_spec p den).weaken ?_
      intro term hterm
      refine (ih.weaken ?_)
      intro r hr
      refine (l3a_add_spec term r).weaken ?_
      intro out hout
      rw [hout, hr]
      have hterm' : term = x.coeff e * (x.flow e / (1 + l * x.coeff e * x.flow e)) := by
        rw [hterm, hp, hden, hone, hlp, hp]
        ring_nf
      rw [hterm']
      unfold p4b_phiList
      ring

private lemma p4b_bisInterval_succ_of_not {lo hi mid : ℝ} {P : ℝ → Prop} {n : ℕ}
    (hmid : mid = (lo + hi) / 2) (hP : ¬ P mid) :
    p4b_bisInterval lo hi P (n + 1) = p4b_bisInterval lo mid P n := by
  unfold p4b_bisInterval
  rw [BlockFlow.Gen.Bisection.bisectInterval, BlockFlow.Gen.Bisection.bisectInterval]
  rw [Function.iterate_succ_apply]
  congr 1
  have hm : BlockFlow.Gen.Bisection.mid lo hi = mid := hmid.symm
  simp only [BlockFlow.Gen.Bisection.bisectStep]
  rw [hm]
  rw [if_neg hP]

private lemma p4b_bisInterval_succ_of_pos {lo hi mid : ℝ} {P : ℝ → Prop} {n : ℕ}
    (hmid : mid = (lo + hi) / 2) (hP : P mid) :
    p4b_bisInterval lo hi P (n + 1) = p4b_bisInterval mid hi P n := by
  unfold p4b_bisInterval
  rw [BlockFlow.Gen.Bisection.bisectInterval, BlockFlow.Gen.Bisection.bisectInterval]
  rw [Function.iterate_succ_apply]
  congr 1
  have hm : BlockFlow.Gen.Bisection.mid lo hi = mid := hmid.symm
  simp only [BlockFlow.Gen.Bisection.bisectStep]
  rw [hm]
  rw [if_pos hP]

private lemma p4b_bisectM_within {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (es : List (Fin m)) (th : V) (nb : ℕ) (lo hi : V) (hCost : ℕ) :
    (p4b_bisectM x es th nb lo hi).Within (opFee hCost)
      (nb * (5 + 6 * es.length)) := by
  induction nb generalizing lo hi with
  | zero => exact Method.within_pure hi _
  | succ nb ih =>
      unfold p4b_bisectM
      have h1 : (l3a_add lo hi).Within (opFee hCost) 1 := l3a_add_within lo hi hCost
      refine ((h1.bind (m := 4 + 6 * es.length +
          nb * (5 + 6 * es.length)) ?_).mono ?_)
      · intro s
        refine (((l3a_const_within (V := V) 2 hCost).bind
          (m := 3 + 6 * es.length + nb * (5 + 6 * es.length)) ?_).mono ?_)
        · intro two
          refine (((l3a_div_within s two hCost).bind
            (m := 2 + 6 * es.length + nb * (5 + 6 * es.length)) ?_).mono ?_)
          · intro mid
            refine (((p4b_sumPhi_within x mid hCost es).bind
              (m := 1 + nb * (5 + 6 * es.length)) ?_).mono ?_)
            · intro pm
              refine (((l3a_le_within pm th hCost).bind
                (m := nb * (5 + 6 * es.length)) ?_).mono ?_)
              · intro b
                cases b with
                | true => exact ih lo mid
                | false => exact ih mid hi
              · omega
            · omega
          · omega
        · omega
      · simp only [Nat.add_mul]
        omega

private lemma p4b_bisectM_spec {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (es : List (Fin m)) (th : ℝ) (nb : ℕ) (lo hi : ℝ) :
    ((p4b_bisectM x es th nb lo hi).link exact).Ensures
      (fun y => y = p4b_bisUpper lo hi
        (fun t => th < p4b_phiList x es t) nb) := by
  let P : ℝ → Prop := fun t => th < p4b_phiList x es t
  induction nb generalizing lo hi with
  | zero =>
      unfold p4b_bisectM p4b_bisUpper p4b_bisInterval
      rw [BlockFlow.Gen.Bisection.bisectInterval]
      simp only [Function.iterate_zero, id_eq]
      change ((Method.done hi : Method (OpRet ℝ) ℝ).link exact).Ensures (fun y => y = hi)
      rw [l3a_link_done_ensures]
  | succ nb ih =>
      unfold p4b_bisectM
      simp only [Method.link_bind, Method.ensures_bind]
      refine (l3a_add_spec lo hi).weaken ?_
      intro s hs
      refine (l3a_const_spec (2 : ℚ)).weaken ?_
      intro two htwo
      refine (l3a_div_spec s two).weaken ?_
      intro mid hmid
      refine (p4b_sumPhi_spec x mid es).weaken ?_
      intro pm hpm
      refine (l3a_le_spec pm th).weaken ?_
      intro b hb
      have hmid_eq : mid = (lo + hi) / 2 := by
        rw [hmid, hs, htwo]
        norm_num
      cases b with
      | true =>
          have hdec : decide (pm ≤ th) = true := hb.symm
          have hle : pm ≤ th := of_decide_eq_true hdec
          have hphi_le : p4b_phiList x es mid ≤ th := by
            rw [← hpm]; exact hle
          have hP : ¬ P mid := by
            intro h; exact not_lt.mpr hphi_le h
          have hstep := p4b_bisInterval_succ_of_not (P := P) (n := nb) hmid_eq hP
          have hup : p4b_bisUpper lo hi P (nb + 1) = p4b_bisUpper lo mid P nb := by
            unfold p4b_bisUpper
            rw [hstep]
          refine (ih lo mid).weaken ?_
          intro y hy
          rw [hy, hup]
      | false =>
          have hdec : decide (pm ≤ th) = false := hb.symm
          have hgt : th < pm := lt_of_not_ge (of_decide_eq_false hdec)
          have hphi_gt : th < p4b_phiList x es mid := by
            rw [← hpm]; exact hgt
          have hP : P mid := hphi_gt
          have hstep := p4b_bisInterval_succ_of_pos (P := P) (n := nb) hmid_eq hP
          have hup : p4b_bisUpper lo hi P (nb + 1) = p4b_bisUpper mid hi P nb := by
            unfold p4b_bisUpper
            rw [hstep]
          refine (ih mid hi).weaken ?_
          intro y hy
          rw [hy, hup]

private lemma p4b_groupM_within {V : Type} [Inhabited V] {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (j : Fin J) (nb : ℕ) (hCost : ℕ) :
    (p4b_groupM x j nb).Within (opFee hCost)
      (7 + 2 * (x.members j).length + nb * (5 + 6 * (x.members j).length)) := by
  unfold p4b_groupM
  have h1 : (l3a_const (V := V) 0).Within (opFee hCost) 1 := l3a_const_within 0 hCost
  refine ((h1.bind (m := 6 + 2 * (x.members j).length +
      nb * (5 + 6 * (x.members j).length)) ?_).mono (by omega))
  · intro zero
    refine (((l3a_const_within (V := V) 3 hCost).bind
      (m := 5 + 2 * (x.members j).length +
        nb * (5 + 6 * (x.members j).length)) ?_).mono (by omega))
    · intro c3
      refine (((l3a_mul_within c3 (x.load j) hCost).bind
        (m := 4 + 2 * (x.members j).length +
          nb * (5 + 6 * (x.members j).length)) ?_).mono (by omega))
      · intro th
        refine (((l3a_Pmembers_within x zero hCost (x.members j)).bind
          (m := 4 + nb * (5 + 6 * (x.members j).length)) ?_).mono (by omega))
        · intro Pval
          refine (((l3a_le_within Pval th hCost).bind
            (m := 3 + nb * (5 + 6 * (x.members j).length)) ?_).mono (by omega))
          · intro test
            cases test with
            | true => exact Method.within_pure zero _
            | false =>
                refine (((l3a_const_within (V := V)
                    ((x.groupSize j : ℕ) : ℚ) hCost).bind
                  (m := 2 + nb * (5 + 6 * (x.members j).length)) ?_).mono (by omega))
                · intro kq
                  refine (((l3a_div_within kq (x.load j) hCost).bind
                    (m := 1 + nb * (5 + 6 * (x.members j).length)) ?_).mono (by omega))
                  · intro hi
                    exact (p4b_bisectM_within x (x.members j) th nb zero hi hCost).mono
                      (by omega)

private lemma p4b_groupM_spec {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (j : Fin J) (nb : ℕ) :
    ((p4b_groupM x j nb).link exact).Ensures
      (fun v => v = p4b_groupValX x j nb) := by
  unfold p4b_groupM
  simp only [Method.link_bind, Method.ensures_bind]
  refine (l3a_const_spec (0 : ℚ)).weaken ?_
  intro zero hzero
  refine (l3a_const_spec (3 : ℚ)).weaken ?_
  intro c3 hc3
  refine (l3a_mul_spec c3 (x.load j)).weaken ?_
  intro th hth
  refine (l3a_Pmembers_spec x zero (x.members j)).weaken ?_
  intro Pval hPval
  refine (l3a_le_spec Pval th).weaken ?_
  intro test htest
  have hzero' : zero = 0 := by simpa using hzero
  have hc3' : c3 = 3 := by simpa using hc3
  have hth' : th = 3 * x.load j := by rw [hth, hc3']
  have hPval' : Pval = ((x.members j).map (fun e => x.coeff e * x.flow e)).sum := by
    rw [hPval, hzero']; ring
  cases test with
  | true =>
      dsimp only
      have hdec : decide (Pval ≤ th) = true := htest.symm
      have hle : Pval ≤ th := of_decide_eq_true hdec
      have hle' : ((x.members j).map (fun e => x.coeff e * x.flow e)).sum ≤
          3 * x.load j := by
        rw [← hPval', ← hth']; exact hle
      unfold p4b_groupValX
      rw [if_pos hle']
      change zero = 0
      exact hzero'
  | false =>
      dsimp only
      simp only [Method.link_bind, Method.ensures_bind]
      have hdec : decide (Pval ≤ th) = false := htest.symm
      have hgt : ¬ Pval ≤ th := of_decide_eq_false hdec
      have hgt' : ¬ ((x.members j).map (fun e => x.coeff e * x.flow e)).sum ≤
          3 * x.load j := by
        intro h; apply hgt; rw [hPval', hth']; exact h
      refine (l3a_const_spec (((x.groupSize j : ℕ) : ℚ))).weaken ?_
      intro kq hkq
      refine (l3a_div_spec kq (x.load j)).weaken ?_
      intro hi hhi
      refine (p4b_bisectM_spec x (x.members j) th nb zero hi).weaken ?_
      intro v hv
      have hkq' : kq = (x.groupSize j : ℝ) := by
        rw [hkq]
        norm_num
      have hhi' : hi = (x.groupSize j : ℝ) / x.load j := by
        rw [hhi, hkq']
      have hzero'2 : zero = 0 := hzero'
      unfold p4b_groupValX
      rw [if_neg hgt']
      rw [hv]
      rw [hhi', hth', hzero'2]

/-! ### Mathematical facts about the trimming function -/

private lemma p4b_phiI_zero (I : BlockInstance) (X : I.Coord → ℝ) (j : Fin I.J) :
    p4b_phiI I X j 0 = I.P (I.flowOf X) j := by
  unfold p4b_phiI BlockInstance.P BlockInstance.flowOf
  apply Finset.sum_congr rfl
  intro e _
  have hden : 1 + 0 * I.coeff e * X (.inl e) = 1 := by ring
  rw [hden, div_one]

private lemma p4b_P_trimmed (I : BlockInstance) (X : I.Coord → ℝ) (lam : Fin I.J → ℝ)
    (j : Fin I.J) :
    I.P (I.flowOf (trimmed I X lam)) j = p4b_phiI I X j (lam j) := by
  unfold p4b_phiI BlockInstance.P BlockInstance.flowOf
  apply Finset.sum_congr rfl
  intro e he
  have hgrp : I.group e = j := (Finset.mem_filter.mp he).2
  simp only [trimmed, hgrp]

private lemma p4b_phiI_lipschitz (I : BlockInstance) (X : I.Coord → ℝ) (hX : I.Pos X)
    (j : Fin I.J) {l u : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u) :
    |p4b_phiI I X j l - p4b_phiI I X j u| ≤
      (I.P (I.flowOf X) j) ^ 2 * |l - u| := by
  have hdiffsum : p4b_phiI I X j l - p4b_phiI I X j u =
      ∑ e with I.group e = j,
        (I.coeff e * (X (.inl e) / (1 + l * I.coeff e * X (.inl e))) -
         I.coeff e * (X (.inl e) / (1 + u * I.coeff e * X (.inl e)))) := by
    unfold p4b_phiI
    rw [← Finset.sum_sub_distrib]
  have hterm : ∀ e : Fin I.m, I.group e = j →
      |I.coeff e * (X (.inl e) / (1 + l * I.coeff e * X (.inl e))) -
       I.coeff e * (X (.inl e) / (1 + u * I.coeff e * X (.inl e)))| ≤
        (I.coeff e * X (.inl e)) ^ 2 * |l - u| := by
    intro e _
    set a := I.coeff e
    set f := X (.inl e)
    have ha : 0 < a := I.coeff_pos e
    have hf : 0 < f := hX (.inl e)
    have hlaf : 0 ≤ l * a * f :=
      mul_nonneg (mul_nonneg hl (le_of_lt ha)) (le_of_lt hf)
    have huaf : 0 ≤ u * a * f :=
      mul_nonneg (mul_nonneg hu (le_of_lt ha)) (le_of_lt hf)
    have hdl : 0 < 1 + l * a * f := by linarith
    have hdu : 0 < 1 + u * a * f := by linarith
    have hdiff : a * (f / (1 + l * a * f)) - a * (f / (1 + u * a * f))
        = (a * f) ^ 2 * (u - l) / ((1 + l * a * f) * (1 + u * a * f)) := by
      field_simp [ne_of_gt hdl, ne_of_gt hdu]
      ring
    rw [hdiff]
    have hN : 0 ≤ (a * f) ^ 2 * |l - u| :=
      mul_nonneg (sq_nonneg _) (abs_nonneg _)
    have hD1 : 1 ≤ (1 + l * a * f) * (1 + u * a * f) := by
      nlinarith [hlaf, huaf, hdl, hdu]
    rw [abs_div, abs_of_pos (mul_pos hdl hdu)]
    have hnum : |(a * f) ^ 2 * (u - l)| = (a * f) ^ 2 * |l - u| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (a * f)), abs_sub_comm u l]
    rw [hnum]
    rw [div_le_iff₀ (mul_pos hdl hdu)]
    have hmul := mul_le_mul_of_nonneg_left hD1 hN
    simpa using hmul
  calc
    |p4b_phiI I X j l - p4b_phiI I X j u|
        = |∑ e with I.group e = j,
            (I.coeff e * (X (.inl e) / (1 + l * I.coeff e * X (.inl e))) -
             I.coeff e * (X (.inl e) / (1 + u * I.coeff e * X (.inl e))))| := by
          rw [hdiffsum]
    _ ≤ ∑ e with I.group e = j,
          |I.coeff e * (X (.inl e) / (1 + l * I.coeff e * X (.inl e))) -
           I.coeff e * (X (.inl e) / (1 + u * I.coeff e * X (.inl e)))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e with I.group e = j, (I.coeff e * X (.inl e)) ^ 2 * |l - u| := by
          apply Finset.sum_le_sum
          intro e he
          exact hterm e (Finset.mem_filter.mp he).2
    _ = (∑ e with I.group e = j, (I.coeff e * X (.inl e)) ^ 2) * |l - u| := by
          rw [Finset.sum_mul]
    _ ≤ (∑ e with I.group e = j, I.coeff e * X (.inl e)) ^ 2 * |l - u| := by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          exact Finset.sum_sq_le_sq_sum_of_nonneg
            (fun e _ => mul_nonneg (le_of_lt (I.coeff_pos e)) (le_of_lt (hX (.inl e))))
    _ = (I.P (I.flowOf X) j) ^ 2 * |l - u| := by
          unfold BlockInstance.P BlockInstance.flowOf
          rfl

private lemma p4b_groupSize_pos (I : BlockInstance) (j : Fin I.J) :
    0 < I.groupSize j := by
  unfold BlockInstance.groupSize
  rcases I.group_nonempty j with ⟨e, he⟩
  exact Finset.card_pos.mpr ⟨e, by simp [he]⟩

private lemma p4b_phiI_hi_le (I : BlockInstance) (X : I.Coord → ℝ) (hX : I.Pos X)
    (j : Fin I.J) :
    p4b_phiI I X j ((I.groupSize j : ℝ) / I.loadOf X j) ≤ I.loadOf X j := by
  set kR : ℝ := (I.groupSize j : ℝ)
  set z : ℝ := I.loadOf X j
  have hkpos_nat : 0 < I.groupSize j := p4b_groupSize_pos I j
  have hkR : 0 < kR := by
    have hkR_eq : kR = (I.groupSize j : ℝ) := rfl
    rw [hkR_eq]
    exact_mod_cast hkpos_nat
  have hz : 0 < z := hX (.inr (.inr j))
  have hterm : ∀ e : Fin I.m, I.group e = j →
      I.coeff e * (X (.inl e) / (1 + (kR / z) * I.coeff e * X (.inl e))) ≤ z / kR := by
    intro e _
    have ha : 0 < I.coeff e := I.coeff_pos e
    have hf : 0 < X (.inl e) := hX (.inl e)
    have hden : 0 < 1 + (kR / z) * I.coeff e * X (.inl e) := by
      have hnonneg : 0 ≤ (kR / z) * I.coeff e * X (.inl e) :=
        mul_nonneg (mul_nonneg (div_nonneg (le_of_lt hkR) (le_of_lt hz)) (le_of_lt ha))
          (le_of_lt hf)
      linarith
    have h1 : I.coeff e * (X (.inl e) / (1 + (kR / z) * I.coeff e * X (.inl e))) =
        (I.coeff e * X (.inl e)) /
          (1 + (kR / z) * I.coeff e * X (.inl e)) := by ring
    rw [h1, div_le_div_iff₀ hden hkR]
    have hzden : z * (1 + (kR / z) * I.coeff e * X (.inl e)) =
        z + kR * (I.coeff e * X (.inl e)) := by
      field_simp [ne_of_gt hz]
    rw [hzden]
    have hcomm : kR * (I.coeff e * X (.inl e)) =
        I.coeff e * X (.inl e) * kR := by ring
    rw [hcomm]
    linarith
  unfold p4b_phiI
  calc
    (∑ e with I.group e = j,
        I.coeff e * (X (.inl e) / (1 + (kR / z) * I.coeff e * X (.inl e))))
        ≤ ∑ e with I.group e = j, z / kR := by
          apply Finset.sum_le_sum
          intro e he
          exact hterm e (Finset.mem_filter.mp he).2
    _ = z := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.univ.filter (fun e => I.group e = j)).card =
              I.groupSize j := rfl
          rw [hcard]
          change (I.groupSize j : ℝ) * (z / kR) = z
          rw [show (I.groupSize j : ℝ) = kR from rfl]
          field_simp [ne_of_gt hkR, ne_of_gt hz]

private lemma p4b_phiList_eq_I (I : BlockInstance) (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {α h mu : ℝ}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (j : Fin I.J) (l : ℝ) :
    p4b_phiList x (x.members j) l = p4b_phiI I X j l := by
  rcases hx with ⟨_, _, _, _, _, _, _, _, _, hxmembers, hxmemnd, _, hxcoeff, hxflow, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  unfold p4b_phiList p4b_phiI
  let f : Fin I.m → ℝ := fun e =>
    x.coeff e * (x.flow e / (1 + l * x.coeff e * x.flow e))
  have hsum := l3a_list_sum_toFinset (x.members j) (hxmemnd j) f
  change (List.map f (x.members j)).sum = _
  rw [hsum]
  have hset : (x.members j).toFinset = Finset.univ.filter (fun e => I.group e = j) := by
    ext e
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hxmembers j e
  rw [hset]
  apply Finset.sum_congr rfl
  intro e _
  have hcoeff_e : x.coeff e = I.coeff e := congrFun hxcoeff e
  have hflow_e : x.flow e = I.flowOf X e := congrFun hxflow e
  simp only [f, hcoeff_e, hflow_e, BlockInstance.flowOf]

private lemma p4b_pval_eq_I (I : BlockInstance) (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {α h mu : ℝ}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (j : Fin I.J) :
    ((x.members j).map (fun e => x.coeff e * x.flow e)).sum = I.P (I.flowOf X) j := by
  rcases hx with ⟨_, _, _, _, _, _, _, _, _, hxmembers, hxmemnd, _, hxcoeff, hxflow, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  unfold BlockInstance.P BlockInstance.flowOf
  let f : Fin I.m → ℝ := fun e => x.coeff e * x.flow e
  have hsum := l3a_list_sum_toFinset (x.members j) (hxmemnd j) f
  change (List.map f (x.members j)).sum = _
  rw [hsum]
  have hset : (x.members j).toFinset = Finset.univ.filter (fun e => I.group e = j) := by
    ext e
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hxmembers j e
  rw [hset]
  apply Finset.sum_congr rfl
  intro e _
  have hcoeff_e : x.coeff e = I.coeff e := congrFun hxcoeff e
  have hflow_e : x.flow e = I.flowOf X e := congrFun hxflow e
  simp only [f, hcoeff_e, hflow_e]
  rfl

private lemma p4b_bisInterval_mem {lo hi : ℝ} {P : ℝ → Prop} {n : ℕ} (h : lo ≤ hi) :
    lo ≤ (p4b_bisInterval lo hi P n).1 ∧ (p4b_bisInterval lo hi P n).2 ≤ hi := by
  unfold p4b_bisInterval
  letI : DecidablePred P := Classical.decPred P
  exact BlockFlow.Gen.Bisection.bisectInterval_mem lo hi P n h

private lemma p4b_bisInterval_width {lo hi : ℝ} {P : ℝ → Prop} {n : ℕ} :
    (p4b_bisInterval lo hi P n).2 - (p4b_bisInterval lo hi P n).1 =
      (hi - lo) / 2 ^ n := by
  unfold p4b_bisInterval
  letI : DecidablePred P := Classical.decPred P
  exact BlockFlow.Gen.Bisection.bisectInterval_width lo hi P n

private lemma p4b_bisInterval_lower {lo hi : ℝ} {P : ℝ → Prop} {n : ℕ}
    (h : P lo) : P (p4b_bisInterval lo hi P n).1 := by
  unfold p4b_bisInterval
  letI : DecidablePred P := Classical.decPred P
  exact BlockFlow.Gen.Bisection.bisectInterval_lower lo hi P n h

private lemma p4b_bisInterval_upper {lo hi : ℝ} {P : ℝ → Prop} {n : ℕ}
    (h : ¬ P hi) : ¬ P (p4b_bisInterval lo hi P n).2 := by
  unfold p4b_bisInterval
  letI : DecidablePred P := Classical.decPred P
  exact BlockFlow.Gen.Bisection.bisectInterval_upper lo hi P n h

private lemma p4b_group_good (I : BlockInstance) (X : I.Coord → ℝ) (hX : I.Pos X)
    (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m))))
    {α h mu : ℝ} (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (nb : ℕ)
    (hnb : ∀ j, I.P (I.flowOf X) j ^ 2 * (I.groupSize j / I.loadOf X j) / 2 ^ nb ≤
      I.loadOf X j)
    (j : Fin I.J) :
    0 ≤ p4b_groupValX x j nb ∧
      p4b_groupValX x j nb * I.loadOf X j ≤ (I.groupSize j : ℝ) ∧
      (0 < p4b_groupValX x j nb →
        2 * I.loadOf X j ≤ p4b_phiI I X j (p4b_groupValX x j nb)) ∧
      p4b_phiI I X j (p4b_groupValX x j nb) ≤ 3 * I.loadOf X j := by
  have hphi_eq : ∀ l, p4b_phiList x (x.members j) l = p4b_phiI I X j l :=
    fun l => p4b_phiList_eq_I I X y st w 𝒞 x hx j l
  have hP_eq : ((x.members j).map (fun e => x.coeff e * x.flow e)).sum =
      I.P (I.flowOf X) j := p4b_pval_eq_I I X y st w 𝒞 x hx j
  have hphi0 : p4b_phiList x (x.members j) 0 = I.P (I.flowOf X) j := by
    rw [hphi_eq 0, p4b_phiI_zero]
  rcases hx with ⟨_, _, _, hxgs, _, _, _, _, _, _, _, _, _, _, _, hxload, _, _, _, _, _, _,
    _, _, _, _, _, _, _⟩
  have hload_j : x.load j = I.loadOf X j := congrFun hxload j
  have hgs_j : x.groupSize j = I.groupSize j := congrFun hxgs j
  have hzI : 0 < I.loadOf X j := hX (.inr (.inr j))
  have hz_x : 0 < x.load j := by rw [hload_j]; exact hzI
  have hk_nat : 0 < I.groupSize j := p4b_groupSize_pos I j
  have hkI : 0 < (I.groupSize j : ℝ) := by exact_mod_cast hk_nat
  have hk_x : 0 < (x.groupSize j : ℝ) := by rw [hgs_j]; exact hkI
  unfold p4b_groupValX
  split_ifs with hle
  · refine ⟨le_rfl, ?_, ?_, ?_⟩
    · simp
    · intro h0; linarith
    · rw [p4b_phiI_zero]
      have hle' : I.P (I.flowOf X) j ≤ 3 * I.loadOf X j := by
        rw [← hP_eq, ← hload_j]
        exact hle
      exact hle'
  · set u : ℝ := p4b_bisUpper 0 ((x.groupSize j : ℝ) / x.load j)
      (fun t => 3 * x.load j < p4b_phiList x (x.members j) t) nb with hu_def
    set hi : ℝ := (x.groupSize j : ℝ) / x.load j with hi_def
    set Q : ℝ → Prop := fun t => 3 * x.load j < p4b_phiList x (x.members j) t with Q_def
    have hu_eq : u = p4b_bisUpper 0 hi Q nb := by
      rw [hu_def, hi_def, Q_def]
    have hu_int : u = (p4b_bisInterval 0 hi Q nb).2 := by
      rw [hu_eq]; rfl
    set l : ℝ := (p4b_bisInterval 0 hi Q nb).1 with hl_def
    have hhi_I : hi = (I.groupSize j : ℝ) / I.loadOf X j := by
      rw [hi_def, hgs_j, hload_j]
    have hhi_pos : 0 < hi := by
      rw [hhi_I]
      exact div_pos hkI hzI
    have hhi_nonneg : 0 ≤ hi := le_of_lt hhi_pos
    have hmem := p4b_bisInterval_mem (lo := 0) (hi := hi) (P := Q) (n := nb) hhi_nonneg
    have hl_nonneg : 0 ≤ l := by
      rw [hl_def]; exact hmem.1
    have hu_le_hi : u ≤ hi := by
      rw [hu_int]; exact hmem.2
    have hwidth : u - l = hi / 2 ^ nb := by
      have hw := p4b_bisInterval_width (lo := 0) (hi := hi) (P := Q) (n := nb)
      rw [sub_zero, ← hu_int, ← hl_def] at hw
      exact hw
    have hwidth_pos : 0 < u - l := by
      rw [hwidth]
      exact div_pos hhi_pos (by positivity)
    have hlu : l ≤ u := by linarith
    have hu_nonneg : 0 ≤ u := by linarith
    have hP0 : Q 0 := by
      rw [Q_def]
      have hlt : 3 * x.load j < ((x.members j).map (fun e => x.coeff e * x.flow e)).sum := by
        by_contra h
        exact hle (le_of_not_gt h)
      change 3 * x.load j < p4b_phiList x (x.members j) 0
      rw [hphi0, ← hP_eq]
      exact hlt
    have hl_propQ : Q l := p4b_bisInterval_lower (lo := 0) (hi := hi) (P := Q) (n := nb) hP0
    have hl_prop : 3 * I.loadOf X j < p4b_phiI I X j l := by
      rw [Q_def] at hl_propQ
      rw [← hphi_eq l, ← hload_j]
      exact hl_propQ
    have hQhi : ¬ Q hi := by
      rw [Q_def]
      change ¬ (3 * x.load j < p4b_phiList x (x.members j) hi)
      have hlephi : p4b_phiList x (x.members j) hi ≤ 3 * x.load j := by
        rw [hphi_eq hi, hhi_I, hload_j]
        have h := p4b_phiI_hi_le I X hX j
        linarith
      exact not_lt.mpr hlephi
    have hu_notQ : ¬ Q u := p4b_bisInterval_upper (lo := 0) (hi := hi) (P := Q) (n := nb) hQhi
    have hu_notQ' : ¬ (3 * x.load j < p4b_phiList x (x.members j) u) := by
      intro h; exact hu_notQ (by rw [Q_def]; exact h)
    have hphi_u_le_x : p4b_phiList x (x.members j) u ≤ 3 * x.load j :=
      le_of_not_gt hu_notQ'
    have hphi_u_le : p4b_phiI I X j u ≤ 3 * I.loadOf X j := by
      rw [← hphi_eq u, ← hload_j]
      exact hphi_u_le_x
    have hlip := p4b_phiI_lipschitz I X hX j hl_nonneg hu_nonneg
    have hlu_abs : |l - u| = u - l := by
      rw [abs_of_nonpos (by linarith)]
      ring
    have hdiff_le : p4b_phiI I X j l - p4b_phiI I X j u ≤
        (I.P (I.flowOf X) j) ^ 2 * (u - l) := by
      rw [hlu_abs] at hlip
      exact le_trans (le_abs_self _) hlip
    have htol : (I.P (I.flowOf X) j) ^ 2 * (u - l) ≤ I.loadOf X j := by
      calc
        (I.P (I.flowOf X) j) ^ 2 * (u - l)
            = (I.P (I.flowOf X) j) ^ 2 *
                (((I.groupSize j : ℝ) / I.loadOf X j) / 2 ^ nb) := by
              rw [hwidth, hhi_I]
        _ = (I.P (I.flowOf X) j) ^ 2 *
              ((I.groupSize j : ℝ) / I.loadOf X j) / 2 ^ nb := by ring
        _ ≤ I.loadOf X j := hnb j
    have hphi_u_ge : 2 * I.loadOf X j ≤ p4b_phiI I X j u := by
      have h1 : p4b_phiI I X j l - p4b_phiI I X j u ≤ I.loadOf X j :=
        le_trans hdiff_le htol
      linarith
    refine ⟨hu_nonneg, ?_, ?_, hphi_u_le⟩
    · have hmul : u * I.loadOf X j ≤ hi * I.loadOf X j :=
        mul_le_mul_of_nonneg_right hu_le_hi (le_of_lt hzI)
      have hhi_mul : hi * I.loadOf X j = (I.groupSize j : ℝ) := by
        rw [hhi_I]
        field_simp [ne_of_gt hzI]
      rwa [hhi_mul] at hmul
    · intro _
      exact hphi_u_ge

/-! ### Main specifications -/

theorem trimLamM_spec (I : BlockInstance) (X : I.Coord → ℝ) (hX : I.Pos X) (y : I.Row → ℝ)
    (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {α h mu : ℝ}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu) (nb : ℕ)
    (hnb : ∀ j, I.P (I.flowOf X) j ^ 2 * (I.groupSize j / I.loadOf X j) / 2 ^ nb ≤
      I.loadOf X j) :
    ((trimLamM x nb).link exact).Ensures (fun lam =>
      Admissible I X lam ∧ ∀ j, I.P (I.flowOf (trimmed I X lam)) j ≤ 3 * I.loadOf X j) := by
  unfold trimLamM
  refine (l3a_buildFinArray_spec (f := fun j => p4b_groupM x j nb)
    (F := fun j => p4b_groupValX x j nb) (init := fun _ => default)
    (fun j => p4b_groupM_spec x j nb) (List.finRange I.J)
    (List.nodup_finRange I.J)).weaken ?_
  intro lam hlam
  have hlam_eq : ∀ j, lam j = p4b_groupValX x j nb :=
    fun j => hlam.1 j (List.mem_finRange j)
  have hgood : ∀ j, 0 ≤ lam j ∧
      lam j * I.loadOf X j ≤ (I.groupSize j : ℝ) ∧
      (0 < lam j → 2 * I.loadOf X j ≤ p4b_phiI I X j (lam j)) ∧
      p4b_phiI I X j (lam j) ≤ 3 * I.loadOf X j := by
    intro j
    rw [hlam_eq j]
    exact p4b_group_good I X hX y st w 𝒞 x hx nb hnb j
  constructor
  · unfold Admissible
    intro j
    rcases hgood j with ⟨h0, hle, hadm, hup⟩
    refine ⟨h0, hle, ?_⟩
    intro hpos
    rw [p4b_P_trimmed I X lam j]
    exact hadm hpos
  · intro j
    rw [p4b_P_trimmed I X lam j]
    exact (hgood j).2.2.2

theorem trimLamM_within {V : Type} [Inhabited V] {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (nb : ℕ) (hCost : ℕ) :
    (trimLamM x nb).Within (opFee hCost)
      (20 * (J + 1) + 20 * (nb + 2) * ∑ j, ((x.members j).length + 1)) := by
  unfold trimLamM
  let c : Fin J → ℕ := fun j =>
    7 + 2 * (x.members j).length + nb * (5 + 6 * (x.members j).length)
  have hbuild := l3a_buildFinArray_within_var
    (f := fun j => p4b_groupM x j nb) (init := fun _ => default) hCost c
    (fun j => p4b_groupM_within x j nb hCost) (List.finRange J)
  refine hbuild.mono ?_
  rw [l3a_finRange_sum_comm]
  calc
    ∑ j, c j ≤ ∑ j, 20 * (nb + 2) * ((x.members j).length + 1) := by
      apply Finset.sum_le_sum
      intro j _
      dsimp [c]
      have hd : 0 ≤ (x.members j).length := Nat.zero_le _
      have hnb0 : 0 ≤ nb := Nat.zero_le _
      nlinarith
    _ = 20 * (nb + 2) * ∑ j, ((x.members j).length + 1) := by
      rw [← Finset.mul_sum]
    _ ≤ 20 * (J + 1) + 20 * (nb + 2) * ∑ j, ((x.members j).length + 1) := by
      omega

end BlockFlow.Impl

namespace BlockFlow.Impl

open Engine BlockFlow.Spec

/-- Characterize the trimming method by its three recursive callbacks.
A measured implementation can supply the projected callbacks and
establish these local equations without using any private declaration. -/
-- Sketch: First identify the list recursion, then the bounded
-- interval recursion, and finally the group callback. Substitute
-- the three callback equalities in the gather.
theorem trimLamM_of_recursors {V : Type} [Inhabited V] {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (nb : ℕ)
    (phi : V → List (Fin m) → Method (OpRet V) V)
    (bisect : List (Fin m) → V → ℕ → V → V → Method (OpRet V) V)
    (group : Fin J → ℕ → Method (OpRet V) V)
    (hp0 : ∀ l, phi l [] = l3a_const 0)
    (hp1 : ∀ l e es, phi l (e :: es) = (do
      let p ← l3a_mul (x.coeff e) (x.flow e)
      let lp ← l3a_mul l p
      let one ← l3a_const 1
      let den ← l3a_add one lp
      let term ← l3a_div p den
      let r ← phi l es
      l3a_add term r))
    (hb0 : ∀ es th lo hi, bisect es th 0 lo hi = pure hi)
    (hb1 : ∀ es th k lo hi, bisect es th (k+1) lo hi = (do
      let s ← l3a_add lo hi
      let two ← l3a_const 2
      let mid ← l3a_div s two
      let pm ← phi mid es
      let b ← l3a_le pm th
      match b with
      | true => bisect es th k lo mid
      | false => bisect es th k mid hi))
    (hg : ∀ j k, group j k = (do
      let zero ← l3a_const 0
      let c3 ← l3a_const 3
      let z := x.load j
      let th ← l3a_mul c3 z
      let Pval ← l3a_Pmembers x zero (x.members j)
      let test ← l3a_le Pval th
      match test with
      | true => pure zero
      | false =>
        let kq ← l3a_const (x.groupSize j : ℚ)
        let hi ← l3a_div kq z
        bisect (x.members j) th k zero hi)) :
    trimLamM x nb = l3a_buildFinArray (fun j => group j nb) (fun _ => default) (List.finRange J) := by
  have hphi : ∀ l es, phi l es = p4b_sumPhi x l es := by
    intro l es
    induction es with
    | nil => exact hp0 l
    | cons e es ih => rw [hp1, p4b_sumPhi, ih]
  have hbis : ∀ es th k lo hi, bisect es th k lo hi = p4b_bisectM x es th k lo hi := by
    intro es th k
    induction k with
    | zero => exact hb0 es th
    | succ k ih =>
      intro lo hi
      rw [hb1, p4b_bisectM]
      simp only [hphi, ih]
  have hgroup : ∀ j k, group j k = p4b_groupM x j k := by
    intro j k
    rw [hg, p4b_groupM]
    simp only [hbis]
  simp only [trimLamM, hgroup]

end BlockFlow.Impl
