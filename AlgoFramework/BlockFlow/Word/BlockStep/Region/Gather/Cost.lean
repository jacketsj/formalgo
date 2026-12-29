import BlockFlow.Word.BlockStep.Region.Gather.Regions

/-! # Cost bound of `gatherRegion` under `GatherBounded`

Shows that `gatherRegion.plan.cost (y.1.2, y.2)` is linear in `blockSize y + 1`
and `w + 1` whenever `GatherBounded w y` holds. -/

namespace BlockFlow.Word.BlockStep.Region.Gather

open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.SignedRatio
open Engine.RationalWords (encode decode reduceWork)
open BlockFlow.Ipm.Nonlinear.Words.Runtime
open BlockFlow.Word.BlockStep

set_option synthInstance.maxSize 16384
set_option maxRecDepth 8192

/-! ## Arithmetic and logarithm helpers -/

private theorem absP_le_magnitude (p : Parts) : absP p ≤ magnitude p := by
  unfold absP magnitude
  omega

private theorem magnitude_nz (n : ℕ) (p : Parts) : magnitude (nz n p) ≤ magnitude p := by
  unfold nz magnitude
  by_cases h : n = 0 <;> simp [h]

private theorem magnitude_add_le (a b : Parts) :
    magnitude (FixedGrid.add a b) ≤ magnitude a + magnitude b := by
  have h := FixedGrid.normalize_magnitude (a.1 + b.1, a.2 + b.2)
  unfold FixedGrid.add magnitude at h ⊢
  omega

private theorem magnitude_sub_le (a b : Parts) :
    magnitude (FixedGrid.sub a b) ≤ magnitude a + magnitude b := by
  have h := FixedGrid.normalize_magnitude (a.1 + b.2, a.2 + b.1)
  unfold FixedGrid.sub magnitude at h ⊢
  omega

private theorem magnitude_rawMul_le (a b : Parts) :
    magnitude (rawMul a b) ≤ magnitude a * magnitude b := by
  have h := FixedGrid.normalize_magnitude (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1)
  unfold rawMul magnitude at h ⊢
  have heq : a.1 * b.1 + a.2 * b.2 + (a.1 * b.2 + a.2 * b.1) = (a.1 + a.2) * (b.1 + b.2) := by
    ring
  omega

private theorem magnitude_scale (s : ℕ) (p : Parts) :
    magnitude (scale s p) = s * magnitude p := by
  unfold scale magnitude
  ring

private theorem log2_mono {a b : ℕ} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) h

private theorem log2_le_of_le_pow {a k : ℕ} (h : a ≤ 2 ^ k) : a.log2 ≤ k :=
  (log2_mono h).trans (le_of_eq (Nat.log2_two_pow (n := k)))

private theorem clogW_le_log2_succ (k : ℕ) : clogW k ≤ k.log2 + 1 := by
  unfold clogW
  split
  · omega
  · have h := log2_mono (Nat.sub_le k 1)
    omega

private theorem log2_mul_le (a b : ℕ) : (a * b).log2 ≤ a.log2 + b.log2 + 1 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  have h1 : a < 2 ^ (a.log2 + 1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self one_lt_two a
  have h2 : b < 2 ^ (b.log2 + 1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self one_lt_two b
  have h3 : a * b < 2 ^ (a.log2 + b.log2 + 2) := by
    calc a * b < 2 ^ (a.log2 + 1) * 2 ^ (b.log2 + 1) := Nat.mul_lt_mul'' h1 h2
      _ = 2 ^ (a.log2 + b.log2 + 2) := by rw [← pow_add]; congr 1; omega
  have h4 : (a * b).log2 < a.log2 + b.log2 + 2 := by
    rw [Nat.log2_eq_log_two]
    exact Nat.log_lt_of_lt_pow (Nat.mul_pos ha hb).ne' h3
  omega

private theorem succ_le_two_pow (q : ℕ) : q + 1 ≤ 2 ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ']
    omega

/-- Key amortization lemma: if `x ≤ 2 ^ w` and `x ≤ L`, then `x * L.log2 ≤ L * (w + 1)`. -/
private theorem mul_log2_le {x L w : ℕ} (hx : x ≤ 2 ^ w) (hxL : x ≤ L) :
    x * L.log2 ≤ L * (w + 1) := by
  by_cases hL : L ≤ 2 ^ w
  · have hlog : L.log2 ≤ w := log2_le_of_le_pow hL
    calc x * L.log2 ≤ L * w := Nat.mul_le_mul hxL hlog
      _ ≤ L * (w + 1) := Nat.mul_le_mul_left L (by omega)
  · have hpos : 0 < 2 ^ w := Nat.pow_pos (by decide)
    set q := L / 2 ^ w with hqdef
    have hdiv : 2 ^ w * q ≤ L := Nat.mul_div_le L (2 ^ w)
    have hlt : L < 2 ^ w * (q + 1) := by
      have := Nat.lt_div_mul_add (a := L) hpos
      rw [Nat.mul_comm] at this
      rw [Nat.mul_add, mul_one]
      omega
    have hpow : L < 2 ^ (w + q) := by
      calc L < 2 ^ w * (q + 1) := hlt
        _ ≤ 2 ^ w * 2 ^ q := Nat.mul_le_mul_left _ (succ_le_two_pow q)
        _ = 2 ^ (w + q) := (pow_add 2 w q).symm
    have hlog : L.log2 ≤ w + q := log2_le_of_le_pow hpow.le
    calc x * L.log2 ≤ 2 ^ w * (w + q) := Nat.mul_le_mul hx hlog
      _ = 2 ^ w * w + 2 ^ w * q := Nat.mul_add _ _ _
      _ ≤ L * w + L := Nat.add_le_add (Nat.mul_le_mul_right w (by omega)) hdiv
      _ = L * (w + 1) := by ring

private theorem fits_encode_nat_div {a b w : ℕ} (hb : 0 < b)
    (h : SignedRatio.Fits (encode ((a : ℚ) / b)) w) : a ≤ 2 ^ w * b := by
  set r : ℚ := (a : ℚ) / b with hr
  have hmag : r.num.natAbs ≤ 2 ^ w := by
    rw [← Engine.RationalWords.encode_magnitude r]
    exact h.num
  have hq : r ≤ (2 ^ w : ℚ) := by
    have h1 : r ≤ |r| := le_abs_self r
    have h2 : |r| = (r.num.natAbs : ℚ) / (r.den : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den r]
      rw [abs_div, abs_of_pos (by exact_mod_cast r.den_pos : (0 : ℚ) < r.den)]
      simp only [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have h3 : (r.num.natAbs : ℚ) / (r.den : ℚ) ≤ (r.num.natAbs : ℚ) :=
      div_le_self (by positivity) (by exact_mod_cast r.den_pos : (1 : ℚ) ≤ r.den)
    have h4 : (r.num.natAbs : ℚ) ≤ (2 ^ w : ℚ) := by exact_mod_cast hmag
    linarith
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hmul : (a : ℚ) ≤ (2 ^ w : ℚ) * b := (div_le_iff₀ hb').mp hq
  exact_mod_cast hmul

private theorem read_bound {α : Type} [Inhabited α] (P : α → Prop) (xs : List α) (i : ℕ)
    (h : ∀ a ∈ xs, P a) (h0 : P default) : P (Storage.read xs i) := by
  unfold Storage.read Coordinates.read
  cases he : xs[i]? with
  | none => exact h0
  | some a => exact h a (List.mem_of_getElem? he)

/-! ## Bounds on `hRegion`, `qRegion` and `predP` -/

private theorem hK_le_pow {m w : ℕ} (hm : 0 < m) {v : Parts} (hv : magnitude v ≤ 2 ^ w) :
    hK m v ≤ 2 ^ w + 2 := by
  have habs : absP v ≤ 2 ^ w := (absP_le_magnitude v).trans hv
  unfold hK
  refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hm).2 ?_)
  have h1 : absP v ≤ absP v * m := Nat.le_mul_of_pos_right _ hm
  have h2 : (absP v + 2).succ * m = absP v * m + 3 * m := by
    rw [Nat.succ_eq_add_one]; ring
  have h3 : (2 ^ w + 2).succ * m = 2 ^ w * m + 3 * m := by
    rw [Nat.succ_eq_add_one]; ring
  have h4 : absP v * m ≤ 2 ^ w * m := Nat.mul_le_mul_right m habs
  omega

private theorem hE_le_w {m w : ℕ} (hm : 0 < m) {v : Parts} (hv : magnitude v ≤ 2 ^ w) :
    hE m v ≤ w + 2 := by
  have hk := hK_le_pow hm hv
  have hpow : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hk2 : hK m v ≤ 2 ^ (w + 2) := by
    calc hK m v ≤ 2 ^ w + 2 := hk
      _ ≤ 2 ^ w + 2 * 2 ^ w := by omega
      _ ≤ 2 ^ (w + 2) := by rw [pow_add]; omega
  have hlog : (hK m v).log2 ≤ w + 2 := log2_le_of_le_pow hk2
  have hclog := clogW_le_log2_succ (hK m v)
  unfold hE
  omega

private theorem hRegion_cost_le {f m w : ℕ} (hm : 0 < m) {v : Parts} (hv : magnitude v ≤ 2 ^ w) :
    hRegion.plan.cost (f, m, v) ≤ 10 * w + 42 := by
  have hk := hK_le_pow hm hv
  have hpow : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hk2 : hK m v ≤ 2 ^ (w + 2) := by
    calc hK m v ≤ 2 ^ w + 2 := hk
      _ ≤ 2 ^ w + 2 * 2 ^ w := by omega
      _ ≤ 2 ^ (w + 2) := by rw [pow_add]; omega
  have hlog : (hK m v).log2 ≤ w + 2 := log2_le_of_le_pow hk2
  have hclog : clogW (hK m v) ≤ w + 3 := (clogW_le_log2_succ _).trans (by omega)
  have hlog2 : (clogW (hK m v)).log2 ≤ w + 3 :=
    (Nat.log2_le_self _).trans hclog
  rw [hRegion_cost]
  unfold clogWork powWork hArg
  dsimp only
  omega

private theorem qRegion_cost_le {q : QIn} {w : ℕ} (hm : 0 < q.2.2.1)
    (hv : magnitude (qPred q).V ≤ 2 ^ w) :
    qRegion.plan.cost q ≤ 18 * w + 95 := by
  have hh : hRegion.plan.cost (q.1, q.2.2.1, q.2.2.2.2.2.1) ≤ 10 * w + 42 :=
    hRegion_cost_le (f := q.1) hm hv
  have he := hE_le_w hm hv
  have hqK : qK (qMid q) ≤ hE q.2.2.1 (qPred q).V + 3 :=
    invLoop_le (f := q.1) hm q.2.2.2.1 (qPred q)
  have hqK_w : qK (qMid q) ≤ w + 5 := by omega
  have hlogK : (qK (qMid q)).log2 ≤ w + 5 := (Nat.log2_le_self _).trans hqK_w
  have hinvE : (qPow (clogW (qK (qMid q)), qMid q)).2 ≤ w + 5 := by
    unfold qPow qMid qArg invE
    dsimp only
    change (absP (predY' q.1 q.2.2.1 q.2.2.2.1 (qPred q)) + predYd q.1 q.2.2.1 (qPred q) - 1) /
      predYd q.1 q.2.2.1 (qPred q) - 1 ≤ w + 5
    have := invLoop_le (f := q.1) hm q.2.2.2.1 (qPred q)
    omega
  rw [qRegion_cost]
  unfold clogWork powWork
  omega

private theorem absP_predY'_le {f m : ℕ} (hm : 0 < m) (U : Parts) (p : PredIn) :
    absP (predY' f m U p) ≤ (hE m p.V + 2) * predYd f m p := by
  have hc := absP_clampP (200 * predB m p) ((hE m p.V + 1) * (m * 2 ^ hE m p.V))
    (m * 2 ^ hE m p.V) (hq f m p.V).1
    (FixedGrid.sub (scale (200 * predB m p) (hq f m p.V).1) (scale m
      (FixedGrid.add (FixedGrid.add (scale (hq f m p.V).2 p.G)
        (scale (2 ^ hE m p.V) p.Dt)) (rawMul U (hq f m p.V).1))))
    (by
      have : absP (hq f m p.V).1 = hNum f m p.V (hE m p.V) (2 ^ hE m p.V) := by
        unfold hq sgn
        by_cases hle : p.V.2 ≤ p.V.1 <;> simp [hle, absP]
      rw [this]
      exact hNum_le hm f p.V)
  refine hc.trans (le_of_eq ?_)
  unfold predYd hq
  ring

private theorem magnitude_predP_le {f n m w : ℕ} (hm : 0 < m) (hn : n ≤ 2 ^ w)
    (U : Parts) (p : PredIn) (hv : magnitude p.V ≤ 2 ^ w) :
    magnitude (predP f n m U p) ≤ 2 ^ (3 * w + 8) := by
  have hYd : 0 < predYd f m p := predYd_pos hm p
  have h1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hpowV : 2 ^ hE m p.V ≤ 4 * 2 ^ w := by
    have t1 := two_pow_hE m p.V
    have t2 := hK_le_pow hm hv
    omega
  have hpowE : 2 ^ invE (absP (predY' f m U p)) (predYd f m p) ≤ 32 * 2 ^ w := by
    have t1 := two_pow_invE f m U p
    omega
  have heV : hE m p.V + 3 ≤ 5 * 2 ^ w := by
    have t1 := hE_le_w hm hv
    have t2 : w + 1 ≤ 2 ^ w := succ_le_two_pow w
    omega
  have hb : absP (predY' f m U p) + predYd f m p ≤ (hE m p.V + 3) * predYd f m p := by
    have t1 := absP_predY'_le (f := f) hm U p
    have : (hE m p.V + 3) * predYd f m p = (hE m p.V + 2) * predYd f m p + predYd f m p := by ring
    omega
  set I := invNum f (absP (predY' f m U p)) (predYd f m p)
    (invE (absP (predY' f m U p)) (predYd f m p))
    (2 ^ invE (absP (predY' f m U p)) (predYd f m p)) with hIdef
  have hI : I ≤ 160 * 2 ^ (2 * w) * predYd f m p := by
    have hI0 : I ≤ 2 ^ invE (absP (predY' f m U p)) (predYd f m p) *
        (absP (predY' f m U p) + predYd f m p) := by
      unfold I invNum
      split
      · exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      · exact Nat.zero_le _
    calc I ≤ 2 ^ invE (absP (predY' f m U p)) (predYd f m p) *
            ((hE m p.V + 3) * predYd f m p) := hI0.trans (Nat.mul_le_mul_left _ hb)
      _ ≤ (32 * 2 ^ w) * ((5 * 2 ^ w) * predYd f m p) :=
            Nat.mul_le_mul hpowE (Nat.mul_le_mul_right _ heV)
      _ = 160 * 2 ^ (2 * w) * predYd f m p := by rw [two_mul, pow_add]; ring
  have hfloor : magnitude (predP f n m U p) ≤ (n * I + predYd f m p) / predYd f m p := by
    unfold predP floorP magnitude
    dsimp only
    rw [← hIdef]
    by_cases hle : (predY' f m U p).2 ≤ (predY' f m U p).1
    · simp only [hle, if_true, Nat.add_zero]
      exact Nat.div_le_div_right (Nat.le_add_right _ _)
    · simp only [hle, if_false, Nat.zero_add]
      exact Nat.div_le_div_right (Nat.sub_le _ _)
  have hdiv : (n * I + predYd f m p) / predYd f m p ≤ 160 * 2 ^ (3 * w) + 1 := by
    have hnum : n * I + predYd f m p ≤ (160 * 2 ^ (3 * w) + 1) * predYd f m p := by
      calc n * I + predYd f m p
          ≤ 2 ^ w * (160 * 2 ^ (2 * w) * predYd f m p) + predYd f m p :=
            Nat.add_le_add_right (Nat.mul_le_mul hn hI) _
        _ = (160 * 2 ^ (3 * w) + 1) * predYd f m p := by
            rw [show 3 * w = w + 2 * w by omega, pow_add]; ring
    exact (Nat.div_le_div_right hnum).trans (by rw [Nat.mul_div_cancel _ hYd])
  have hpow3 : 160 * 2 ^ (3 * w) + 1 ≤ 2 ^ (3 * w + 8) := by
    have : 1 ≤ 2 ^ (3 * w) := Nat.one_le_two_pow
    rw [pow_add]
    omega
  exact hfloor.trans (hdiv.trans hpow3)

/-! ## Scatter magnitude bound on `x.cols.2` -/

private theorem bank_scatter_mag (x : In) (P : Parts) {B D W : ℕ}
    (hP : magnitude P ≤ D) (rows : List Incident.Row)
    (hrows : ∀ row ∈ rows, magnitude (nz x.n row.2.2) ≤ W)
    (bank : List Parts) (hb : ∀ p ∈ bank, magnitude p ≤ B) :
    ∀ p ∈ rows.foldl (x.scatter P) bank, magnitude p ≤ B + rows.length * (W * D) := by
  induction rows generalizing bank B with
  | nil =>
    intro p hp
    simpa using hb p hp
  | cons row rows ih =>
    have hr := hrows row (by simp)
    have hread : magnitude (Storage.read bank row.2.1) ≤ B :=
      read_bound (fun p => magnitude p ≤ B) bank row.2.1 hb (Nat.zero_le _)
    have hmul : magnitude (rawMul (nz x.n row.2.2) P) ≤ W * D :=
      (magnitude_rawMul_le _ _).trans (Nat.mul_le_mul hr hP)
    have hnext : ∀ p ∈ x.scatter P bank row, magnitude p ≤ B + W * D := by
      intro p hp
      unfold In.scatter at hp
      rcases List.mem_or_eq_of_mem_set hp with hmem | rfl
      · exact (hb p hmem).trans (Nat.le_add_right _ _)
      · exact (magnitude_add_le _ _).trans (Nat.add_le_add hread hmul)
    intro p hp
    have h := ih (B := B + W * D) (fun r hr' => hrows r (by simp [hr']))
      (x.scatter P bank row) hnext p hp
    rw [List.length_cons, Nat.succ_mul]
    omega

private theorem cols_bank_mag (x : In) {W D : ℕ}
    (hP : ∀ c < x.ncols, magnitude (x.price c) ≤ D)
    (hR : ∀ c < x.ncols, ∀ k < x.colCount c, magnitude (nz x.n (x.row c k).2.2) ≤ W)
    (j : ℕ) :
    magnitude (Storage.read x.cols.2 j) ≤
      ((List.range x.ncols).map x.colCount).sum * (W * D) := by
  suffices h : ∀ cs : List ℕ, (∀ c ∈ cs, c < x.ncols) →
      ∀ s : ℕ × List Parts, ∀ B, (∀ p ∈ s.2, magnitude p ≤ B) →
        ∀ p ∈ (cs.foldl x.colStep s).2,
          magnitude p ≤ B + (cs.map x.colCount).sum * (W * D) by
    have hall := h (List.range x.ncols) (fun c hc => List.mem_range.mp hc) (0, x.bank0) 0
      (fun p hp => by
        have : p = (0, 0) := List.eq_of_mem_replicate hp
        subst this
        simp [magnitude])
    exact read_bound (fun p => magnitude p ≤ ((List.range x.ncols).map x.colCount).sum * (W * D))
      x.cols.2 j (fun p hp => by simpa using hall p hp) (Nat.zero_le _)
  intro cs hcs
  induction cs with
  | nil =>
    intro s B hB p hp
    simpa using hB p hp
  | cons c cs ih =>
    intro s B hB p hp
    have hc : c < x.ncols := hcs c (by simp)
    have hfold : (x.colStep s c).2 =
        ((List.range (x.colCount c)).map (x.row c)).foldl (x.scatter (x.price c)) s.2 := by
      rw [List.foldl_map]; rfl
    have hstep : ∀ q ∈ (x.colStep s c).2, magnitude q ≤ B + x.colCount c * (W * D) := by
      intro q hq
      rw [hfold] at hq
      have hm := bank_scatter_mag x (x.price c) (hP c hc)
        ((List.range (x.colCount c)).map (x.row c))
        (fun row hrow => by
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hrow
          exact hR c hc k (List.mem_range.mp hk))
        s.2 hB q hq
      simpa only [List.length_map, List.length_range] using hm
    have hrest := ih (fun d hd => hcs d (by simp [hd])) (x.colStep s c)
      (B + x.colCount c * (W * D)) hstep p hp
    rw [List.map_cons, List.sum_cons, Nat.add_mul]
    omega

/-! ## Relating `blockSize y` to `In` -/

private theorem blockSize_eq {S : Type} (y : Ctx S × TickWords.Selected) :
    let x : In := (y.1.2, y.2)
    blockSize y = x.len + x.ncols + ((List.range x.ncols).map x.colCount).sum := by
  intro x
  unfold blockSize
  dsimp only
  have h1 : (Segments.slice y.1.2.2.2 (blockOf y.2)).length = x.len := by
    change (Segments.slice x.1.2.2 x.block).length = x.len
    rw [members_eq, List.length_map, List.length_range]
  have h2 : (columnsAt y.2.2 (blockOf y.2)).length = x.ncols := by
    change (columnsAt x.static x.block).length = x.ncols
    rw [columnsAt_eq, List.length_map, List.length_range]
  have h3 : ((columnsAt y.2.2 (blockOf y.2)).map fun col => col.2.2.length).sum =
      ((List.range x.ncols).map x.colCount).sum := by
    change ((columnsAt x.static x.block).map fun col => col.2.2.length).sum = _
    rw [columnsAt_eq, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
    simp [In.column]
  rw [h1, h2, h3]

/-! ## Main cost bound -/

theorem gatherRegion_cost_le {S : Type} (y : Ctx S × TickWords.Selected) (w : ℕ)
    (hb : GatherBounded w y) :
    gatherRegion.plan.cost (y.1.2, y.2) ≤ 350 * (blockSize y + 1) * (w + 1) := by
  set x : In := (y.1.2, y.2) with hxdef
  have hBS : blockSize y = x.len + x.ncols + ((List.range x.ncols).map x.colCount).sum :=
    blockSize_eq y
  have hm_pos : 0 < x.m := mpos x
  have hpow1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  -- Basic `w`-bounds from `GatherBounded w y`
  have hxlen : x.len ≤ 2 ^ w := by
    have hp := hb.packet.size
    unfold Packet.size packetAt gather at hp
    dsimp only at hp
    rw [List.length_mapIdx] at hp
    change (Segments.slice x.1.2.2 x.block).length ≤ 2 ^ w at hp
    rwa [members_eq, List.length_map, List.length_range] at hp
  have hxn : x.n ≤ 2 ^ w := hb.grid
  have hxm : x.m ≤ 2 ^ w := max_le hxn hpow1
  have hxmu : magnitude x.mu ≤ 2 ^ w := (magnitude_nz x.n _).trans hb.mu
  have hprimal : ∀ a, magnitude (x.primal a) ≤ 2 ^ w := fun a =>
    (magnitude_nz x.n _).trans
      (read_bound (fun p => magnitude p ≤ 2 ^ w) y.2.1.2.2.1.1 a hb.primals (Nat.zero_le _))
  have hcolV : ∀ j, magnitude (nz x.n (Storage.read x.state.1.2.1 j).1) ≤ 2 ^ w := fun j =>
    (magnitude_nz x.n _).trans
      (read_bound (fun a : Parts × Parts × ℕ => magnitude a.1 ≤ 2 ^ w) y.2.1.2.2.1.2.1 j
        (fun a ha => (hb.columns a ha).1) (Nat.zero_le _))
  have hrowW : ∀ c < x.ncols, ∀ k < x.colCount c, magnitude (nz x.n (x.row c k).2.2) ≤ 2 ^ w := by
    intro c hc k hk
    have hcol_mem : x.column c ∈ columnsAt y.2.2 (blockOf y.2) := by
      change x.column c ∈ columnsAt x.static x.block
      rw [columnsAt_eq]
      exact List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩
    have hrow_mem : x.row c k ∈ (x.column c).2.2 :=
      List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
    exact (magnitude_nz x.n _).trans ((hb.static (x.column c) hcol_mem).2 (x.row c k) hrow_mem)
  -- Bound on `Rn = x.rateN x.primalSum x.cols.1`
  set Rn := x.rateN x.primalSum x.cols.1 with hRndef
  have hRn : Rn ≤ 2 ^ (3 * w) := by
    have hfits : SignedRatio.Fits (packetAt y).1.2.2.2.2.1.2.2.2 w := by
      apply hb.packet.scalar
      simp
    have hrate_eq : (packetAt y).1.2.2.2.2.1.2.2.2 = encode ((Rn : ℚ) / (x.m * x.m : ℕ)) := by
      unfold packetAt gather
      dsimp only
      change encode (rateQ x.n (x.1.2.1.getD x.block default).2.2.2
        (Segments.slice x.1.2.2 x.block) (columnsAt x.static x.block) x.state) = _
      rw [getD_eq_read]
      change encode (rateQ x.n x.head.2.2.2 (Segments.slice x.1.2.2 x.block)
        (columnsAt x.static x.block) x.state) = _
      rw [rateQ_eq]
      congr 1
      push_cast
      rw [pow_two]
    rw [hrate_eq] at hfits
    have h1 := fits_encode_nat_div (Nat.mul_pos hm_pos hm_pos) hfits
    calc Rn ≤ 2 ^ w * (x.m * x.m) := h1
      _ ≤ 2 ^ w * (2 ^ w * 2 ^ w) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hxm hxm)
      _ = 2 ^ (3 * w) := by rw [show 3 * w = w + (w + w) by omega, pow_add, pow_add]
  have hrateWork : reduceWork ((Rn, 0), x.m * x.m) ≤ 30 * w + 23 := by
    have h1 : Rn.log2 ≤ 3 * w := log2_le_of_le_pow hRn
    have h2 : (x.m * x.m).log2 ≤ 2 * w :=
      log2_le_of_le_pow ((Nat.mul_le_mul hxm hxm).trans (le_of_eq (by rw [two_mul, pow_add])))
    change 6 * ((Rn + 0).log2 + (x.m * x.m).log2) + 23 ≤ 30 * w + 23
    simp only [Nat.add_zero]
    omega
  -- Bound on `colsLoopRegion`
  have hcolsCost : colsLoopRegion.plan.cost (x.ncols, 0, (0, x.bank0), wk x) ≤
      x.ncols * (18 * w + 105) + 4 * ((List.range x.ncols).map x.colCount).sum + 1 := by
    rw [colsLoopRegion_cost]
    have hch := charge_le colsStepF colsStepRegion.plan.cost x.ncols
      (x.ncols, 0, (0, x.bank0), wk x)
      (fun c => 18 * w + 4 * x.colCount c + 103) (fun c hc => by
        rw [iterate_colsStep_part (wk x) x.ncols 0 c (0, x.bank0) hc.le, Nat.zero_add,
          colsStepRegion_cost, colRetRegion_cost]
        dsimp only
        have hq := qRegion_cost_le (q := qOf (wk x,
            (List.range c).foldl (fun s i => colBody (wk x, s, 0 + i)) (0, x.bank0), c))
          hm_pos (hcolV _)
        change qRegion.plan.cost _ + 4 * x.colCount c + 6 + 2 ≤ _
        omega)
    have hsum : ((List.range x.ncols).map fun c => 18 * w + 4 * x.colCount c + 103 + 2).sum =
        x.ncols * (18 * w + 105) + 4 * ((List.range x.ncols).map x.colCount).sum := by
      have : ∀ l : List ℕ, (l.map fun c => 18 * w + 4 * x.colCount c + 103 + 2).sum =
          l.length * (18 * w + 105) + 4 * (l.map x.colCount).sum := by
        intro l
        induction l with
        | nil => simp
        | cons a l ih =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.length_cons, ih]
          ring
      simpa only [List.length_range] using this (List.range x.ncols)
    rw [hsum] at hch
    exact hch
  -- Bound on `bank` entries after `cols`
  have hbankMag : ∀ j, magnitude (Storage.read x.cols.2 j) ≤
      blockSize y * 2 ^ (4 * w + 8) := by
    intro j
    have h1 := cols_bank_mag x (W := 2 ^ w) (D := 2 ^ (3 * w + 8))
      (fun c _ => magnitude_predP_le hm_pos hxn x.mu _ (hcolV _))
      hrowW j
    have h2 : ((List.range x.ncols).map x.colCount).sum ≤ blockSize y := by omega
    have h3 : 2 ^ w * 2 ^ (3 * w + 8) = 2 ^ (4 * w + 8) := by
      rw [← pow_add]; congr 1; omega
    rw [h3] at h1
    exact h1.trans (Nat.mul_le_mul_right _ h2)
  -- Bound on `membersLoopRegion`
  set e : Mid := (wk x, Rn, x.cols.2) with hedef
  have hmemCost : membersLoopRegion.plan.cost (x.len, 0, List.replicate x.len default, e) ≤
      (blockSize y + 1) * (82 * w + 180) + 1 := by
    rw [membersLoopRegion_cost]
    have hch := charge_le membersStepF membersStepRegion.plan.cost x.len
      (x.len, 0, List.replicate x.len default, e)
      (fun j => 6 * (blockSize y + 1).log2 + 76 * w + 170) (fun j hj => by
        rw [iterate_membersStep_part e x.len 0 j (List.replicate x.len default) hj.le, Nat.zero_add,
          membersStepRegion_cost, memberRetRegion_cost]
        set memY : MemIn :=
          (e, (List.range j).foldl (fun s i => memberBody (e, s, 0 + i))
            (List.replicate x.len default), j)
        have hh := hRegion_cost_le (f := x.fuel) hm_pos (hprimal (x.member j).1)
        have hv : magnitude (x.primal (x.member j).1) ≤ 2 ^ w := hprimal _
        -- Bound `ratioOf (hqFull (hOf memY), memY).1`
        set v := x.primal (x.member j).1
        set D := 2 ^ hE x.m v
        set H := (hq x.fuel x.m v).1
        set mD := (hq x.fuel x.m v).2
        have hD : D ≤ 4 * 2 ^ w := by
          have t1 := two_pow_hE x.m v
          have t2 := hK_le_pow hm_pos hv
          omega
        have hmD : mD ≤ 4 * 2 ^ (2 * w) := by
          change x.m * D ≤ 4 * 2 ^ (2 * w)
          calc x.m * D ≤ 2 ^ w * (4 * 2 ^ w) := Nat.mul_le_mul hxm hD
            _ = 4 * 2 ^ (2 * w) := by rw [two_mul, pow_add]; ring
        have hH : magnitude H ≤ 16 * 2 ^ (3 * w) := by
          have hmagH : magnitude H = hNum x.fuel x.m v (hE x.m v) D := by
            unfold H hq sgn magnitude
            by_cases hle : v.2 ≤ v.1 <;> simp [hle, D]
          have hN := hNum_le hm_pos x.fuel v
          have he1 : hE x.m v + 1 ≤ 4 * 2 ^ w := by
            have t1 := hE_le_w hm_pos hv
            have t2 := succ_le_two_pow w
            omega
          rw [hmagH]
          calc hNum x.fuel x.m v (hE x.m v) D
              ≤ (hE x.m v + 1) * mD := hN
            _ ≤ (4 * 2 ^ w) * (4 * 2 ^ (2 * w)) := Nat.mul_le_mul he1 hmD
            _ = 16 * 2 ^ (3 * w) := by rw [show 3 * w = w + 2 * w by omega, pow_add]; ring
        have hnum_mag : magnitude (ratioOf (hqFull (hOf memY), memY)).1.1 ≤
            (blockSize y + 1) * 2 ^ (6 * w + 12) := by
          change magnitude (FixedGrid.add (scale Rn H)
            (scale x.m (FixedGrid.sub (scale D (Storage.read x.cols.2 j))
              (rawMul x.mu H)))) ≤ _
          have a1 : magnitude (scale Rn H) ≤ 16 * 2 ^ (6 * w) := by
            rw [magnitude_scale]
            calc Rn * magnitude H ≤ 2 ^ (3 * w) * (16 * 2 ^ (3 * w)) := Nat.mul_le_mul hRn hH
              _ = 16 * 2 ^ (6 * w) := by rw [show 6 * w = 3 * w + 3 * w by omega, pow_add]; ring
          have a2 : magnitude (scale D (Storage.read x.cols.2 j)) ≤
              blockSize y * 2 ^ (5 * w + 10) := by
            rw [magnitude_scale]
            calc D * magnitude (Storage.read x.cols.2 j)
                ≤ (4 * 2 ^ w) * (blockSize y * 2 ^ (4 * w + 8)) :=
                  Nat.mul_le_mul hD (hbankMag j)
              _ = blockSize y * 2 ^ (5 * w + 10) := by
                  rw [show 5 * w + 10 = w + (4 * w + 8) + 2 by omega, pow_add, pow_add]; ring
          have a3 : magnitude (rawMul x.mu H) ≤ 16 * 2 ^ (4 * w) := by
            calc magnitude (rawMul x.mu H) ≤ magnitude x.mu * magnitude H := magnitude_rawMul_le _ _
              _ ≤ 2 ^ w * (16 * 2 ^ (3 * w)) := Nat.mul_le_mul hxmu hH
              _ = 16 * 2 ^ (4 * w) := by rw [show 4 * w = w + 3 * w by omega, pow_add]; ring
          have a4 : magnitude (scale x.m (FixedGrid.sub (scale D (Storage.read x.cols.2 j))
              (rawMul x.mu H))) ≤ (blockSize y + 1) * (2 ^ (6 * w + 10) + 16 * 2 ^ (5 * w)) := by
            rw [magnitude_scale]
            have hsub := (magnitude_sub_le _ _).trans (Nat.add_le_add a2 a3)
            calc x.m * magnitude (FixedGrid.sub (scale D (Storage.read x.cols.2 j)) (rawMul x.mu H))
                ≤ 2 ^ w * (blockSize y * 2 ^ (5 * w + 10) + 16 * 2 ^ (4 * w)) :=
                  Nat.mul_le_mul hxm hsub
              _ = blockSize y * 2 ^ (6 * w + 10) + 16 * 2 ^ (5 * w) := by
                  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2 ^ w) (blockSize y),
                    Nat.mul_assoc, ← pow_add, show w + (5 * w + 10) = 6 * w + 10 by omega,
                    ← Nat.mul_assoc, Nat.mul_comm (2 ^ w) 16, Nat.mul_assoc, ← pow_add,
                    show w + 4 * w = 5 * w by omega]
              _ ≤ (blockSize y + 1) * (2 ^ (6 * w + 10) + 16 * 2 ^ (5 * w)) := by
                  rw [Nat.mul_add]
                  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_succ _))
                    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
          have a5 : 16 * 2 ^ (6 * w) + (blockSize y + 1) * (2 ^ (6 * w + 10) + 16 * 2 ^ (5 * w)) ≤
              (blockSize y + 1) * 2 ^ (6 * w + 12) := by
            have h65 : 2 ^ (5 * w) ≤ 2 ^ (6 * w) := Nat.pow_le_pow_right (by decide) (by omega)
            have h612 : 2 ^ (6 * w + 12) = 4096 * 2 ^ (6 * w) := by rw [pow_add]; ring
            have h610 : 2 ^ (6 * w + 10) = 1024 * 2 ^ (6 * w) := by rw [pow_add]; ring
            have h16 : 16 * 2 ^ (6 * w) ≤ (blockSize y + 1) * (16 * 2 ^ (6 * w)) :=
              Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
            calc 16 * 2 ^ (6 * w) + (blockSize y + 1) * (2 ^ (6 * w + 10) + 16 * 2 ^ (5 * w))
                ≤ (blockSize y + 1) * (16 * 2 ^ (6 * w)) +
                  (blockSize y + 1) * (1024 * 2 ^ (6 * w) + 16 * 2 ^ (6 * w)) :=
                  Nat.add_le_add h16 (Nat.mul_le_mul_left _ (by omega))
              _ = (blockSize y + 1) * (1056 * 2 ^ (6 * w)) := by ring
              _ ≤ (blockSize y + 1) * (4096 * 2 ^ (6 * w)) :=
                  Nat.mul_le_mul_left _ (by omega)
              _ = (blockSize y + 1) * 2 ^ (6 * w + 12) := by rw [h612]
          exact (magnitude_add_le _ _).trans ((Nat.add_le_add a1 a4).trans a5)
        have hden : (ratioOf (hqFull (hOf memY), memY)).1.2 ≤ 2 ^ (5 * w + 2) := by
          change mD * Rn ≤ 2 ^ (5 * w + 2)
          calc mD * Rn ≤ (4 * 2 ^ (2 * w)) * 2 ^ (3 * w) := Nat.mul_le_mul hmD hRn
            _ = 2 ^ (5 * w + 2) := by
                rw [show 5 * w + 2 = 2 * w + 3 * w + 2 by omega, pow_add, pow_add]; ring
        have hred : reduceWork (ratioOf (hqFull (hOf memY), memY)).1 ≤
            6 * (blockSize y + 1).log2 + 66 * w + 113 := by
          unfold reduceWork
          have hl1 : ((ratioOf (hqFull (hOf memY), memY)).1.1.1 +
              (ratioOf (hqFull (hOf memY), memY)).1.1.2).log2 ≤
              (blockSize y + 1).log2 + (6 * w + 12) + 1 := by
            have := (log2_mono hnum_mag).trans (log2_mul_le (blockSize y + 1) (2 ^ (6 * w + 12)))
            rwa [Nat.log2_two_pow] at this
          have hl2 : (ratioOf (hqFull (hOf memY), memY)).1.2.log2 ≤ 5 * w + 2 :=
            log2_le_of_le_pow hden
          omega
        change hRegion.plan.cost (x.fuel, x.m, v) +
          reduceWork (ratioOf (hqFull (hOf memY), memY)).1 + 7 + 2 ≤ _
        omega)
    have hsum : ((List.range x.len).map fun _ =>
        6 * (blockSize y + 1).log2 + 76 * w + 170 + 2).sum =
        x.len * (6 * (blockSize y + 1).log2 + 76 * w + 172) := by
      simp [List.map_const', List.sum_replicate, smul_eq_mul]
    rw [hsum] at hch
    have hlog := mul_log2_le hxlen (show x.len ≤ blockSize y + 1 by omega)
    have hxB : x.len ≤ blockSize y + 1 := by omega
    calc membersLoopRegion.plan.cost (x.len, 0, List.replicate x.len default, e)
        ≤ x.len * (6 * (blockSize y + 1).log2 + 76 * w + 172) + 1 := hch
      _ = 6 * (x.len * (blockSize y + 1).log2) + x.len * (76 * w + 172) + 1 := by ring
      _ ≤ 6 * ((blockSize y + 1) * (w + 1)) + (blockSize y + 1) * (76 * w + 172) + 1 :=
          Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 6 hlog)
            (Nat.mul_le_mul_right _ hxB)) 1
      _ = (blockSize y + 1) * (82 * w + 178) + 1 := by ring
      _ ≤ (blockSize y + 1) * (82 * w + 180) + 1 := by
          exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1
  -- Combine all pieces via `gatherRegion_cost`
  rw [gatherRegion_cost]
  set B := blockSize y + 1 with hBdef
  have h1 : x.len ≤ B := by omega
  have h2 : x.ncols ≤ B := by omega
  have h3 : ((List.range x.ncols).map x.colCount).sum ≤ B := by omega
  have hcols' : colsLoopRegion.plan.cost (x.ncols, 0, (0, x.bank0), wk x) ≤
      B * (18 * w + 109) + 1 := by
    calc colsLoopRegion.plan.cost (x.ncols, 0, (0, x.bank0), wk x)
        ≤ x.ncols * (18 * w + 105) + 4 * ((List.range x.ncols).map x.colCount).sum + 1 := hcolsCost
      _ ≤ B * (18 * w + 105) + 4 * B + 1 :=
          Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ h2)
            (Nat.mul_le_mul_left 4 h3)) 1
      _ = B * (18 * w + 109) + 1 := by ring
  have hrate' : reduceWork ((Rn, 0), x.m * x.m) ≤ B * (30 * w + 23) :=
    hrateWork.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hhead : 6 * x.len + 14 + 2 ≤ B * 22 := by
    have : 1 ≤ B := Nat.succ_pos _
    omega
  calc 6 * x.len + 14 + colsLoopRegion.plan.cost (x.ncols, 0, (0, x.bank0), wk x) +
        reduceWork ((Rn, 0), x.m * x.m) +
        membersLoopRegion.plan.cost (x.len, 0, List.replicate x.len default, e)
      ≤ 6 * x.len + 14 + (B * (18 * w + 109) + 1) + B * (30 * w + 23) +
          (B * (82 * w + 180) + 1) :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl hcols') hrate') hmemCost
    _ = (6 * x.len + 14 + 2) + B * (130 * w + 312) := by ring
    _ ≤ B * 22 + B * (130 * w + 312) := Nat.add_le_add_right hhead _
    _ = B * (130 * w + 334) := by ring
    _ ≤ B * (350 * (w + 1)) := Nat.mul_le_mul_left B (by omega)
    _ = 350 * B * (w + 1) := by ring

/-- The gathered packet's encoded metric has polynomial growth in the gather input. -/
theorem packet_metric_growth :
    MachineKit.Control.Growth (fun x : In => Formalgo.Lib.IR.inputMetric x.packet) := by
  letI := gatherRegion.growth
  letI := gatherRegion.code.metricGrowth gatherRegion.plan.correct
  refine MachineKit.Control.Growth.of_le
    (g := fun x : In => Formalgo.Lib.IR.inputMetric (x, x.packet)) fun x => ?_
  apply Engine.WordMetric.metric_le
  · intro w hw
    exact Formalgo.Lib.IR.le_inputMetric (x, x.packet)
      ((List.sublist_append_right _ _).subset hw)
  · exact (List.sublist_append_right _ _).length_le.trans
      (Formalgo.Lib.IR.length_le_inputMetric (x, x.packet))

end BlockFlow.Word.BlockStep.Region.Gather
