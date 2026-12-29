import BlockFlow.Word.BlockStep.Width.Trace
import BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.TightCut

/-! Operand widths of one dense cut: root bisection, normalization, the
central cut and the inflation. -/

namespace BlockFlow.Word.BlockStep.Width

open Engine BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Rbcd.Ellipsoid.Solver
open BlockFlow.Rbcd.Ellipsoid.Solver.Regrid

variable {W : ℕ}

/-! ## Root bisection -/

/-- A bisection endpoint after `k` halvings of `[0, 2^M]`. -/
def Dyad (M k : ℕ) (q : ℚ) : Prop := Denom (2 ^ k) q ∧ 0 ≤ q ∧ q ≤ (2 ^ M : ℕ)

theorem Dyad.width {M k K : ℕ} {q : ℚ} (h : Dyad M k q) (hk : k ≤ K) :
    RatWidth (M + K + 1) q := by
  have hm : |q| ≤ (2 ^ M : ℕ) := by rw [abs_of_nonneg h.2.1]; exact h.2.2
  exact (h.1.width (pow_pos two_pos _) hm
    (Nat.pow_le_pow_right two_pos hk) le_rfl).mono (by omega)

theorem Dyad.succ {M k : ℕ} {q : ℚ} (h : Dyad M k q) : Dyad M (k + 1) q :=
  ⟨h.1.mono (pow_dvd_pow 2 (Nat.le_succ k)), h.2⟩

theorem Dyad.mid {M k : ℕ} {a b : ℚ} (ha : Dyad M k a) (hb : Dyad M k b) :
    Dyad M (k + 1) ((a + b) / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · have h2 : ((2 : ℚ)⁻¹).den = 2 := by norm_num
    have h := Rat.mul_den_dvd (a + b) (2 : ℚ)⁻¹
    rw [h2] at h
    rw [Denom, div_eq_mul_inv, pow_succ]
    exact h.trans (Nat.mul_dvd_mul (ha.1.add hb.1) dvd_rfl)
  · have := ha.2.1
    have := hb.2.1
    positivity
  · have := ha.2.2
    have := hb.2.2
    linarith

theorem bisect_tr {M K t_w : ℕ} {t : ℚ} (ht : RatWidth t_w t) (htW : t_w ≤ W)
    (hW : 2 * (M + K + 1) + 2 ≤ W) (m k : ℕ) (hk : k + m ≤ K) (s : ℚ × ℚ)
    (h1 : Dyad M k s.1) (h2 : Dyad M k s.2) :
    Tr W (fun out => RatWidth (M + K + 1) out.2) (Root.bisectM t 2 m s) := by
  induction m generalizing k s with
  | zero => exact Tr.pure (h2.width (by omega))
  | succ m ih =>
    have w1 := h1.width (K := K) (by omega)
    have w2 := h2.width (K := K) (by omega)
    have hx : RatWidth (M + K + 2) (s.1 + s.2) := by
      have hd : Denom (2 ^ k) (s.1 + s.2) := h1.1.add h2.1
      have hm : |s.1 + s.2| ≤ (2 ^ (M + 1) : ℕ) := by
        rw [abs_of_nonneg (add_nonneg h1.2.1 h2.2.1), pow_succ]
        have a := h1.2.2
        have b := h2.2.2
        push_cast at a b ⊢
        linarith
      exact (hd.width (pow_pos two_pos _) hm
        (Nat.pow_le_pow_right two_pos (by omega : k ≤ K)) le_rfl).mono (by omega)
    have hmid : Dyad M (k + 1) ((s.1 + s.2) / 2) := h1.mid h2
    have wmid := hmid.width (K := K) (by omega)
    simp only [Root.bisectM, Root.stepM, bind_assoc, pure_bind]
    refine Tr.ask ⟨mw w1 (by omega), mw w2 (by omega)⟩ rfl ?_
    refine Tr.ask ⟨mw hx (by omega), mw w_two (by omega)⟩ rfl ?_
    refine Tr.ask ⟨mw wmid (by omega), mw wmid (by omega)⟩ rfl ?_
    refine Tr.ask ⟨mw (RatWidth.mul_tight wmid wmid) (by omega), mw ht htW⟩ rfl ?_
    refine ih (k + 1) (by omega) _ ?_ ?_
    · split
      · exact hmid
      · exact h1.succ
    · split
      · exact h2.succ
      · exact hmid

theorem root_tr {n M t_w : ℕ} {t : ℚ} (ht : RatWidth t_w t) (htW : t_w ≤ W)
    (hW : 2 * (M + Root.rounds n M + 1) + 2 ≤ W) :
    Tr W (RatWidth (M + Root.rounds n M + 1)) (Root.rootM n M t) := by
  unfold Root.rootM
  have hc : RatWidth (M + 1) ((2 : ℚ) ^ M) := by
    have := RatWidth.ofNat (n := 2 ^ M) (w := M) le_rfl
    simpa using this
  refine Tr.ask (mw w_zero (by omega)) rfl ?_
  refine Tr.ask (mw hc (by omega)) rfl ?_
  refine Tr.ask (mw w_two (by omega)) rfl ?_
  refine (bisect_tr ht htW hW _ 0 (by omega) _ ?_ ?_).bind fun out h => Tr.pure h
  · exact ⟨by simp [Denom], le_rfl, by positivity⟩
  · exact ⟨by simp [Denom], by positivity, by push_cast; exact le_rfl⟩

/-! ## Normalization -/

theorem max_tr {n e : ℕ} (a : Fin n → ℚ) (ha : ∀ i, RatWidth e (a i)) (heW : e ≤ W)
    (xs : List (Fin n)) (v : ℚ) (hv : RatWidth e v) (hv' : v = 0 ∨ ∃ k, v = |a k|) :
    Tr W (fun m => RatWidth e m ∧ (m = 0 ∨ ∃ k, m = |a k|))
      (xs.foldlM (Dense.maxStep a) v) := by
  induction xs generalizing v with
  | nil => exact Tr.pure ⟨hv, hv'⟩
  | cons i xs ih =>
    rw [List.foldlM_cons]
    unfold Dense.maxStep
    simp only [bind_assoc, pure_bind]
    refine Tr.ask (mw (ha i) heW) rfl ?_
    refine Tr.ask ⟨mw hv heW, mw (w_abs (ha i)) heW⟩ rfl ?_
    refine ih _ ?_ ?_
    · split
      · exact w_abs (ha i)
      · exact hv
    · split
      · exact Or.inr ⟨i, rfl⟩
      · exact hv'

/-- Max-normalization of a vector with one denominator has one denominator,
the largest scaled numerator. -/
theorem normalize_tr {n d e : ℕ} (a : Fin n → ℚ) (ha : ∀ i, RatWidth e (a i))
    (hd : Common d a) (he : 1 ≤ e) (heW : e ≤ W) :
    Tr W (fun out => Common (e + d) out ∧ ∀ i, RatWidth (e + e) (out i))
      (Dense.normalizeM a) := by
  obtain ⟨D, hD0, hDb, hD⟩ := hd
  unfold Dense.normalizeM Dense.maxAbsM
  refine Tr.ask (mw w_zero (by omega)) rfl ?_
  refine (max_tr a ha heW _ _ (mw w_zero he) (Or.inl rfl)).bind fun m hm => ?_
  refine (Tr.gather (Q := fun i r => r = a i / m) fun i =>
    Tr.last (q := OpQ.div (a i) m) (x := a i / m) ⟨mw (ha i) heW, mw hm.1 heW⟩ rfl rfl).mono
      fun out hout => ?_
  refine ⟨?_, fun i => hout i ▸ w_div (ha i) hm.1⟩
  rcases hm.2 with h0 | ⟨k, hk⟩
  · refine ⟨1, one_pos, Nat.one_le_two_pow, fun i => ?_⟩
    rw [hout i, h0, div_zero]
    simp [Denom]
  have hint : ∀ i, ∃ z : ℤ, a i * D = z := by
    intro i
    obtain ⟨c, hc⟩ := hD i
    refine ⟨(a i).num * c, ?_⟩
    have h : a i * ((a i).den : ℚ) = (a i).num := Rat.mul_den_eq_num _
    conv_lhs => rw [hc]
    push_cast
    rw [← mul_assoc, h]
  choose z hz using hint
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD0
  have hN : (((z k).natAbs : ℕ) : ℚ) = |a k| * D := by
    rw [Nat.cast_natAbs, Int.cast_abs, ← hz k, abs_mul, abs_of_pos hDq]
  refine ⟨max (z k).natAbs 1, by omega, max_le ?_ Nat.one_le_two_pow, fun i => ?_⟩
  · have h : (((z k).natAbs : ℕ) : ℚ) ≤ ((2 ^ (e + d) : ℕ) : ℚ) := by
      rw [hN, pow_add, Nat.cast_mul]
      exact mul_le_mul (ha k).abs_le (by exact_mod_cast hDb) hDq.le (Nat.cast_nonneg _)
    exact_mod_cast h
  · have h : out i = (z i : ℚ) / ((z k).natAbs : ℕ) := by
      rw [hout i, hk, hN, ← hz i, mul_div_mul_right _ _ hDq.ne']
    rw [h]
    exact denom_int_div _ _

/-! ## The full cut -/

/-- The operand width of one cut, for dimension `n ≤ 2 ^ ℓ`, frame width `F`,
normal width `E` and root cap `M`. -/
def cutW (n ℓ F E M : ℕ) : ℕ :=
  40 * F + 44 * E + 20 * ℓ + 4 * (M + Root.rounds (rootBits n) M) + 80

theorem cut_tr {n ℓ F E M : ℕ} (hn : 2 ≤ n) (hℓ : n ≤ 2 ^ ℓ)
    (s : Dense.Frame ℚ n) (a : Dense.Vec ℚ n)
    (h1 : ∀ i, RatWidth F (s.1 i)) (h2 : ∀ i j, RatWidth F (s.2 i j))
    (hs : ∃ D, 0 < D ∧ D ≤ 2 ^ F ∧ (∀ i, Denom D (s.1 i)) ∧ ∀ i j, Denom D (s.2 i j))
    (had : Common F a)
    (ha : ∀ i, RatWidth E (a i)) (hE : 1 ≤ E) (hW : cutW n ℓ F E M ≤ W) :
    Tr W (fun _ => True) (tightCutM M s a) := by
  unfold cutW at hW
  obtain ⟨DF, hDF0, hDFb, _, hDF⟩ := hs
  unfold tightCutM Dense.cutM Dense.coeffM shortRootM
  refine (normalize_tr a ha had hE (by omega)).bind fun a' ha' => ?_
  obtain ⟨⟨Da, hDa0, hDab, hDa⟩, ha'⟩ := ha'
  simp only [bind_assoc]
  refine Tr.ask (mw w_zero (by omega)) rfl ?_
  have hu : Tr W (fun u => ∀ i, RatWidth (F + (E + F) + (F + (E + E)) + ℓ + 1) (u i) ∧
        Denom (DF * Da) (u i))
      (Dense.matVecM 0 s.2 a') :=
    Tr.gather fun i => dot_tr (s.2 i) a' hℓ hDF0 hDFb hDa0 hDab (hDF i) hDa (h2 i) ha'
      (by omega)
  refine hu.bind fun u hu => ?_
  have hud : DF * Da ≤ 2 ^ (F + (E + F)) := by
    rw [pow_add]
    exact Nat.mul_le_mul hDFb hDab
  refine (dot_tr a' u (W := W) hℓ hDa0 hDab (Nat.mul_pos hDF0 hDa0) hud hDa
    (fun i => (hu i).2) ha' (fun i => (hu i).1) (by omega)).bind fun t ht => ?_
  replace ht := ht.1
  replace hu := fun i => (hu i).1
  have hd : RatWidth (ℓ + 2) ((n : ℚ) + 1) := by
    have h := RatWidth.ofNat (n := n + 1) (w := ℓ + 1) (by rw [pow_succ]; omega)
    push_cast at h
    exact h
  have hnn : n ^ 2 ≤ 2 ^ (2 * ℓ) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hℓ 2
  have hsq : RatWidth (2 * ℓ + 1) ((n : ℚ) ^ 2) := by
    have h := RatWidth.ofNat hnn
    push_cast at h
    exact h
  have hsq1 : RatWidth (2 * ℓ + 1) ((n : ℚ) ^ 2 - 1) := by
    have h := RatWidth.ofNat (n := n ^ 2 - 1) (w := 2 * ℓ) ((Nat.sub_le _ _).trans hnn)
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))] at h
    push_cast at h
    exact h
  have hσ := w_div hsq hsq1
  refine Tr.ask (mw hd (by omega)) rfl ?_
  refine Tr.ask (mw w_two (by omega)) rfl ?_
  refine Tr.ask (mw hσ (by omega)) rfl ?_
  refine (root_tr (n := rootBits n) (M := M) ht (by omega) (by omega)).bind fun rt hrt => ?_
  have hcden := RatWidth.mul_tight hd hrt
  have hpden := RatWidth.mul_tight hd ht
  have hrank := w_div w_two hpden
  refine Tr.ask ⟨mw hd (by omega), mw hrt (by omega)⟩ rfl ?_
  refine Tr.ask ⟨mw hd (by omega), mw ht (by omega)⟩ rfl ?_
  refine Tr.ask ⟨mw w_two (by omega), mw hpden (by omega)⟩ rfl ?_
  simp only [pure_bind]
  unfold Dense.centerM
  refine (Tr.gather (Q := fun _ _ => True) fun i => ?_).bind fun c _ => ?_
  · refine Tr.ask ⟨mw (hu i) (by omega), mw hcden (by omega)⟩ rfl ?_
    exact Tr.last ⟨mw (h1 i) (by omega), mw (w_div (hu i) hcden) (by omega)⟩ rfl trivial
  unfold Dense.shapeM
  generalize hS : 2 * ℓ + 1 + (2 * ℓ + 1) + (F + (2 + (ℓ + 2 + (F + E + (F + (E + F)) +
      (E + E + (F + (E + F) + (F + (E + E)) + ℓ + 1)) + ℓ + 1)) +
    (F + (E + F) + (F + (E + E)) + ℓ + 1 + (F + (E + F) + (F + (E + E)) + ℓ + 1))) + 1) = S
  have hSW : S + (4 * ℓ + 16) ≤ W := by omega
  have hP : Tr W (fun P => ∀ i j, RatWidth S (P i j))
      (Method.gather fun i : Fin n => Method.gather fun j : Fin n => do
        let w ← Method.ask (R := OpRet ℚ) (.mul (u i) (u j))
        let v ← Method.ask (R := OpRet ℚ) (.mul
          (2 / (((n : ℚ) + 1) * t)) w)
        let p ← Method.ask (R := OpRet ℚ) (.sub (s.2 i j) v)
        Method.ask (R := OpRet ℚ) (.mul ((n : ℚ) ^ 2 / ((n : ℚ) ^ 2 - 1)) p)) := by
    refine Tr.gather fun i => Tr.gather fun j => ?_
    have hw := RatWidth.mul_tight (hu i) (hu j)
    have hv := RatWidth.mul_tight hrank hw
    have hp := w_sub (h2 i j) hv
    refine Tr.ask ⟨mw (hu i) (by omega), mw (hu j) (by omega)⟩ rfl ?_
    refine Tr.ask ⟨mw hrank (by omega), mw hw (by omega)⟩ rfl ?_
    refine Tr.ask ⟨mw (h2 i j) (by omega), mw hv (by omega)⟩ rfl ?_
    exact Tr.last ⟨mw hσ (by omega), mw hp (by omega)⟩ rfl
      (mw (RatWidth.mul_tight hσ hp) (by omega))
  refine hP.bind fun P hP => ?_
  unfold Dense.inflateM
  have hinf : RatWidth (4 * ℓ + 16) ((Dense.inflationRat n) ^ 2) := by
    have h4 : RatWidth (ℓ + 4) (4 * ((n : ℚ) + 1)) := by
      have hle : 4 * (n + 1) ≤ 2 ^ (ℓ + 3) := by
        rw [pow_add]
        omega
      have h := RatWidth.ofNat hle
      push_cast at h
      exact h
    have hN : RatWidth (ℓ + 1) (n : ℚ) := RatWidth.ofNat hℓ
    have hi : RatWidth (2 * ℓ + 8) (Dense.inflationRat n) := by
      unfold Dense.inflationRat
      exact (RatWidth.add_tight RatWidth.one
        (w_div (w_div RatWidth.one h4) hN)).mono (by omega)
    rw [pow_two]
    exact (RatWidth.mul_tight hi hi).mono (by omega)
  refine Tr.ask (mw hinf (by omega)) rfl ?_
  refine (Tr.gather (Q := fun _ _ => True) fun i => ?_).bind fun _ _ => Tr.pure trivial
  refine (Tr.gather (Q := fun _ _ => True) fun j => ?_).mono fun _ _ => trivial
  exact Tr.last ⟨mw hinf (by omega), mw (hP i j) (by omega)⟩ rfl trivial

end BlockFlow.Word.BlockStep.Width
