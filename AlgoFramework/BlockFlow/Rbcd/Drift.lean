import BlockFlow.Rbcd.OneStep
import BlockFlow.Gen.Selection
import Engine.Chance

/-!
# The sampled block method contracts in expectation (paper Lemma 5.2 + §5.2 "Sampling"), task R5

One step of the randomized method draws `x` uniformly from `Fin D` (e.g. `D = 2^t` fair bits)
and, by thresholds on the current rates (G11), performs price step `j`, block step `i`, or
nothing (the idle option, weight `B' − W₀`). With exact block responses, expanding the
expectation and applying `one_step` (R2) gives
`E[E⁺] ≤ (1 − µ/B') E + (1/D) Σ_k (E_k + E)`,
where `E_k` is the Lyapunov value after option `k`. The second term is the selection error;
G10 then gives tail bounds over many steps (task R5b).

Frozen (manager-written, PLAN D10).
-/

namespace BlockFlow.Rbcd.SaddleSystem

open BlockFlow Finset Engine.Independent

variable (S : SaddleSystem)

/-- Option weights: price rates, then block rates. -/
def optWeight (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) : Fin (S.p + S.q) → ℝ :=
  Fin.addCases (S.priceRate r v) (S.blockRate r v)

/-- The state after option `k` (with block responses `resp`). -/
noncomputable def optStep (resp : Fin S.q → Fin S.N → ℝ) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) :
    Fin (S.p + S.q) → (Fin S.N → ℝ) × (Fin S.p → ℝ) :=
  Fin.addCases (S.priceStep r v) (fun i => S.blockStep r v i (resp i))

/-- One sampled step driven by a uniform draw `x : Fin D`. -/
noncomputable def sampledStep (resp : Fin S.q → Fin S.N → ℝ) (B' : ℝ) (D : ℕ)
    (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (x : Fin D) : (Fin S.N → ℝ) × (Fin S.p → ℝ) :=
  match Gen.Selection.select D B' (S.optWeight r v) x with
  | none => (r, v)
  | some k => S.optStep resp r v k

variable {S}

private lemma mBlock_nonneg_drift (i : Fin S.q) (j : Fin S.p) : 0 ≤ S.mBlock i j := by
  unfold mBlock
  exact Finset.sum_nonneg fun c _ => abs_nonneg (S.M c j)

private lemma bCoef_nonneg_drift (r : Fin S.N → ℝ) (i : Fin S.q) : 0 ≤ S.bCoef r i := by
  unfold bCoef
  have h1 : (0 : ℝ) ≤ ((univ.filter fun c => S.blk c = i).card : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ ∑ c with S.blk c = i, |r c| := Finset.sum_nonneg fun c _ => abs_nonneg _
  linarith

private lemma aCoef_nonneg_drift (v : Fin S.p → ℝ) (j : Fin S.p) : 0 ≤ S.aCoef v j := by
  unfold aCoef
  linarith [abs_nonneg (v j)]

private lemma priceRate_nonneg_drift (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (j : Fin S.p) :
    0 ≤ S.priceRate r v j := by
  unfold priceRate
  have ha := S.aCoef_nonneg_drift v j
  have hg : 0 ≤ |S.g j| := abs_nonneg _
  have hs : 0 ≤ ∑ i, S.mBlock i j * S.bCoef r i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (S.mBlock_nonneg_drift i j) (S.bCoef_nonneg_drift r i)
  positivity

private lemma blockRate_nonneg_drift (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (i : Fin S.q) :
    0 ≤ S.blockRate r v i := by
  unfold blockRate
  have hb := S.bCoef_nonneg_drift r i
  have hf : 0 ≤ ∑ c with S.blk c = i, |S.F 0 c| :=
    Finset.sum_nonneg fun c _ => abs_nonneg _
  have hs : 0 ≤ ∑ j, S.mBlock i j * S.aCoef v j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (S.mBlock_nonneg_drift i j) (S.aCoef_nonneg_drift v j)
  positivity

private lemma optWeight_nonneg_drift (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) :
    ∀ k, 0 ≤ S.optWeight r v k := by
  intro k
  refine Fin.addCases (motive := fun k => 0 ≤ S.optWeight r v k) ?_ ?_ k
  · intro j
    simp only [optWeight, Fin.addCases_left]
    exact S.priceRate_nonneg_drift r v j
  · intro i
    simp only [optWeight, Fin.addCases_right]
    exact S.blockRate_nonneg_drift r v i

private lemma sum_optWeight_drift (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) :
    ∑ k, S.optWeight r v k = S.totalRate r v := by
  unfold optWeight totalRate
  rw [Fin.sum_univ_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    simp only [Fin.addCases_left]
  · apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.addCases_right]

private lemma lyap_nonneg_drift (rs : Fin S.N → ℝ) (vs : Fin S.p → ℝ)
    (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) : 0 ≤ S.lyap rs vs r v := by
  unfold lyap
  exact add_nonneg (BlockFlow.D_nonneg vs v) (BlockFlow.D_nonneg rs r)

private lemma uniform_mass_drift (D : ℕ) [NeZero D] (x : Fin D) :
    ((Law.uniform (Fin D)).mass x : ℝ) = 1 / (D : ℝ) := by
  rw [Law.uniform_mass]
  simp [Fintype.card_fin]

private lemma sum_sampledStep_drift (rs : Fin S.N → ℝ) (vs : Fin S.p → ℝ)
    (resp : Fin S.q → Fin S.N → ℝ) (B' : ℝ) (D : ℕ) [NeZero D]
    (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) :
    (∑ x : Fin D, S.lyap rs vs (S.sampledStep resp B' D r v x).1
        (S.sampledStep resp B' D r v x).2) =
      (D : ℝ) * S.lyap rs vs r v +
        ∑ k : Fin (S.p + S.q),
          (((univ.filter fun x : Fin D =>
              Gen.Selection.select D B' (S.optWeight r v) x = some k).card : ℝ) *
            (S.lyap rs vs (S.optStep resp r v k).1 (S.optStep resp r v k).2 -
              S.lyap rs vs r v)) := by
  classical
  set E := S.lyap rs vs r v with hE
  set Ek : Fin (S.p + S.q) → ℝ := fun k =>
    S.lyap rs vs (S.optStep resp r v k).1 (S.optStep resp r v k).2 with hEk
  have hpoint : ∀ x : Fin D,
      S.lyap rs vs (S.sampledStep resp B' D r v x).1
          (S.sampledStep resp B' D r v x).2 =
        E + ∑ k : Fin (S.p + S.q),
          if Gen.Selection.select D B' (S.optWeight r v) x = some k then Ek k - E else 0 := by
    intro x
    cases hsel : Gen.Selection.select D B' (S.optWeight r v) x with
    | none =>
      simp only [sampledStep, hsel, E]
      rw [Finset.sum_eq_zero]
      · ring
      · intro k _
        simp
    | some k0 =>
      simp only [sampledStep, hsel]
      rw [Finset.sum_eq_single k0]
      · simp [Ek, hE]
      · intro k _ hk
        rw [if_neg]
        intro h
        exact hk (Option.some.inj h).symm
      · intro hk
        exact absurd (Finset.mem_univ k0) hk
  calc
    (∑ x : Fin D, S.lyap rs vs (S.sampledStep resp B' D r v x).1
        (S.sampledStep resp B' D r v x).2)
        = ∑ x : Fin D, (E + ∑ k : Fin (S.p + S.q),
            if Gen.Selection.select D B' (S.optWeight r v) x = some k then Ek k - E else 0) := by
          apply Finset.sum_congr rfl
          intro x _
          exact hpoint x
    _ = (∑ x : Fin D, E) + ∑ x : Fin D, ∑ k : Fin (S.p + S.q),
            if Gen.Selection.select D B' (S.optWeight r v) x = some k then Ek k - E else 0 := by
          rw [Finset.sum_add_distrib]
    _ = (D : ℝ) * E + ∑ k : Fin (S.p + S.q),
          (((univ.filter fun x : Fin D =>
              Gen.Selection.select D B' (S.optWeight r v) x = some k).card : ℝ) * (Ek k - E)) := by
          congr 1
          · simp
          · rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro k _
            rw [← Finset.sum_filter]
            simp only [Finset.sum_const, nsmul_eq_mul]
    _ = (D : ℝ) * S.lyap rs vs r v +
          ∑ k : Fin (S.p + S.q),
            (((univ.filter fun x : Fin D =>
                Gen.Selection.select D B' (S.optWeight r v) x = some k).card : ℝ) *
              (S.lyap rs vs (S.optStep resp r v k).1 (S.optStep resp r v k).2 -
                S.lyap rs vs r v)) := by
          rfl


private lemma floor_sub_floor_bound {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    |((⌊a⌋₊ : ℕ) : ℝ) - ((⌊b⌋₊ : ℕ) : ℝ) - (a - b)| ≤ 1 := by
  have hfa0 : 0 ≤ a - ((⌊a⌋₊ : ℕ) : ℝ) := by
    linarith [Nat.floor_le (le_trans hb hab)]
  have hfa1 : a - ((⌊a⌋₊ : ℕ) : ℝ) < 1 := by
    linarith [Nat.lt_floor_add_one a]
  have hfb0 : 0 ≤ b - ((⌊b⌋₊ : ℕ) : ℝ) := by
    linarith [Nat.floor_le hb]
  have hfb1 : b - ((⌊b⌋₊ : ℕ) : ℝ) < 1 := by
    linarith [Nat.lt_floor_add_one b]
  have heq : ((⌊a⌋₊ : ℕ) : ℝ) - ((⌊b⌋₊ : ℕ) : ℝ) - (a - b) =
      -((a - ((⌊a⌋₊ : ℕ) : ℝ)) - (b - ((⌊b⌋₊ : ℕ) : ℝ))) := by ring
  rw [heq, abs_neg, abs_le]
  constructor <;> linarith

private lemma card_fin_filter_interval {D a b : ℕ} (hab : a ≤ b) (hbD : b ≤ D) :
    (Finset.univ.filter fun x : Fin D => a ≤ x.val ∧ x.val < b).card = b - a := by
  let s := Finset.univ.filter fun x : Fin D => a ≤ x.val ∧ x.val < b
  have hcard : s.card = (Finset.univ : Finset (Fin (b - a))).card := by
    refine Finset.card_bij
      (fun (x : Fin D) (hx : x ∈ s) =>
        ⟨x.val - a, by
          have hx' : a ≤ x.val ∧ x.val < b := by simpa [s] using hx
          omega⟩)
      (fun x hx => by simp)
      ?_ ?_
    · intro x1 hx1 x2 hx2 heq
      have hx1' : a ≤ x1.val ∧ x1.val < b := by simpa [s] using hx1
      have hx2' : a ≤ x2.val ∧ x2.val < b := by simpa [s] using hx2
      have hv : x1.val - a = x2.val - a := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro y hy
      have hyval : y.val < b - a := y.isLt
      refine ⟨⟨a + y.val, by omega⟩, ?_, ?_⟩
      · simp [s]
        omega
      · exact Fin.ext (by simp)
  have huniv : (Finset.univ : Finset (Fin (b - a))).card = b - a := by simp
  simpa [s, huniv] using hcard

private lemma threshold_mono_local {K : ℕ} (D : ℕ) {B : ℝ} (hB : 0 < B)
    {w : Fin K → ℝ} (hw : ∀ k, 0 ≤ w k) {m n : ℕ} (hmn : m ≤ n) :
    Gen.Selection.threshold D B w m ≤ Gen.Selection.threshold D B w n := by
  unfold Gen.Selection.threshold
  apply Nat.floor_mono
  apply div_le_div_of_nonneg_right _ hB.le
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg D)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega
  · intro i _ _
    exact hw i

private lemma select_eq_some_iff_local {K : ℕ} (D : ℕ) {B : ℝ} (hB : 0 < B)
    {w : Fin K → ℝ} (hw : ∀ k, 0 ≤ w k) (x : Fin D) (k : Fin K) :
    Gen.Selection.select D B w x = some k ↔
      Gen.Selection.threshold D B w k.val ≤ x.val ∧
        x.val < Gen.Selection.threshold D B w (k.val + 1) := by
  set T : ℕ → ℕ := fun m => Gen.Selection.threshold D B w m with hT
  have hTmono : Monotone T := fun m n hmn => threshold_mono_local D hB hw hmn
  constructor
  · intro h
    have h' := h
    unfold Gen.Selection.select at h'
    have hmem : k ∈ univ.filter (fun l : Fin K =>
        T l.val ≤ x.val ∧ x.val < T (l.val + 1)) := by
      apply Finset.mem_of_min (s := univ.filter (fun l : Fin K =>
        T l.val ≤ x.val ∧ x.val < T (l.val + 1)))
      exact h'
    simpa [T] using hmem
  · intro hk
    let s := univ.filter (fun l : Fin K =>
      T l.val ≤ x.val ∧ x.val < T (l.val + 1))
    have hsing : s = {k} := by
      ext l
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hl
        have hl1 : T l.val ≤ x.val := hl.1
        have hl2 : x.val < T (l.val + 1) := hl.2
        have hk1 : T k.val ≤ x.val := hk.1
        have hk2 : x.val < T (k.val + 1) := hk.2
        have hval : l.val = k.val := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle : T (l.val + 1) ≤ T k.val := hTmono (by omega)
            omega
          · have hle : T (k.val + 1) ≤ T l.val := hTmono (by omega)
            omega
        exact Fin.ext hval
      · intro hlk
        rw [hlk]
        exact hk
    unfold Gen.Selection.select
    change s.min = some k
    rw [hsing, Finset.min_singleton]
    rfl

private lemma card_select_local {K : ℕ} (D : ℕ) {B : ℝ} (hB : 0 < B)
    {w : Fin K → ℝ} (hw : ∀ k, 0 ≤ w k)
    (htot : ∑ k, w k ≤ B) (k : Fin K) :
    |((univ.filter fun x : Fin D => Gen.Selection.select D B w x = some k).card : ℝ) -
        D * w k / B| ≤ 1 := by
  set T : ℕ → ℕ := fun m => Gen.Selection.threshold D B w m with hT
  set s : ℕ → ℝ := fun m => ∑ i : Fin K with i.val < m, w i with hs
  have hTmono : Monotone T := fun m n hmn => threshold_mono_local D hB hw hmn
  have hs_nonneg : ∀ m, 0 ≤ s m := fun m =>
    Finset.sum_nonneg fun i _ => hw i
  have hs_mono : Monotone s := by
    intro m n hmn
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      omega
    · intro i _ _
      exact hw i
  have hT_real : ∀ m, T m = ⌊(D : ℝ) * s m / B⌋₊ := fun m => rfl
  have hsK : s K = ∑ i : Fin K, w i := by
    dsimp [s]
    congr 1
    ext i
    simp
  have hKle : s K ≤ B := by rw [hsK]; exact htot
  have hTKle : T K ≤ D := by
    rw [hT_real K]
    apply Nat.floor_le_of_le
    rw [div_le_iff₀ hB]
    have h1 : (D : ℝ) * s K ≤ (D : ℝ) * B :=
      mul_le_mul_of_nonneg_left hKle (Nat.cast_nonneg D)
    nlinarith
  have hcard_eq : (univ.filter fun x : Fin D =>
      Gen.Selection.select D B w x = some k).card = T (k.val + 1) - T k.val := by
    have hfilter : (univ.filter fun x : Fin D =>
        Gen.Selection.select D B w x = some k) =
        univ.filter fun x : Fin D => T k.val ≤ x.val ∧ x.val < T (k.val + 1) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact select_eq_some_iff_local D hB hw x k
    rw [hfilter]
    apply card_fin_filter_interval
    · exact hTmono (Nat.le_succ _)
    · exact le_trans (hTmono (by omega)) hTKle
  have hs_step : s (k.val + 1) = s k.val + w k := by
    dsimp [s]
    have hset : (univ.filter fun i : Fin K => i.val < k.val + 1) =
        insert k (univ.filter fun i : Fin K => i.val < k.val) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hi
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h | h
        · exact Or.inr h
        · exact Or.inl (Fin.ext h)
      · intro hi
        rcases hi with h | h
        · rw [h]
          omega
        · omega
    rw [hset, Finset.sum_insert]
    · ring
    · simp
  have hreal_diff : (D : ℝ) * s (k.val + 1) / B - (D : ℝ) * s k.val / B =
      (D : ℝ) * w k / B := by
    rw [hs_step]
    field_simp [hB.ne']
    ring
  have hfloor := floor_sub_floor_bound
    (a := (D : ℝ) * s (k.val + 1) / B) (b := (D : ℝ) * s k.val / B)
    (by
      apply div_nonneg
      · exact mul_nonneg (Nat.cast_nonneg D) (hs_nonneg _)
      · exact hB.le) (by
      apply div_le_div_of_nonneg_right _ hB.le
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg D)
      exact hs_mono (Nat.le_succ _))
  have hcard_real : (((univ.filter fun x : Fin D =>
        Gen.Selection.select D B w x = some k).card : ℕ) : ℝ) =
      (T (k.val + 1) : ℝ) - (T k.val : ℝ) := by
    rw [hcard_eq, Nat.cast_sub (hTmono (Nat.le_succ _))]
  calc
    |((univ.filter fun x : Fin D =>
        Gen.Selection.select D B w x = some k).card : ℝ) - D * w k / B|
        = |(T (k.val + 1) : ℝ) - (T k.val : ℝ) -
            ((D : ℝ) * s (k.val + 1) / B - (D : ℝ) * s k.val / B)| := by
          rw [hreal_diff]
          have hsub : (T (k.val + 1) : ℝ) - (T k.val : ℝ) =
              (T (k.val + 1) : ℝ) - (T k.val : ℝ) := rfl
          rw [hcard_real]
    _ = |((⌊(D : ℝ) * s (k.val + 1) / B⌋₊ : ℕ) : ℝ) -
            ((⌊(D : ℝ) * s k.val / B⌋₊ : ℕ) : ℝ) -
            ((D : ℝ) * s (k.val + 1) / B - (D : ℝ) * s k.val / B)| := by
          rw [show T (k.val + 1) = ⌊(D : ℝ) * s (k.val + 1) / B⌋₊ from rfl,
            show T k.val = ⌊(D : ℝ) * s k.val / B⌋₊ from rfl]
    _ ≤ 1 := hfloor

-- **Drift of the sampled method.** -/
theorem drift {r : Fin S.N → ℝ} {v : Fin S.p → ℝ} (hr : S.Dom r)
    {rs : Fin S.N → ℝ} {vs : Fin S.p → ℝ} (hsol : S.IsSolution rs vs)
    (resp : Fin S.q → Fin S.N → ℝ) (hresp : ∀ i, S.IsBlockResponse r v i (resp i))
    {B' : ℝ} (hB'pos : 0 < B') (hB' : S.totalRate r v ≤ B') {D : ℕ} [NeZero D] :
    (∑ x : Fin D, ((Law.uniform (Fin D)).mass x : ℝ) *
        S.lyap rs vs (S.sampledStep resp B' D r v x).1 (S.sampledStep resp B' D r v x).2) ≤
      (1 - S.mu / B') * S.lyap rs vs r v +
        (1 / D) * ∑ k, (S.lyap rs vs (S.optStep resp r v k).1 (S.optStep resp r v k).2 +
          S.lyap rs vs r v) := by
  classical
  set E := S.lyap rs vs r v with hE
  set Ek : Fin (S.p + S.q) → ℝ := fun k =>
    S.lyap rs vs (S.optStep resp r v k).1 (S.optStep resp r v k).2 with hEk
  set w := S.optWeight r v with hwdef
  set c : Fin (S.p + S.q) → ℝ := fun k =>
    ((univ.filter fun x : Fin D => Gen.Selection.select D B' w x = some k).card : ℝ) with hc
  have hDpos : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hDne : (D : ℝ) ≠ 0 := hDpos.ne'
  have hBne : B' ≠ 0 := hB'pos.ne'
  have hsumw : ∑ k, w k = S.totalRate r v := by
    rw [hwdef]
    exact S.sum_optWeight_drift r v
  have hcard := fun k : Fin (S.p + S.q) =>
    card_select_local D hB'pos (w := S.optWeight r v) (S.optWeight_nonneg_drift r v)
      (by rw [← hwdef, hsumw]; exact hB') k
  have hEk_nonneg : ∀ k, 0 ≤ Ek k := by
    intro k
    rw [hEk]
    refine Fin.addCases (motive := fun k => 0 ≤ S.lyap rs vs (S.optStep resp r v k).1
        (S.optStep resp r v k).2) ?_ ?_ k
    · intro j
      simp only [optStep, Fin.addCases_left]
      exact S.lyap_nonneg_drift rs vs r (Function.update v j (S.predict r v j))
    · intro i
      simp only [optStep, Fin.addCases_right]
      exact S.lyap_nonneg_drift rs vs _ _
  have hE_nonneg : 0 ≤ E := by
    rw [hE]
    exact S.lyap_nonneg_drift rs vs r v
  have hstep_sum : ∑ k, w k * Ek k ≤ (S.totalRate r v - S.mu) * E := by
    have hone := S.one_step hr hsol resp hresp
    have hrewrite : ∑ k, w k * Ek k =
        (∑ j, S.priceRate r v j * S.lyap rs vs (S.priceStep r v j).1
            (S.priceStep r v j).2) +
          (∑ i, S.blockRate r v i * S.lyap rs vs (S.blockStep r v i (resp i)).1
            (S.blockStep r v i (resp i)).2) := by
      rw [hwdef, hEk]
      unfold optWeight optStep
      rw [Fin.sum_univ_add]
      congr 1
      · apply Finset.sum_congr rfl
        intro j _
        simp only [Fin.addCases_left]
      · apply Finset.sum_congr rfl
        intro i _
        simp only [Fin.addCases_right]
    rw [hrewrite]
    simpa [hE] using hone
  have hmain :
      (D : ℝ) * E + ((D : ℝ) / B') * (∑ k, w k * Ek k - (∑ k, w k) * E) ≤
        (D : ℝ) * ((1 - S.mu / B') * E) := by
    have hdiff : ∑ k, w k * Ek k - (∑ k, w k) * E ≤ -S.mu * E := by
      have h1 := hstep_sum
      have h2 : (∑ k, w k * Ek k - (∑ k, w k) * E) =
          (∑ k, w k * Ek k) - S.totalRate r v * E := by
        rw [hsumw]
      rw [h2]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ (D : ℝ) / B')
    have hcalc : (D : ℝ) * E + ((D : ℝ) / B') * (-S.mu * E) =
        (D : ℝ) * ((1 - S.mu / B') * E) := by
      field_simp [hBne]
      ring
    linarith
  have herror :
      ∑ k, (c k - (D : ℝ) * w k / B') * (Ek k - E) ≤
        ∑ k, (Ek k + E) := by
    apply Finset.sum_le_sum
    intro k _
    have hck := hcard k
    have hd : |c k - (D : ℝ) * w k / B'| ≤ 1 := by
      have : c k - (D : ℝ) * w k / B' =
          (c k - (D : ℝ) * w k / B') := rfl
      -- hcard has the same expression after unfolding c
      simpa [hc] using hck
    have hEkE : |Ek k - E| ≤ Ek k + E := by
      have h1 := abs_sub (Ek k) E
      have h2 : Ek k - E ≤ Ek k + E := by linarith [hEk_nonneg k, hE_nonneg]
      have h3 : -(Ek k - E) ≤ Ek k + E := by linarith [hEk_nonneg k, hE_nonneg]
      exact abs_le.mpr ⟨by linarith, h2⟩
    have habs := abs_sub (Ek k) E
    have hprod : (c k - (D : ℝ) * w k / B') * (Ek k - E) ≤
        |c k - (D : ℝ) * w k / B'| * |Ek k - E| := by
      have h := le_abs_self ((c k - (D : ℝ) * w k / B') * (Ek k - E))
      rw [abs_mul] at h
      exact h
    have hmul := mul_le_mul hd hEkE (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    linarith
  have hsum_id : (∑ x : Fin D, S.lyap rs vs (S.sampledStep resp B' D r v x).1
        (S.sampledStep resp B' D r v x).2) =
      (D : ℝ) * E + ∑ k, c k * (Ek k - E) := by
    have hs := S.sum_sampledStep_drift rs vs resp B' D r v
    simpa [hE, hEk, hc] using hs
  have hsplit :
      ∑ k, c k * (Ek k - E) =
        ∑ k, ((D : ℝ) * w k / B') * (Ek k - E) +
          ∑ k, (c k - (D : ℝ) * w k / B') * (Ek k - E) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hfirst_eq :
      ∑ k, ((D : ℝ) * w k / B') * (Ek k - E) =
        ((D : ℝ) / B') * (∑ k, w k * Ek k - (∑ k, w k) * E) := by
    rw [mul_sub, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    field_simp [hBne]
  have hSbound :
      (∑ x : Fin D, S.lyap rs vs (S.sampledStep resp B' D r v x).1
          (S.sampledStep resp B' D r v x).2) ≤
        (D : ℝ) * ((1 - S.mu / B') * E) + ∑ k, (Ek k + E) := by
    rw [hsum_id, hsplit, hfirst_eq]
    linarith [hmain, herror]
  have hlhs :
      (∑ x : Fin D, ((Law.uniform (Fin D)).mass x : ℝ) *
          S.lyap rs vs (S.sampledStep resp B' D r v x).1
          (S.sampledStep resp B' D r v x).2) =
        (1 / (D : ℝ)) * (∑ x : Fin D, S.lyap rs vs (S.sampledStep resp B' D r v x).1
          (S.sampledStep resp B' D r v x).2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [uniform_mass_drift D x]
  calc
    (∑ x : Fin D, ((Law.uniform (Fin D)).mass x : ℝ) *
        S.lyap rs vs (S.sampledStep resp B' D r v x).1
        (S.sampledStep resp B' D r v x).2)
        = (1 / (D : ℝ)) * (∑ x : Fin D, S.lyap rs vs (S.sampledStep resp B' D r v x).1
          (S.sampledStep resp B' D r v x).2) := hlhs
    _ ≤ (1 / (D : ℝ)) * ((D : ℝ) * ((1 - S.mu / B') * E) + ∑ k, (Ek k + E)) :=
          mul_le_mul_of_nonneg_left hSbound (by positivity)
    _ = (1 - S.mu / B') * S.lyap rs vs r v +
          (1 / D) * ∑ k, (S.lyap rs vs (S.optStep resp r v k).1
            (S.optStep resp r v k).2 + S.lyap rs vs r v) := by
          rw [hE, hEk]
          field_simp [hDne]


end BlockFlow.Rbcd.SaddleSystem
