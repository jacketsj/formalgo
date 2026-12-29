import BlockFlow.Word.Program.RefineRegion.ExtraCfg
import BlockFlow.Word.Program.Startup

/-!
# WP6 helper: `StageWordsBounded` preservation, `canonicalStage`, and `inputMetric` / `loopConcrete` bounds

1. `canonicalStage st0 ell p`: deterministic `BlockStage` at any valid `Phase`, matching
   `Controller.blockStep` starting from `c0.stage = st0`.
2. `canonicalStage_bounded`: if `StageWordsBounded st0 (2 ^ (20 * ell + 20))` and `Valid p`,
   then `StageWordsBounded (canonicalStage st0 ell p) (2 ^ (60 * ell + 60))`.
3. `canonicalStage_rep`: if `StageRep d τ st0 (.penalty 0)`, then `StageRep d τ (canonicalStage st0 ell p) p`.
4. `inputMetric` structural bounds for `BlockCursorWords`, `Exit.Reply`, and `LoopReply`.
5. `ClonePlan.work (loopConcrete r)` and `RawMetricPlan.work (loopConcrete r)` linear bounds.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Program.RefineRegion.StageBounds

open Engine Engine.Library Engine.FixedGrid Engine.FixedGrid.Storage
open MachineKit.Control Formalgo Formalgo.Lib.IR
open BlockFlow.BlockInstance BlockFlow.Gen BlockFlow.Ipm BlockFlow.Ipm.Driver
open BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.GridTrim
open BlockFlow.Impl BlockFlow.Impl.Finite BlockFlow.Impl.Finite.Outer
open BlockFlow.Impl.Settings
open BlockFlow.Word BlockFlow.Word.StageRegion BlockFlow.Word.Program

/-! ## 1. `canonicalStage` and `StageWordsBounded` -/

def iterHalve {m J : ℕ} (st : BlockStage m J) : ℕ → BlockStage m J
  | 0 => st
  | k + 1 => (iterHalve st k).halve.value

def iterDouble {m J : ℕ} (st : BlockStage m J) : ℕ → BlockStage m J
  | 0 => st
  | k + 1 => (iterDouble st k).double.value

def canonicalStage {m J : ℕ} (st0 : BlockStage m J) (ell : ℕ) : Phase → BlockStage m J
  | .penalty k => iterHalve st0 k
  | .objective k => iterDouble ((iterHalve st0 (8 * ell)).drop.value) k

theorem stageWordsBounded_mono {m J : ℕ} {st : BlockStage m J} {M₁ M₂ : ℕ}
    (h : M₁ ≤ M₂) (hb : StageWordsBounded st M₁) : StageWordsBounded st M₂ :=
  ⟨hb.1.trans h, hb.2.1.trans h,
   fun e => ⟨(hb.2.2.1 e).1.trans h, (hb.2.2.1 e).2.trans h⟩,
   fun e => ⟨(hb.2.2.2.1 e).1.trans h, (hb.2.2.2.1 e).2.trans h⟩,
   fun j => ⟨(hb.2.2.2.2 j).1.trans h, (hb.2.2.2.2 j).2.trans h⟩⟩

theorem stageWordsBounded_halve {m J : ℕ} {st : BlockStage m J} {M : ℕ}
    (hb : StageWordsBounded st M) : StageWordsBounded st.halve.value (2 * M) := by
  have hf_div : ∀ a : Fraction, a.num ≤ M → a.den ≤ M →
      (a / 2).num ≤ 2 * M ∧ (a / 2).den ≤ 2 * M := fun a hn hd => by
    change (Fraction.div a (Fraction.ofNat 2)).num ≤ _ ∧
      (Fraction.div a (Fraction.ofNat 2)).den ≤ _
    unfold Fraction.div Fraction.ofNat
    simp only [OfNat.ofNat_ne_zero, ↓reduceDIte]
    omega
  refine ⟨by have := hb.1; change st.tau.num ≤ 2 * M; omega,
          by have := hb.2.1; change st.tau.den ≤ 2 * M; omega, ?_, ?_, ?_⟩
  · intro e
    have hget : st.halve.value.flow[e.val] = st.flow[e.val] / 2 := by
      simp [BlockStage.halve, Engine.Library.tabulatePlan_value]
    rw [hget]
    exact hf_div _ (hb.2.2.1 e).1 (hb.2.2.1 e).2
  · intro e
    have hget : st.halve.value.slack[e.val] = st.slack[e.val] / 2 := by
      simp [BlockStage.halve, Engine.Library.tabulatePlan_value]
    rw [hget]
    exact hf_div _ (hb.2.2.2.1 e).1 (hb.2.2.2.1 e).2
  · intro j
    have hget : st.halve.value.load[j.val] = st.load[j.val] / 2 := by
      simp [BlockStage.halve, Engine.Library.tabulatePlan_value]
    rw [hget]
    exact hf_div _ (hb.2.2.2.2 j).1 (hb.2.2.2.2 j).2

theorem stageWordsBounded_drop {m J : ℕ} {st : BlockStage m J} {M : ℕ}
    (hM1 : 1 ≤ M) (hb : StageWordsBounded st M) : StageWordsBounded st.drop.value M := by
  refine ⟨hb.1, hb.2.1, ?_, ?_, ?_⟩
  · intro e
    have hget : st.drop.value.flow[e.val] = (0 : Fraction) := by
      simp [BlockStage.drop]
    rw [hget]; exact ⟨Nat.zero_le _, hM1⟩
  · intro e
    have hget : st.drop.value.slack[e.val] = (0 : Fraction) := by
      simp [BlockStage.drop]
    rw [hget]; exact ⟨Nat.zero_le _, hM1⟩
  · intro j
    have hget : st.drop.value.load[j.val] = (0 : Fraction) := by
      simp [BlockStage.drop]
    rw [hget]; exact ⟨Nat.zero_le _, hM1⟩

theorem stageWordsBounded_double {m J : ℕ} {st : BlockStage m J} {M : ℕ}
    (hb : StageWordsBounded st M) : StageWordsBounded st.double.value (2 * M) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := hb.1
    change (BlockFlow.Impl.Settings.Fraction.mul
      (BlockFlow.Impl.Settings.Fraction.ofNat 2) st.tau).num ≤ 2 * M
    unfold BlockFlow.Impl.Settings.Fraction.mul BlockFlow.Impl.Settings.Fraction.ofNat
    dsimp only; omega
  · have := hb.2.1
    change (BlockFlow.Impl.Settings.Fraction.mul
      (BlockFlow.Impl.Settings.Fraction.ofNat 2) st.tau).den ≤ 2 * M
    unfold BlockFlow.Impl.Settings.Fraction.mul BlockFlow.Impl.Settings.Fraction.ofNat
    dsimp only; omega
  · intro e
    have h1 := (hb.2.2.1 e).1; have h2 := (hb.2.2.1 e).2
    change st.flow[e.val].num ≤ 2 * M ∧ st.flow[e.val].den ≤ 2 * M
    omega
  · intro e
    have h1 := (hb.2.2.2.1 e).1; have h2 := (hb.2.2.2.1 e).2
    change st.slack[e.val].num ≤ 2 * M ∧ st.slack[e.val].den ≤ 2 * M
    omega
  · intro j
    have h1 := (hb.2.2.2.2 j).1; have h2 := (hb.2.2.2.2 j).2
    change st.load[j.val].num ≤ 2 * M ∧ st.load[j.val].den ≤ 2 * M
    omega

theorem iterHalve_bounded {m J : ℕ} (st : BlockStage m J) (M k : ℕ)
    (hb : StageWordsBounded st M) : StageWordsBounded (iterHalve st k) (2 ^ k * M) := by
  induction k with
  | zero => simpa [iterHalve] using hb
  | succ k ih =>
    have h := stageWordsBounded_halve ih
    simpa only [iterHalve, pow_succ', Nat.mul_assoc] using h

theorem iterDouble_bounded {m J : ℕ} (st : BlockStage m J) (M k : ℕ)
    (hb : StageWordsBounded st M) : StageWordsBounded (iterDouble st k) (2 ^ k * M) := by
  induction k with
  | zero => simpa [iterDouble] using hb
  | succ k ih =>
    have h := stageWordsBounded_double ih
    simpa only [iterDouble, pow_succ', Nat.mul_assoc] using h

theorem canonicalStage_bounded {m J : ℕ} {st0 : BlockStage m J} {ell : ℕ}
    (hb0 : StageWordsBounded st0 (2 ^ (20 * ell + 20)))
    (p : Phase) (hp : match p with | .penalty k => k ≤ 8 * ell | .objective k => k ≤ 12 * ell) :
    StageWordsBounded (canonicalStage st0 ell p) (2 ^ (60 * ell + 60)) := by
  cases p with
  | penalty k =>
    have h1 := iterHalve_bounded st0 (2 ^ (20 * ell + 20)) k hb0
    rw [← pow_add] at h1
    exact stageWordsBounded_mono (Nat.pow_le_pow_right two_pos (by omega)) h1
  | objective k =>
    have h1 := iterHalve_bounded st0 (2 ^ (20 * ell + 20)) (8 * ell) hb0
    rw [← pow_add] at h1
    have h2 := stageWordsBounded_drop (Nat.one_le_two_pow) h1
    have h3 := iterDouble_bounded _ _ k h2
    rw [← pow_add] at h3
    exact stageWordsBounded_mono (Nat.pow_le_pow_right two_pos (by omega)) h3

theorem canonicalStage_rep {I : BlockInstance} (d : Problem I) (τ : ℝ)
    {st0 : BlockStage I.m I.J} {ell : ℕ} (hell : ell = scaleBits d.R)
    (h0 : StageRep d τ st0 (.penalty 0)) (p : Phase) :
    StageRep d τ (canonicalStage st0 ell p) p := by
  have hhalve : ∀ k, StageRep d τ (iterHalve st0 k) (.penalty k) := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih => exact stageRep_halve d τ _ k ih
  cases p with
  | penalty k => exact hhalve k
  | objective k =>
    have hd0 : StageRep d τ (iterHalve st0 (8 * ell)).drop.value (.objective 0) :=
      stageRep_drop d τ _ (8 * ell) (hhalve (8 * ell))
    induction k with
    | zero => exact hd0
    | succ k ih => exact stageRep_double d τ _ k ih

theorem boundaryPlan_canonicalStage {I : BlockInstance} {A : Type}
    (st0 : BlockStage I.m I.J) (ell : ℕ) (exit : BlockExit I A)
    (c : BlockCursor I) (hvalid : match c.phase with
      | .penalty k => k ≤ 8 * ell | .objective k => k ≤ 12 * ell)
    (hst : c.stage = canonicalStage st0 ell c.phase) :
    match (boundaryPlan ell exit c).value with
    | .inl c' => c'.stage = canonicalStage st0 ell c'.phase
    | .inr _ => True := by
  unfold boundaryPlan
  cases hp : c.phase with
  | penalty k =>
    rw [hp] at hst hvalid
    by_cases hk : k < 8 * ell
    · simp only [if_pos hk, Charged.thenDo_value, Charged.pay_value, canonicalStage, iterHalve, hst]
    · have hkeq : k = 8 * ell := by omega
      subst hkeq
      simp only [if_neg hk, Charged.thenDo_value, Charged.pay_value, canonicalStage, iterDouble, hst]
  | objective k =>
    rw [hp] at hst hvalid
    simp only [Charged.thenDo_value]
    cases (exit c.point c.stage).value with
    | some _ => trivial
    | none =>
      dsimp only
      by_cases hk : k < 12 * ell
      · simp only [if_pos hk, Charged.thenDo_value, Charged.pay_value, canonicalStage, iterDouble, hst]
      · simp only [if_neg hk, Charged.pay_value]

/-! ## 2. Structural `inputMetric` bounds -/

theorem inputMetric_le_of_measure {A : Type} [Code A ℕ] [RawMetricPlan.Measure A] (x : A) :
    inputMetric x = max (RawMetricPlan.measure x).1 (RawMetricPlan.measure x).2 :=
  (RawMetricPlan.metric_eq x).symm

theorem inputMetric_prod_le {A B : Type} [Code A ℕ] [Code B ℕ]
    [RawMetricPlan.Measure A] [RawMetricPlan.Measure B] (x : A) (y : B) :
    inputMetric (x, y) ≤ inputMetric x + inputMetric y := by
  rw [inputMetric_le_of_measure, inputMetric_le_of_measure, inputMetric_le_of_measure]
  change max ((RawMetricPlan.measure x).1 + (RawMetricPlan.measure y).1)
    (max (RawMetricPlan.measure x).2 (RawMetricPlan.measure y).2) ≤ _
  omega

theorem inputMetric_fst_le {A B : Type} [Code A ℕ] [Code B ℕ]
    [RawMetricPlan.Measure A] [RawMetricPlan.Measure B] (x : A) (y : B) :
    inputMetric x ≤ inputMetric (x, y) := by
  rw [inputMetric_le_of_measure, inputMetric_le_of_measure]
  change max (RawMetricPlan.measure x).1 (RawMetricPlan.measure x).2 ≤
    max ((RawMetricPlan.measure x).1 + (RawMetricPlan.measure y).1)
      (max (RawMetricPlan.measure x).2 (RawMetricPlan.measure y).2)
  omega

theorem inputMetric_snd_le {A B : Type} [Code A ℕ] [Code B ℕ]
    [RawMetricPlan.Measure A] [RawMetricPlan.Measure B] (x : A) (y : B) :
    inputMetric y ≤ inputMetric (x, y) := by
  rw [inputMetric_le_of_measure, inputMetric_le_of_measure]
  change max (RawMetricPlan.measure y).1 (RawMetricPlan.measure y).2 ≤
    max ((RawMetricPlan.measure x).1 + (RawMetricPlan.measure y).1)
      (max (RawMetricPlan.measure x).2 (RawMetricPlan.measure y).2)
  omega

theorem inputMetric_nat (n : ℕ) : inputMetric n = max 1 n := by
  rw [inputMetric_le_of_measure]; rfl

theorem inputMetric_list_nat_le (xs : List ℕ) (M : ℕ) (hM : ∀ a ∈ xs, a ≤ M) :
    inputMetric xs ≤ xs.length + M + 1 := by
  rw [inputMetric_le_of_measure]
  change max (RawMetricPlan.listStats xs).1 (RawMetricPlan.listStats xs).2 ≤ _
  have aux : ∀ (ys : List ℕ) (z : ℕ × ℕ), (∀ a ∈ ys, a ≤ M) →
      (ys.foldl (fun z a => RawMetricPlan.merge z (1, a)) z).1 = z.1 + ys.length ∧
      (ys.foldl (fun z a => RawMetricPlan.merge z (1, a)) z).2 ≤ max z.2 M := by
    intro ys
    induction ys with
    | nil => intro z _; simp
    | cons y ys ih =>
      intro z hy
      simp only [List.foldl_cons]
      have h1 := ih (RawMetricPlan.merge z (1, y)) (fun a ha => hy a (List.mem_cons_of_mem y ha))
      have hyM : y ≤ M := hy y List.mem_cons_self
      refine ⟨?_, ?_⟩
      · rw [h1.1]; simp only [RawMetricPlan.merge, List.length_cons]; omega
      · exact h1.2.trans (by simp only [RawMetricPlan.merge]; omega)
  have h := aux xs (1, xs.length) hM
  unfold RawMetricPlan.listStats RawMetricPlan.rowStats
  change max (xs.foldl (fun z a => RawMetricPlan.merge z (1, a)) (1, xs.length)).1
    (xs.foldl (fun z a => RawMetricPlan.merge z (1, a)) (1, xs.length)).2 ≤ _
  omega

theorem inputMetric_list_pair_le (xs : List (ℕ × ℕ)) (M : ℕ)
    (hM : ∀ p ∈ xs, p.1 ≤ M ∧ p.2 ≤ M) :
    inputMetric xs ≤ 2 * xs.length + M + 1 := by
  rw [inputMetric_le_of_measure]
  change max (RawMetricPlan.listStats xs).1 (RawMetricPlan.listStats xs).2 ≤ _
  have aux : ∀ (ys : List (ℕ × ℕ)) (z : ℕ × ℕ), (∀ p ∈ ys, p.1 ≤ M ∧ p.2 ≤ M) →
      (ys.foldl (fun z (p : ℕ × ℕ) => RawMetricPlan.merge z (2, max p.1 p.2)) z).1 =
        z.1 + 2 * ys.length ∧
      (ys.foldl (fun z (p : ℕ × ℕ) => RawMetricPlan.merge z (2, max p.1 p.2)) z).2 ≤
        max z.2 M := by
    intro ys
    induction ys with
    | nil => intro z _; simp
    | cons p ps ih =>
      intro z hp
      simp only [List.foldl_cons]
      have h1 := ih (RawMetricPlan.merge z (2, max p.1 p.2))
        (fun q hq => hp q (List.mem_cons_of_mem p hq))
      have hpM := hp p List.mem_cons_self
      refine ⟨?_, ?_⟩
      · rw [h1.1]; simp only [RawMetricPlan.merge, List.length_cons]; omega
      · exact h1.2.trans (by simp only [RawMetricPlan.merge]; omega)
  have h := aux xs (1, xs.length) hM
  unfold RawMetricPlan.listStats RawMetricPlan.rowStats
  change max (xs.foldl (fun z (p : ℕ × ℕ) => RawMetricPlan.merge z (2, max p.1 p.2)) (1, xs.length)).1
    (xs.foldl (fun z (p : ℕ × ℕ) => RawMetricPlan.merge z (2, max p.1 p.2)) (1, xs.length)).2 ≤ _
  omega

theorem inputMetric_exitReply_le (y : Exit.Reply) (M : ℕ)
    (hf : ∀ p ∈ y.2.1, p.1 ≤ M ∧ p.2 ≤ M)
    (hp : ∀ p ∈ y.2.2.1, p.1 ≤ M ∧ p.2 ≤ M)
    (hflag : y.1 ≤ M) (hmu : y.2.2.2 ≤ M) :
    inputMetric y ≤ 2 * y.2.1.length + 2 * y.2.2.1.length + 4 * M + 10 := by
  rcases y with ⟨fl, f, p, mu⟩
  have h1 := inputMetric_prod_le fl (f, p, mu)
  have h2 := inputMetric_prod_le f (p, mu)
  have h3 := inputMetric_prod_le p mu
  have hn1 := inputMetric_nat fl
  have hn2 := inputMetric_nat mu
  have hl1 := inputMetric_list_pair_le f M hf
  have hl2 := inputMetric_list_pair_le p M hp
  dsimp only at hflag hmu ⊢
  omega

theorem inputMetric_blockCursor_le {I : BlockInstance} (c : BlockCursor I) (M : ℕ)
    (hph : match c.phase with | .penalty k => k ≤ M | .objective k => k ≤ M)
    (hleft : c.left ≤ M)
    (hpr : ∀ i : Fin (I.m + (I.m + I.J)), primalRead c.point i ≤ M)
    (hpi : ∀ i : Fin (I.n + (I.m + I.J)),
      (priceRead c.point i).1 ≤ M ∧ (priceRead c.point i).2 ≤ M)
    (hst : StageWordsBounded c.stage M) :
    inputMetric (encodeBlockCursor c) ≤
      2 * I.n + 10 * I.m + 6 * I.J + 10 * M + 40 := by
  set cw := encodeBlockCursor c
  rcases hcw : cw with ⟨⟨tag, idx, lft⟩, ⟨prL, piL⟩, ⟨t1, t2⟩, flL, slL, ldL⟩
  have h1 := inputMetric_prod_le (tag, idx, lft) ((prL, piL), (t1, t2), flL, slL, ldL)
  have h11 := inputMetric_prod_le tag (idx, lft)
  have h12 := inputMetric_prod_le idx lft
  have h2 := inputMetric_prod_le (prL, piL) ((t1, t2), flL, slL, ldL)
  have h21 := inputMetric_prod_le prL piL
  have h22 := inputMetric_prod_le (t1, t2) (flL, slL, ldL)
  have h221 := inputMetric_prod_le t1 t2
  have h222 := inputMetric_prod_le flL (slL, ldL)
  have h2222 := inputMetric_prod_le slL ldL
  have htag_eq : tag = cw.1.1 := by rw [hcw]
  have hidx_eq : idx = cw.1.2.1 := by rw [hcw]
  have hlft_eq : lft = cw.1.2.2 := by rw [hcw]
  have hpr_eq : prL = cw.2.1.1 := by rw [hcw]
  have hpi_eq : piL = cw.2.1.2 := by rw [hcw]
  have ht1_eq : t1 = cw.2.2.1.1 := by rw [hcw]
  have ht2_eq : t2 = cw.2.2.1.2 := by rw [hcw]
  have hfl_eq : flL = cw.2.2.2.1 := by rw [hcw]
  have hsl_eq : slL = cw.2.2.2.2.1 := by rw [hcw]
  have hld_eq : ldL = cw.2.2.2.2.2 := by rw [hcw]
  have htag : tag ≤ 1 := by
    rw [htag_eq]
    change StageWords.phaseTag c.phase ≤ 1
    cases c.phase <;> simp [StageWords.phaseTag]
  have hidx : idx ≤ M := by
    rw [hidx_eq]
    change StageWords.phaseIndex c.phase ≤ M
    cases hp : c.phase <;> rw [hp] at hph <;> simpa [StageWords.phaseIndex] using hph
  have hlt : lft ≤ M := by rw [hlft_eq]; exact hleft
  have hpr_list : inputMetric prL ≤ I.m + (I.m + I.J) + M + 1 := by
    rw [hpr_eq]
    have hlen : cw.2.1.1.length = I.m + (I.m + I.J) := by
      simp [cw, encodeBlockCursor, StageWords.encodePoint]
    have hmem : ∀ a ∈ cw.2.1.1, a ≤ M := by
      intro a ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      exact hpr i
    simpa [hlen] using inputMetric_list_nat_le cw.2.1.1 M hmem
  have hpi_list : inputMetric piL ≤ 2 * (I.n + (I.m + I.J)) + M + 1 := by
    rw [hpi_eq]
    have hlen : cw.2.1.2.length = I.n + (I.m + I.J) := by
      simp [cw, encodeBlockCursor, StageWords.encodePoint]
    have hmem : ∀ p ∈ cw.2.1.2, p.1 ≤ M ∧ p.2 ≤ M := by
      intro p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      exact hpi i
    simpa [hlen] using inputMetric_list_pair_le cw.2.1.2 M hmem
  have hfl_list : inputMetric flL ≤ 2 * I.m + M + 1 := by
    rw [hfl_eq]
    have hlen : cw.2.2.2.1.length = I.m := by
      simp [cw, encodeBlockCursor, encodeBlockStage]
    have hmem : ∀ p ∈ cw.2.2.2.1, p.1 ≤ M ∧ p.2 ≤ M := by
      intro p hp
      obtain ⟨e, rfl⟩ := List.mem_ofFn.mp hp
      exact hst.2.2.1 e
    simpa [hlen] using inputMetric_list_pair_le cw.2.2.2.1 M hmem
  have hsl_list : inputMetric slL ≤ 2 * I.m + M + 1 := by
    rw [hsl_eq]
    have hlen : cw.2.2.2.2.1.length = I.m := by
      simp [cw, encodeBlockCursor, encodeBlockStage]
    have hmem : ∀ p ∈ cw.2.2.2.2.1, p.1 ≤ M ∧ p.2 ≤ M := by
      intro p hp
      obtain ⟨e, rfl⟩ := List.mem_ofFn.mp hp
      exact hst.2.2.2.1 e
    simpa [hlen] using inputMetric_list_pair_le cw.2.2.2.2.1 M hmem
  have hld_list : inputMetric ldL ≤ 2 * I.J + M + 1 := by
    rw [hld_eq]
    have hlen : cw.2.2.2.2.2.length = I.J := by
      simp [cw, encodeBlockCursor, encodeBlockStage]
    have hmem : ∀ p ∈ cw.2.2.2.2.2, p.1 ≤ M ∧ p.2 ≤ M := by
      intro p hp
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
      exact hst.2.2.2.2 j
    simpa [hlen] using inputMetric_list_pair_le cw.2.2.2.2.2 M hmem
  have hn1 := inputMetric_nat tag
  have hn2 := inputMetric_nat idx
  have hn3 := inputMetric_nat lft
  have hn4 := inputMetric_nat t1
  have hn5 := inputMetric_nat t2
  have ht1 : t1 ≤ M := by rw [ht1_eq]; exact hst.1
  have ht2 : t2 ≤ M := by rw [ht2_eq]; exact hst.2.1
  omega

/-! ## 3. Linear bounds on `ClonePlan.work` and `RawMetricPlan.work` of `loopConcrete` -/

theorem cloneWork_exitStatic_params (static : Exit.Static) (params : Exit.Params) :
    ClonePlan.work (static, params) =
      7 * (static.1.2.2.length + static.2.1.length + static.2.2.1.length +
        static.2.2.2.1.length + static.2.2.2.2.1.length + static.2.2.2.2.2.1.length +
        static.2.2.2.2.2.2.1.length + static.2.2.2.2.2.2.2.1.length +
        static.2.2.2.2.2.2.2.2.1.length + static.2.2.2.2.2.2.2.2.2.length) + 79 := by
  simp only [ClonePlan.work_prod, ClonePlan.work_nat, ClonePlan.work_list]
  ring

theorem rawMetricWork_exitStatic_params (static : Exit.Static) (params : Exit.Params) :
    RawMetricPlan.work (static, params) =
      static.1.2.2.length + static.2.1.length + static.2.2.1.length +
        static.2.2.2.1.length + static.2.2.2.2.1.length + static.2.2.2.2.2.1.length +
        static.2.2.2.2.2.2.1.length + static.2.2.2.2.2.2.2.1.length +
        static.2.2.2.2.2.2.2.2.1.length + static.2.2.2.2.2.2.2.2.2.length + 59 := by
  simp only [RawMetricPlan.work_prod, RawMetricPlan.work_nat, RawMetricPlan.work_list]
  ring

theorem cloneWork_loopConcrete_le {I : BlockInstance} {L : ℕ} {Cfg Store : Type}
    (base : IpmIn ℕ I.n I.m I.J L I.K) (static : Exit.Static) (params : Exit.Params)
    (ell S : ℕ) (cfg : Cfg) (store : Store) (c : BlockCursor I) (xs : List ℕ) (i : ℕ)
    (flag : ℕ) (reply : Exit.Reply)
    (hm : Members I base.members) :
    let r : LoopReply Cfg Store :=
      (flag, reply, Loop.sourceState base static params ell S cfg store c xs i)
    ClonePlan.work (loopConcrete r) ≤
      7 * (reply.2.1.length + reply.2.2.1.length + xs.length) +
        70 * (I.n + I.m + I.J + 1) + ClonePlan.work (static, params) + 200 := by
  intro r
  have hmem_len : ((List.ofFn (fun j : Fin I.J => (base.members j).map Fin.val)).flatten).length =
      I.m := by
    classical
    rw [List.length_flatten, List.map_ofFn]
    simp only [Function.comp_def, List.length_map, List.sum_ofFn]
    have h (j : Fin I.J) : (base.members j).length =
        (Finset.univ.filter fun e => I.group e = j).card := by
      rw [← List.toFinset_card_of_nodup (hm j).1]
      congr 1; ext e; simp [(hm j).2 e]
    simp only [h]
    exact (Finset.card_eq_sum_card_fiberwise (f := I.group) (s := Finset.univ)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm.trans (by simp)
  dsimp only [r]
  unfold loopConcrete Loop.sourceState
  simp only [ClonePlan.work_prod, ClonePlan.work_nat, ClonePlan.work_list,
    encodeBlockCursor, StageWords.encodePoint, encodeBlockStage,
    Trim.sourceStatic, List.length_ofFn, hmem_len]
  omega

theorem rawMetricWork_loopConcrete_le {I : BlockInstance} {L : ℕ} {Cfg Store : Type}
    (base : IpmIn ℕ I.n I.m I.J L I.K) (static : Exit.Static) (params : Exit.Params)
    (ell S : ℕ) (cfg : Cfg) (store : Store) (c : BlockCursor I) (xs : List ℕ) (i : ℕ)
    (flag : ℕ) (reply : Exit.Reply)
    (hm : Members I base.members) :
    let r : LoopReply Cfg Store :=
      (flag, reply, Loop.sourceState base static params ell S cfg store c xs i)
    RawMetricPlan.work (loopConcrete r) ≤
      reply.2.1.length + reply.2.2.1.length + xs.length +
        20 * (I.n + I.m + I.J + 1) + RawMetricPlan.work (static, params) + 100 := by
  intro r
  have hmem_len : ((List.ofFn (fun j : Fin I.J => (base.members j).map Fin.val)).flatten).length =
      I.m := by
    classical
    rw [List.length_flatten, List.map_ofFn]
    simp only [Function.comp_def, List.length_map, List.sum_ofFn]
    have h (j : Fin I.J) : (base.members j).length =
        (Finset.univ.filter fun e => I.group e = j).card := by
      rw [← List.toFinset_card_of_nodup (hm j).1]
      congr 1; ext e; simp [(hm j).2 e]
    simp only [h]
    exact (Finset.card_eq_sum_card_fiberwise (f := I.group) (s := Finset.univ)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm.trans (by simp)
  dsimp only [r]
  unfold loopConcrete Loop.sourceState
  simp only [RawMetricPlan.work_prod, RawMetricPlan.work_nat, RawMetricPlan.work_list,
    encodeBlockCursor, StageWords.encodePoint, encodeBlockStage,
    Trim.sourceStatic, List.length_ofFn, hmem_len]
  omega

end BlockFlow.Word.Program.RefineRegion.StageBounds
