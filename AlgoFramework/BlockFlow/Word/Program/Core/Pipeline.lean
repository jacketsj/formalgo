import BlockFlow.Word.Program.Core.PipelineRegions
import BlockFlow.Word.Program.Core.RawLoader
import MachineKit.Wide.Extraction
import Engine.WordMetric

/-!
# WP6 Core helper: two-stage wide-VM witness assembly (`coreWitnessPost_aux`)

Completes the proof of `coreWitnessPost` (D82) and `coreWitness` for any `CoreProvider α Store`
composed with any compiled small-word post-processor `postRegion`:

1. `td_haltsWithin_mono`, `implements_mono_W₀`, and `coreWithW₀`.
2. Metric & size envelopes (`core_size_bounds`, `scale_pow_bounds`, `parsed_store_bits_metric_le`,
   `raw_metric_le`, `bits_pow_le`).
3. Wide replay bridge (`replay_wide_exact`, `stage2_exact_replay`, `stage1_good_replay`,
   `inner_bounds_and_accepts`).
4. `coreWitnessPost_aux`: chooses fixed budgets (`bits`, `time`) and schedule (`StageCfg`),
   compiles `runRawPostRegion` via `CoreRawLoader.trial_tdWordRAM`, and constructs
   `Formalgo.Algorithms.BlockConvexFlow.Word.Witness α accepts a`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Program.CorePipeline

open Engine Engine.Wide Engine.FixedGrid Engine.Library
open MachineKit.Control MachineKit.Portable MachineKit.Wide
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.BlockInstance BlockFlow.Ipm BlockFlow.Ipm.Nonlinear
open BlockFlow.Ipm.Nonlinear.Native.Hierarchy
open BlockFlow.Word BlockFlow.Word.Eval BlockFlow.Word.StageRegion
open BlockFlow.Word.Program
open BlockFlow.Word.Program.CoreExitMag
open BlockFlow.Word.Program.CoreSeedPoly
open BlockFlow.Word.Program.CoreWideBank
open BlockFlow.Word.Program.CorePipelineRegions
open scoped ENNReal

/-! ## 1. `HaltsWithin` monotonicity & `Implements` width monotonicity -/

private theorem program_run_halted_mono {PC Instruction Outcome Value : Type*}
    [Fintype PC] [Fintype Outcome]
    (p : Program PC Instruction Outcome)
    (sem : Semantics Instruction Outcome Value)
    {k m : ℕ} {s f : Program.State PC Value}
    (hk : p.run sem k s = .halted f) (hle : k ≤ m) :
    p.run sem m s = .halted f := by
  induction k generalizing m s with
  | zero => simp [Program.run] at hk
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [Program.run] at hk ⊢
      cases hstep : p.step sem s with
      | halted final =>
        rw [hstep] at hk
        exact hk
      | running next =>
        rw [hstep] at hk
        exact ih hk (by omega)

theorem td_haltsWithin_mono {α : Type} [PublicInput α] {r : α → ℕ}
    {pc : Type} [Fintype pc]
    (m : TDAlgorithm Instruction pc (Trial α r) Output)
    (t : Trial α r) {k₁ k₂ : ℕ}
    (h : HaltsWithin m (tdWordRAM operations) t k₁) (hle : k₁ ≤ k₂) :
    HaltsWithin m (tdWordRAM operations) t k₂ := by
  obtain ⟨st, hst⟩ := h
  refine ⟨st, ?_⟩
  set rm := m.atWordSize (tdWordRAM operations) (m.wordSize t) le_sup_left
  set sem := (tdWordRAM operations).semantics (m.wordSize t)
  set s0 : Program.State pc (Tape (BitVec (m.wordSize t)) (BitVec (m.wordSize t))) :=
    ⟨rm.program.init, rm.tapeCoding.encode (m.wordSize t, t)⟩
  change (rm.program.run sem k₁ s0).map (⟨m.wordSize t, ·⟩) = .halted st at hst
  change (rm.program.run sem k₂ s0).map (⟨m.wordSize t, ·⟩) = .halted st
  cases hrun : rm.program.run sem k₁ s0 with
  | running s => rw [hrun] at hst; simp [Status.map] at hst
  | halted f =>
    rw [hrun] at hst
    rw [program_run_halted_mono rm.program sem hrun hle]
    exact hst

theorem implements_mono_W₀ {Store : Type} [Layout Store] [Code Store ℕ]
    {E : Evaluator Store} {F : Eval.Family} {s : Store} {κ : ℝ} {W₀ W₁ : ℕ}
    {T H : ℕ → ℕ → ℕ}
    (hE : Implements E F s κ W₀ T H) (hW : W₀ ≤ W₁) :
    Implements E F s κ W₁ T H :=
  ⟨hE.one_le, fun B b W z xs hb hW1 hz hrep =>
    hE.eval B b W z xs hb (hW.trans hW1) hz hrep⟩

/-- Widened `CoreInstance` with `W₀ := P.C_W₀ * logScale x`, leaving `inst`, `toParsed`,
`family`, `store`, `κ`, `queryWork`, and `queryExp` definitionally identical. -/
def coreWithW₀ {α : Type} [PublicInput α] {Store : Type}
    [Layout Store] [Code Store ℕ] [Loader Store] [Layout.MetricBound Store]
    [ClonePlan Store] [RawMetricPlan.Measure Store]
    (P : CoreProvider α Store) (x : α) : CoreInstance Store :=
  { P.core x with W₀ := P.C_W₀ * logScale x }

theorem coreWithW₀_implements {α : Type} [PublicInput α] {Store : Type}
    [Layout Store] [Code Store ℕ] [Loader Store] [Layout.MetricBound Store]
    [ClonePlan Store] [RawMetricPlan.Measure Store]
    (P : CoreProvider α Store) (x : α) :
    Implements P.evaluator (coreWithW₀ P x).family (coreWithW₀ P x).store
      (coreWithW₀ P x).κ (coreWithW₀ P x).W₀
      (coreWithW₀ P x).queryWork (coreWithW₀ P x).queryExp :=
  implements_mono_W₀ (P.implements x) (P.W₀_le x)

/-! ## 2. Basic size, scale, and `inputMetric` envelope lemmas -/

theorem core_size_bounds {α : Type} [PublicInput α] {Store : Type}
    [Layout Store] [Code Store ℕ] [Loader Store] [Layout.MetricBound Store]
    [ClonePlan Store] [RawMetricPlan.Measure Store]
    (P : CoreProvider α Store) (x : α) :
    let ci := P.core x
    1 ≤ P.C_size ∧
    1 ≤ PublicInput.size x ∧
    ci.net.n + ci.net.m + ci.K + 1 ≤ P.C_size * PublicInput.size x ∧
    (1 ≤ ci.net.m → ci.Tbase ≤ P.C_size * PublicInput.size x) ∧
    ci.J ≤ ci.net.m ∧
    ci.arity ≤ ci.net.m + 1 := by
  set ci := P.core x
  have hdom := P.size_dom x
  dsimp only at hdom
  unfold solverSize at hdom
  have hD : 1 ≤ (ci.Lnum + ci.Lden - 1) / ci.Lden :=
    (Nat.le_div_iff_mul_le ci.Lden_pos).mpr (by have := ci.L_one_le; omega)
  have hsq : 1 ≤ Nat.sqrt (ci.net.U / ci.net.eps) + 1 := Nat.succ_pos _
  have hDsq : 1 ≤ ((ci.Lnum + ci.Lden - 1) / ci.Lden) * (Nat.sqrt (ci.net.U / ci.net.eps) + 1) :=
    Nat.mul_pos hD hsq
  have ha1 : 1 ≤ ci.arity := le_max_left _ _
  have ha2 : 1 ≤ ci.arity ^ 2 := Nat.one_le_pow 2 _ ha1
  have hlin : ci.net.n + ci.net.m + ci.K + 1 ≤
      ci.net.n + ci.net.m * ci.arity ^ 2 * (ci.arity ^ 2 + ci.Tbase) +
        ci.K * (1 + ci.Tbase) + 1 := by
    have hm1 : ci.net.m ≤ ci.net.m * (ci.arity ^ 2 * (ci.arity ^ 2 + ci.Tbase)) :=
      Nat.le_mul_of_pos_right _ (Nat.mul_pos ha2 (by omega))
    have hK1 : ci.K ≤ ci.K * (1 + ci.Tbase) := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.mul_assoc ci.net.m]
    omega
  have hlin_le : ci.net.n + ci.net.m + ci.K + 1 ≤ P.C_size * PublicInput.size x := by
    have h1 := Nat.le_mul_of_pos_right (ci.net.n + ci.net.m * ci.arity ^ 2 * (ci.arity ^ 2 + ci.Tbase) +
      ci.K * (1 + ci.Tbase) + 1) hDsq
    rw [← Nat.mul_assoc] at h1
    exact (hlin.trans h1).trans hdom
  have hpos : 1 ≤ P.C_size * PublicInput.size x := by omega
  have hC1 : 1 ≤ P.C_size := by
    by_contra h; push Not at h; interval_cases P.C_size; simp at hpos
  have hS1 : 1 ≤ PublicInput.size x := by
    by_contra h; push Not at h; have : PublicInput.size x = 0 := by omega
    rw [this] at hpos; simp at hpos
  have hJ : ci.J ≤ ci.net.m := by
    simpa using Fintype.card_le_of_surjective ci.group ci.onto
  have har : ci.arity ≤ ci.net.m + 1 := by
    unfold CoreInstance.arity blockArity
    refine max_le (by omega) ?_
    refine Finset.sup_le fun B _ => ?_
    have h1 : (members ci.block B).card ≤ Fintype.card (Fin ci.J) := Finset.card_le_univ _
    simp only [Fintype.card_fin] at h1
    omega
  refine ⟨hC1, hS1, hlin_le, fun hm => ?_, hJ, har⟩
  have hT1 : ci.Tbase ≤ ci.net.m * ci.arity ^ 2 * (ci.arity ^ 2 + ci.Tbase) := by
    have h1 : 1 ≤ ci.net.m * ci.arity ^ 2 := Nat.mul_pos hm ha2
    have h2 : ci.arity ^ 2 + ci.Tbase ≤ (ci.net.m * ci.arity ^ 2) * (ci.arity ^ 2 + ci.Tbase) :=
      Nat.le_mul_of_pos_left _ h1
    omega
  have h1 := Nat.le_mul_of_pos_right (ci.net.n + ci.net.m * ci.arity ^ 2 * (ci.arity ^ 2 + ci.Tbase) +
    ci.K * (1 + ci.Tbase) + 1) hDsq
  rw [← Nat.mul_assoc] at h1
  exact ((show ci.Tbase ≤ _ by omega).trans h1).trans hdom

theorem scale_pow_bounds {α : Type} [PublicInput α] {Store : Type}
    [Layout Store] [Code Store ℕ] [Loader Store] [Layout.MetricBound Store]
    [ClonePlan Store] [RawMetricPlan.Measure Store]
    (P : CoreProvider α Store) (x : α) :
    let ell := Nat.clog 2 (PublicInput.R x)
    1 ≤ ell ∧
    PublicInput.R x ≤ 2 ^ ell ∧
    PublicInput.R x + 2 ≤ 2 ^ (ell + 1) ∧
    PublicInput.size x ≤ 2 ^ (2 * P.C_size * (ell + 1)) ∧
    (P.core x).κ ≤ (2 : ℝ) ^ (P.C_κ * (ell + 2)) := by
  set ell := Nat.clog 2 (PublicInput.R x)
  have hR2 := P.R_two x
  have hell : 1 ≤ ell := Nat.clog_pos (by decide) (by omega)
  have hRpow : PublicInput.R x ≤ 2 ^ ell := Nat.le_pow_clog (by decide) _
  have h2pow : 2 ≤ 2 ^ ell := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hell
  have hR2pow : PublicInput.R x + 2 ≤ 2 ^ (ell + 1) := by
    rw [pow_succ]; omega
  have hsize : PublicInput.size x ≤ 2 ^ (2 * P.C_size * (ell + 1)) := by
    refine (P.size_le_R x).trans ?_
    calc
      (PublicInput.R x + 2) ^ P.C_size ≤ (2 ^ (ell + 1)) ^ P.C_size :=
        Nat.pow_le_pow_left hR2pow _
      _ = 2 ^ (P.C_size * (ell + 1)) := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ 2 ^ (2 * P.C_size * (ell + 1)) :=
        Nat.pow_le_pow_right (by decide) (by nlinarith)
  have hκ : (P.core x).κ ≤ (2 : ℝ) ^ (P.C_κ * (ell + 2)) := by
    refine (P.kappa_le x).trans ?_
    have hR2r : (PublicInput.R x + 2 : ℝ) ≤ (2 : ℝ) ^ (ell + 2) := by
      have h1 : PublicInput.R x + 2 ≤ 2 ^ (ell + 2) :=
        hR2pow.trans (Nat.pow_le_pow_right (by decide) (by omega))
      exact_mod_cast h1
    calc
      (PublicInput.R x + 2 : ℝ) ^ P.C_κ ≤ ((2 : ℝ) ^ (ell + 2)) ^ P.C_κ :=
        pow_le_pow_left₀ (by positivity) hR2r _
      _ = (2 : ℝ) ^ (P.C_κ * (ell + 2)) := by rw [← pow_mul, mul_comm]
  exact ⟨hell, hRpow, hR2pow, hsize, hκ⟩

/-! ### Generic `inputMetric` composition lemmas -/

private theorem foldr_max_le (ws : List ℕ) (init cap : ℕ)
    (hi : init ≤ cap) (hw : ∀ w ∈ ws, w ≤ cap) :
    ws.foldr max init ≤ cap := by
  induction ws with
  | nil => exact hi
  | cons w ws ih =>
    simp only [List.foldr_cons]
    exact max_le (hw w List.mem_cons_self)
      (ih (fun u hu => hw u (List.mem_cons_of_mem _ hu)))

theorem inputMetric_nat_le (n : ℕ) : inputMetric n ≤ n + 1 := by
  change ([n]).foldr max ([n]).length ≤ n + 1
  simp

theorem inputMetric_prod_le {A B : Type} [Code A ℕ] [Code B ℕ] (a : A) (b : B) :
    inputMetric (a, b) ≤ inputMetric a + inputMetric b := by
  change (Code.encode (Value := ℕ) a ++ Code.encode (Value := ℕ) b).foldr max
    (Code.encode (Value := ℕ) a ++ Code.encode (Value := ℕ) b).length ≤ _
  apply foldr_max_le
  · rw [List.length_append]
    exact Nat.add_le_add (length_le_inputMetric a) (length_le_inputMetric b)
  · intro w hw
    rcases List.mem_append.mp hw with ha | hb
    · exact (le_inputMetric a ha).trans (Nat.le_add_right _ _)
    · exact (le_inputMetric b hb).trans (Nat.le_add_left _ _)

theorem inputMetric_list_le {A : Type} [Code A ℕ] (xs : List A) (M : ℕ)
    (hM : ∀ a ∈ xs, inputMetric a ≤ M) :
    inputMetric xs ≤ xs.length * M + xs.length + 1 := by
  have hflatLen : (xs.flatMap (fun a => Code.encode (Value := ℕ) a)).length ≤ xs.length * M := by
    rw [List.length_flatMap]
    calc
      (xs.map fun a => (Code.encode (Value := ℕ) a).length).sum
          ≤ (xs.map fun _ => M).sum := by
        induction xs with
        | nil => simp
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add
            ((length_le_inputMetric a).trans (hM a List.mem_cons_self))
            (ih fun b hb => hM b (List.mem_cons_of_mem _ hb))
      _ = xs.length * M := by simp [List.map_const']
  have hcode : Code.encode (Value := ℕ) xs =
      xs.length :: xs.flatMap (fun a => Code.encode (Value := ℕ) a) := rfl
  change (Code.encode (Value := ℕ) xs).foldr max (Code.encode (Value := ℕ) xs).length ≤ _
  rw [hcode]
  apply foldr_max_le
  · rw [List.length_cons]; omega
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hfm
    · omega
    · obtain ⟨a, ha, hwa⟩ := List.mem_flatMap.mp hfm
      have hlen1 : 1 ≤ xs.length := List.length_pos_of_mem ha
      have h1 : w ≤ M := (le_inputMetric a hwa).trans (hM a ha)
      have h2 : M ≤ xs.length * M := Nat.le_mul_of_pos_left M hlen1
      omega

theorem inputMetric_listNat_le (xs : List ℕ) (B : ℕ) (hB : ∀ v ∈ xs, v ≤ B) :
    inputMetric xs ≤ xs.length + B + 1 := by
  have hcode : Code.encode (Value := ℕ) xs = xs.length :: xs := by
    change [xs.length] ++ xs.flatMap (fun n => [n]) = _; simp
  change (Code.encode (Value := ℕ) xs).foldr max (Code.encode (Value := ℕ) xs).length ≤ _
  rw [hcode]
  apply foldr_max_le
  · rw [List.length_cons]; omega
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hmem
    · omega
    · exact (hB w hmem).trans (by omega)

theorem inputMetric_parts_le (p : Parts) (B : ℕ) (h1 : p.1 ≤ B) (h2 : p.2 ≤ B) :
    inputMetric p ≤ 2 * B + 2 := by
  refine (inputMetric_prod_le p.1 p.2).trans ?_
  have ha := inputMetric_nat_le p.1
  have hb := inputMetric_nat_le p.2
  omega

theorem inputMetric_wideSeeds_le (w : WideSeeds) :
    inputMetric w ≤ w.baseScale + w.metricCap + 20 := by
  change (Code.encode (Value := ℕ) w).foldr max (Code.encode (Value := ℕ) w).length ≤ _
  apply foldr_max_le
  · rw [code_wideSeeds_length]; omega
  · intro v hv
    obtain ⟨i, hi_len, rfl⟩ := List.mem_iff_getElem.mp hv
    have hi16 : i < 16 := by rwa [code_wideSeeds_length] at hi_len
    have hread : (Code.encode (Value := ℕ) w)[i]'hi_len = seedAt w i := by
      have h1 : Coordinates.read (Code.encode (Value := ℕ) w) i =
          (Code.encode (Value := ℕ) w)[i]'hi_len := by
        simp [Coordinates.read, List.getElem?_eq_getElem hi_len]
      rw [← h1]
      exact code_wideSeeds_read w i hi16
    rw [hread]
    interval_cases i <;>
      simp only [seedAt, WideSeeds.baseScale, WideSeeds.smallSum,
        WideSeeds.ell, WideSeeds.unit, WideSeeds.kappaBits, WideSeeds.widthBase,
        WideSeeds.B, WideSeeds.Z, WideSeeds.kappaPow,
        WideSeeds.reps, WideSeeds.fuel, WideSeeds.metricCap,
        WideSeeds.hierBudget, WideSeeds.hierWidthPow, WideSeeds.hierGameExp,
        WideSeeds.floorScale, WideSeeds.quality, WideSeeds.overlap,
        ↓reduceIte, Nat.reduceEqDiff] <;>
      omega

theorem pow_envelope (C d A : ℕ) :
    C * (2 ^ A + 2) ^ d ≤ 2 ^ ((C + 2 * d + 2) * (A + 1)) := by
  have h1 : 2 ^ A + 2 ≤ 2 ^ (A + 2) := by
    have : 1 ≤ 2 ^ A := Nat.one_le_two_pow
    rw [pow_succ, pow_succ]; omega
  have hC : C ≤ 2 ^ C := Nat.lt_two_pow_self.le
  calc
    C * (2 ^ A + 2) ^ d ≤ 2 ^ C * (2 ^ (A + 2)) ^ d :=
      Nat.mul_le_mul hC (Nat.pow_le_pow_left h1 d)
    _ = 2 ^ (C + (A + 2) * d) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ ((C + 2 * d + 2) * (A + 1)) := by
      apply Nat.pow_le_pow_right (by decide)
      have hdist : (C + 2 * d + 2) * (A + 1) = C * A + C + d * A + d * A + 2 * d + 2 * A + 2 := by
        ring
      have hmul : (A + 2) * d = d * A + 2 * d := by ring
      omega

/-! ### Factored `inputMetric` envelopes for `ParsedCore`, `store`, `raw`, and `bits` -/

private theorem rpub_cube_pow_le {Rpub ell : ℕ} (hRpow : Rpub ≤ 2 ^ ell) :
    Rpub ^ 3 + 1 ≤ 2 ^ (4 * (ell + 1)) := by
  have h1 : Rpub ^ 3 ≤ (2 ^ ell) ^ 3 := Nat.pow_le_pow_left hRpow 3
  have h2 : (2 ^ ell) ^ 3 = 2 ^ (3 * ell) := by rw [← pow_mul, Nat.mul_comm]
  have h3 : 2 ^ (3 * ell) + 1 ≤ 2 ^ (3 * ell + 1) := by
    have : 1 ≤ 2 ^ (3 * ell) := Nat.one_le_two_pow
    rw [pow_succ]; omega
  exact (by omega : Rpub ^ 3 + 1 ≤ 2 ^ (3 * ell) + 1).trans
    (h3.trans (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem parsed_lists_metric_le {Store : Type}
    [Layout Store] [Code Store ℕ]
    (ci : CoreInstance Store) (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
    (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
    (hJ : ci.J ≤ ci.net.m) :
    let ell := Nat.clog 2 Rpub
    inputMetric (ci.toParsed Rpub).edges ≤ 2 ^ (7 * (ell + 1)) ∧
    inputMetric (ci.toParsed Rpub).demands ≤ 2 ^ (7 * (ell + 1)) ∧
    inputMetric (ci.toParsed Rpub).blocks ≤ 2 ^ (7 * (ell + 1)) := by
  intro ell
  have hell : 1 ≤ ell := Nat.clog_pos (by decide) (by omega)
  have hRpow : Rpub ≤ 2 ^ ell := Nat.le_pow_clog (by decide) _
  have hR3_pow : Rpub ^ 3 + 1 ≤ 2 ^ (4 * (ell + 1)) := rpub_cube_pow_le hRpow
  have hR1 : 1 ≤ Rpub := by omega
  have hR1_le : Rpub ≤ Rpub ^ 2 := by
    calc Rpub = Rpub * 1 := (Nat.mul_one _).symm
      _ ≤ Rpub * Rpub := Nat.mul_le_mul_left _ hR1
      _ = Rpub ^ 2 := by ring
  have hR2_le : Rpub ^ 2 ≤ Rpub ^ 3 := by
    calc Rpub ^ 2 = Rpub ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ Rpub ^ 2 * Rpub := Nat.mul_le_mul_left _ hR1
      _ = Rpub ^ 3 := by ring
  have hR1_le3 : Rpub ≤ Rpub ^ 3 := hR1_le.trans hR2_le
  have hU_le : ci.net.U ≤ Rpub := by omega
  have hU2_le : ci.net.U ^ 2 ≤ Rpub ^ 2 := Nat.pow_le_pow_left hU_le 2
  have hIntNat : ∀ z : ℤ, z.natAbs ≤ ci.net.U ^ 2 →
      z.toNat ≤ Rpub ^ 2 ∧ (-z).toNat ≤ Rpub ^ 2 := fun z hz => by
    have h1 : z.toNat ≤ z.natAbs := by cases z <;> simp
    have h2 : (-z).toNat ≤ z.natAbs := by
      cases z with
      | ofNat n =>
        change (-(n : ℤ)).toNat ≤ n
        have : (-(n : ℤ)).toNat = 0 := Int.toNat_of_nonpos (by omega)
        omega
      | negSucc n => simp
    exact ⟨h1.trans (hz.trans hU2_le), h2.trans (hz.trans hU2_le)⟩
  have h5_le : 5 + 4 * (ell + 1) ≤ 7 * (ell + 1) := by dsimp only [ell]; omega
  refine ⟨?_, ?_, ?_⟩
  · have hrow : ∀ r ∈ (ci.toParsed Rpub).edges, inputMetric r ≤ 20 * (Rpub ^ 2 + 1) := by
      intro r hr
      change r ∈ List.ofFn _ at hr
      obtain ⟨e, rfl⟩ := List.mem_ofFn.mp hr
      have hl := hIntNat (ci.net.lower e) (ci.valid.lower_small e)
      have hu := hIntNat (ci.net.upper e) (ci.valid.upper_small e)
      have hs := hIntNat (ci.net.start e) (ci.valid.start_small e)
      have hc : ci.coeff e ≤ Rpub ^ 2 := (ci.coeff_le e).trans hU2_le
      have ht : (ci.net.tail e).val ≤ Rpub ^ 2 :=
        ((ci.net.tail e).isLt.le.trans (by omega)).trans hR1_le
      have hh : (ci.net.head e).val ≤ Rpub ^ 2 :=
        ((ci.net.head e).isLt.le.trans (by omega)).trans hR1_le
      have hg : (ci.group e).val ≤ Rpub ^ 2 :=
        ((ci.group e).isLt.le.trans (by omega)).trans hR1_le
      have h1 := inputMetric_prod_le ((ci.net.tail e).val, (ci.net.head e).val)
        ((((ci.net.lower e).toNat, (-ci.net.lower e).toNat),
          ((ci.net.upper e).toNat, (-ci.net.upper e).toNat),
          ((ci.net.start e).toNat, (-ci.net.start e).toNat)),
          ((ci.group e).val, ci.coeff e))
      have h2 := inputMetric_prod_le (ci.net.tail e).val (ci.net.head e).val
      have h3 := inputMetric_prod_le
        (((ci.net.lower e).toNat, (-ci.net.lower e).toNat),
         ((ci.net.upper e).toNat, (-ci.net.upper e).toNat),
         ((ci.net.start e).toNat, (-ci.net.start e).toNat))
        ((ci.group e).val, ci.coeff e)
      have h4 := inputMetric_prod_le ((ci.net.lower e).toNat, (-ci.net.lower e).toNat)
        (((ci.net.upper e).toNat, (-ci.net.upper e).toNat),
         ((ci.net.start e).toNat, (-ci.net.start e).toNat))
      have h5 := inputMetric_prod_le ((ci.net.upper e).toNat, (-ci.net.upper e).toNat)
        ((ci.net.start e).toNat, (-ci.net.start e).toNat)
      have h6 := inputMetric_prod_le (ci.group e).val (ci.coeff e)
      have hpl := inputMetric_parts_le ((ci.net.lower e).toNat, (-ci.net.lower e).toNat)
        (Rpub ^ 2) hl.1 hl.2
      have hpu := inputMetric_parts_le ((ci.net.upper e).toNat, (-ci.net.upper e).toNat)
        (Rpub ^ 2) hu.1 hu.2
      have hps := inputMetric_parts_le ((ci.net.start e).toNat, (-ci.net.start e).toNat)
        (Rpub ^ 2) hs.1 hs.2
      have hnt := inputMetric_nat_le (ci.net.tail e).val
      have hnh := inputMetric_nat_le (ci.net.head e).val
      have hng := inputMetric_nat_le (ci.group e).val
      have hnc := inputMetric_nat_le (ci.coeff e)
      omega
    refine (inputMetric_list_le _ _ hrow).trans ?_
    have hlen_e : (ci.toParsed Rpub).edges.length = ci.net.m := List.length_ofFn
    rw [hlen_e]
    have hm_le : ci.net.m ≤ Rpub := by omega
    calc
      ci.net.m * (20 * (Rpub ^ 2 + 1)) + ci.net.m + 1
          ≤ Rpub * (20 * (Rpub ^ 2 + 1)) + Rpub + 1 := by gcongr
      _ ≤ 32 * (Rpub ^ 3 + 1) := by nlinarith only [hR1_le, hR1_le3]
      _ ≤ 2 ^ 5 * 2 ^ (4 * (ell + 1)) := Nat.mul_le_mul (by decide) hR3_pow
      _ = 2 ^ (5 + 4 * (ell + 1)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (7 * (ell + 1)) := Nat.pow_le_pow_right (by decide) h5_le
  · have hrow : ∀ p ∈ (ci.toParsed Rpub).demands, inputMetric p ≤ 2 * Rpub ^ 2 + 2 := by
      intro p hp
      change p ∈ List.ofFn _ at hp
      obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hp
      have hd := hIntNat (ci.net.demand u) (ci.valid.demand_small u)
      exact inputMetric_parts_le ((ci.net.demand u).toNat, (-ci.net.demand u).toNat)
        (Rpub ^ 2) hd.1 hd.2
    refine (inputMetric_list_le _ _ hrow).trans ?_
    have hlen_d : (ci.toParsed Rpub).demands.length = ci.net.n := List.length_ofFn
    rw [hlen_d]
    have hn_le : ci.net.n ≤ Rpub := by omega
    calc
      ci.net.n * (2 * Rpub ^ 2 + 2) + ci.net.n + 1
          ≤ Rpub * (2 * Rpub ^ 2 + 2) + Rpub + 1 := by gcongr
      _ ≤ 32 * (Rpub ^ 3 + 1) := by nlinarith only [hR1_le, hR1_le3]
      _ ≤ 2 ^ 5 * 2 ^ (4 * (ell + 1)) := Nat.mul_le_mul (by decide) hR3_pow
      _ = 2 ^ (5 + 4 * (ell + 1)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (7 * (ell + 1)) := Nat.pow_le_pow_right (by decide) h5_le
  · refine (inputMetric_listNat_le _ Rpub fun b hb => ?_).trans ?_
    · change b ∈ List.ofFn _ at hb
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
      exact (ci.block j).isLt.le.trans (by omega)
    · have hlen_b : (ci.toParsed Rpub).blocks.length = ci.J := List.length_ofFn
      rw [hlen_b]
      calc
        ci.J + Rpub + 1 ≤ 2 * Rpub + 1 := by omega
        _ ≤ 32 * (Rpub ^ 3 + 1) := by nlinarith only [hR1_le3]
        _ ≤ 2 ^ 5 * 2 ^ (4 * (ell + 1)) := Nat.mul_le_mul (by decide) hR3_pow
        _ = 2 ^ (5 + 4 * (ell + 1)) := (pow_add _ _ _).symm
        _ ≤ 2 ^ (7 * (ell + 1)) := Nat.pow_le_pow_right (by decide) h5_le

private theorem parsed_metric_le {α : Type} [PublicInput α] {Store : Type}
    [Layout Store] [Code Store ℕ] [Loader Store] [Layout.MetricBound Store]
    [ClonePlan Store] [RawMetricPlan.Measure Store]
    (P : CoreProvider α Store) (x : α) (hm : 1 ≤ (P.core x).net.m)
    (C_base : ℕ) (hCb : 4 * P.C_size + 10 ≤ C_base) :
    inputMetric ((P.core x).toParsed (PublicInput.R x)) ≤
      2 ^ ((C_base + 2) * (Nat.clog 2 (PublicInput.R x) + 1)) := by
  let ci := P.core x
  let Rpub := PublicInput.R x
  let ell := Nat.clog 2 Rpub
  obtain ⟨hell, hRpow, _, hsize, _⟩ := scale_pow_bounds P x
  obtain ⟨_, _, _, hTbase, hJ, har⟩ := core_size_bounds P x
  have hJ' : ci.J ≤ ci.net.m := hJ
  have har' : ci.arity ≤ ci.net.m + 1 := har
  have hell' : 1 ≤ ell := hell
  have hRpow' : Rpub ≤ 2 ^ ell := hRpow
  have hR2 : 2 ≤ Rpub := P.R_two x
  have hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub := P.R_dims x
  have hR3_pow : Rpub ^ 3 + 1 ≤ 2 ^ (4 * (ell + 1)) := rpub_cube_pow_le hRpow'
  have hU_le : ci.net.U ≤ Rpub := by omega
  have hLden : ci.Lden ≤ Rpub ^ 2 := ci.Lden_le.trans (Nat.pow_le_pow_left hU_le 2)
  have hLnum : ci.Lnum ≤ Rpub ^ 3 := by
    have hcurv : ci.L ≤ Rpub := P.R_curv x
    have hden_pos : (0 : ℝ) < ci.Lden := by exact_mod_cast ci.Lden_pos
    have h1 : (ci.Lnum : ℝ) ≤ (Rpub : ℝ) * ci.Lden := (div_le_iff₀ hden_pos).mp hcurv
    have h2 : ci.Lnum ≤ Rpub * ci.Lden := by exact_mod_cast h1
    calc
      ci.Lnum ≤ Rpub * Rpub ^ 2 := h2.trans (Nat.mul_le_mul_left _ hLden)
      _ = Rpub ^ 3 := by ring
  have hR1 : 1 ≤ Rpub := by omega
  have hR1_le : Rpub ≤ Rpub ^ 2 := by
    calc Rpub = Rpub * 1 := (Nat.mul_one _).symm
      _ ≤ Rpub * Rpub := Nat.mul_le_mul_left _ hR1
      _ = Rpub ^ 2 := by ring
  have hR2_le : Rpub ^ 2 ≤ Rpub ^ 3 := by
    calc Rpub ^ 2 = Rpub ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ Rpub ^ 2 * Rpub := Nat.mul_le_mul_left _ hR1
      _ = Rpub ^ 3 := by ring
  have hR1_le3 : Rpub ≤ Rpub ^ 3 := hR1_le.trans hR2_le
  have hT_pow : ci.Tbase ≤ 2 ^ (3 * P.C_size * (ell + 1)) := by
    have hC : P.C_size ≤ 2 ^ (P.C_size * (ell + 1)) :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide)
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos ell)))
    have hTb : ci.Tbase ≤ P.C_size * PublicInput.size x := hTbase hm
    have hsz' : PublicInput.size x ≤ 2 ^ (2 * P.C_size * (ell + 1)) := hsize
    calc
      ci.Tbase ≤ P.C_size * PublicInput.size x := hTb
      _ ≤ 2 ^ (P.C_size * (ell + 1)) * 2 ^ (2 * P.C_size * (ell + 1)) := Nat.mul_le_mul hC hsz'
      _ = 2 ^ (3 * P.C_size * (ell + 1)) := by rw [← pow_add]; ring_nf
  obtain ⟨hedges_m, hdem_m, hblk_m⟩ := parsed_lists_metric_le ci Rpub hR2 hRdims hJ'
  have hp1 := inputMetric_prod_le
    (((ci.net.n, ci.net.m, ci.J, ci.K), (ci.net.U, ci.net.eps, ci.net.delta)))
    ((ci.Lnum, ci.Lden), (Rpub, ci.arity, ci.Tbase),
      (ci.toParsed Rpub).edges, (ci.toParsed Rpub).demands, (ci.toParsed Rpub).blocks)
  have hhdr : inputMetric ((ci.net.n, ci.net.m, ci.J, ci.K), (ci.net.U, ci.net.eps, ci.net.delta)) ≤
      8 * Rpub + 8 := by
    have a1 := inputMetric_prod_le (ci.net.n, ci.net.m, ci.J, ci.K) (ci.net.U, ci.net.eps, ci.net.delta)
    have a2 := inputMetric_prod_le ci.net.n (ci.net.m, ci.J, ci.K)
    have a3 := inputMetric_prod_le ci.net.m (ci.J, ci.K)
    have a4 := inputMetric_prod_le ci.J ci.K
    have a5 := inputMetric_prod_le ci.net.U (ci.net.eps, ci.net.delta)
    have a6 := inputMetric_prod_le ci.net.eps ci.net.delta
    have n1 := inputMetric_nat_le ci.net.n
    have n2 := inputMetric_nat_le ci.net.m
    have n3 := inputMetric_nat_le ci.J
    have n4 := inputMetric_nat_le ci.K
    have n5 := inputMetric_nat_le ci.net.U
    have n6 := inputMetric_nat_le ci.net.eps
    have n7 := inputMetric_nat_le ci.net.delta
    have heps : ci.net.eps ≤ ci.net.U := ci.valid.eps_le
    have hdel : ci.net.delta ≤ ci.net.U := ci.valid.delta_le
    omega
  have hcurv_m : inputMetric (ci.Lnum, ci.Lden) ≤ 2 * Rpub ^ 3 + 2 := by
    have a1 := inputMetric_prod_le ci.Lnum ci.Lden
    have n1 := inputMetric_nat_le ci.Lnum
    have n2 := inputMetric_nat_le ci.Lden
    omega
  have hpar_m : inputMetric (Rpub, ci.arity, ci.Tbase) ≤ 2 * Rpub + ci.Tbase + 4 := by
    have a1 := inputMetric_prod_le Rpub (ci.arity, ci.Tbase)
    have a2 := inputMetric_prod_le ci.arity ci.Tbase
    have n1 := inputMetric_nat_le Rpub
    have n2 := inputMetric_nat_le ci.arity
    have n3 := inputMetric_nat_le ci.Tbase
    omega
  have htail : inputMetric ((ci.Lnum, ci.Lden), (Rpub, ci.arity, ci.Tbase),
      (ci.toParsed Rpub).edges, (ci.toParsed Rpub).demands, (ci.toParsed Rpub).blocks) ≤
      inputMetric (ci.Lnum, ci.Lden) + inputMetric (Rpub, ci.arity, ci.Tbase) +
      inputMetric (ci.toParsed Rpub).edges + inputMetric (ci.toParsed Rpub).demands +
      inputMetric (ci.toParsed Rpub).blocks := by
    have a1 := inputMetric_prod_le (ci.Lnum, ci.Lden) ((Rpub, ci.arity, ci.Tbase),
      (ci.toParsed Rpub).edges, (ci.toParsed Rpub).demands, (ci.toParsed Rpub).blocks)
    have a2 := inputMetric_prod_le (Rpub, ci.arity, ci.Tbase)
      ((ci.toParsed Rpub).edges, (ci.toParsed Rpub).demands, (ci.toParsed Rpub).blocks)
    have a3 := inputMetric_prod_le (ci.toParsed Rpub).edges
      ((ci.toParsed Rpub).demands, (ci.toParsed Rpub).blocks)
    have a4 := inputMetric_prod_le (ci.toParsed Rpub).demands (ci.toParsed Rpub).blocks
    omega
  have hpart1 : (8 * Rpub + 8) + (2 * Rpub ^ 3 + 2) + (2 * Rpub + 4) ≤ 2 ^ (7 * (ell + 1)) := by
    have h1 : (8 * Rpub + 8) + (2 * Rpub ^ 3 + 2) + (2 * Rpub + 4) ≤ 32 * (Rpub ^ 3 + 1) := by
      nlinarith only [hR1_le3]
    exact h1.trans ((Nat.mul_le_mul (by decide : 32 ≤ 2 ^ 5) hR3_pow).trans
      ((pow_add 2 5 (4 * (ell + 1))).symm.le.trans
        (Nat.pow_le_pow_right (by decide) (by omega))))
  have h6_le : 2 ^ (7 * (ell + 1)) ≤ 2 ^ (C_base * (ell + 1)) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
  have hT_le : ci.Tbase ≤ 2 ^ (C_base * (ell + 1)) :=
    hT_pow.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))
  have hsum : 2 ^ (C_base * (ell + 1)) * 5 ≤ 2 ^ ((C_base + 2) * (ell + 1)) := by
    have : 5 ≤ 2 ^ (2 * (ell + 1)) := le_trans (by decide : 5 ≤ 2 ^ 4)
      (Nat.pow_le_pow_right (by decide) (by omega))
    calc
      2 ^ (C_base * (ell + 1)) * 5 ≤ 2 ^ (C_base * (ell + 1)) * 2 ^ (2 * (ell + 1)) :=
        Nat.mul_le_mul_left _ this
      _ = 2 ^ ((C_base + 2) * (ell + 1)) := by rw [← pow_add]; ring_nf
  have h1 : inputMetric ((ci.net.n, ci.net.m, ci.J, ci.K), (ci.net.U, ci.net.eps, ci.net.delta)) +
      inputMetric ((ci.Lnum, ci.Lden), (Rpub, ci.arity, ci.Tbase),
        (ci.toParsed Rpub).edges, (ci.toParsed Rpub).demands, (ci.toParsed Rpub).blocks) ≤
      2 ^ ((C_base + 2) * (ell + 1)) := by
    have he1 : inputMetric (ci.toParsed Rpub).edges ≤ 2 ^ (7 * (ell + 1)) := hedges_m
    have hd1 : inputMetric (ci.toParsed Rpub).demands ≤ 2 ^ (7 * (ell + 1)) := hdem_m
    have hb1 : inputMetric (ci.toParsed Rpub).blocks ≤ 2 ^ (7 * (ell + 1)) := hblk_m
    omega
  exact hp1.trans h1

theorem raw_metric_le {α : Type} [PublicInput α] {Store : Type}
    [Layout Store] [Code Store ℕ] [Loader Store] [Layout.MetricBound Store]
    [ClonePlan Store] [RawMetricPlan.Measure Store]
    (P : CoreProvider α Store) (x : α) :
    let C_raw := P.C_front + (2 * max P.C_size 1 + 2) * P.d_front + 2
    inputMetric (Code.encode (Value := ℕ) (PublicInput.encode x)) ≤
      2 ^ (C_raw * (Nat.clog 2 (PublicInput.R x) + 1)) := by
  intro C_raw
  let ell := Nat.clog 2 (PublicInput.R x)
  obtain ⟨hell, _, hR2pow, hsize, _⟩ := scale_pow_bounds P x
  have hmax1 : 1 ≤ max P.C_size 1 := le_max_right _ _
  have hbase : PublicInput.R x + PublicInput.size x + 2 ≤
      2 ^ ((2 * max P.C_size 1 + 2) * (ell + 1)) := by
    have h1 : PublicInput.R x + 2 ≤ 2 ^ (2 * max P.C_size 1 * (ell + 1)) :=
      hR2pow.trans (Nat.pow_le_pow_right (by decide)
        (Nat.le_mul_of_pos_left (ell + 1) (by omega)))
    have h2 : PublicInput.size x ≤ 2 ^ (2 * max P.C_size 1 * (ell + 1)) :=
      hsize.trans (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_right (ell + 1) (Nat.mul_le_mul_left 2 (le_max_left _ _))))
    have hpow_step : 2 * max P.C_size 1 * (ell + 1) + 1 ≤
        (2 * max P.C_size 1 + 2) * (ell + 1) := by
      have : (2 * max P.C_size 1 + 2) * (ell + 1) =
          2 * max P.C_size 1 * (ell + 1) + 2 * (ell + 1) := by ring
      omega
    calc
      PublicInput.R x + PublicInput.size x + 2
          ≤ 2 ^ (2 * max P.C_size 1 * (ell + 1)) + 2 ^ (2 * max P.C_size 1 * (ell + 1)) := by omega
      _ = 2 ^ (2 * max P.C_size 1 * (ell + 1) + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ ((2 * max P.C_size 1 + 2) * (ell + 1)) :=
        Nat.pow_le_pow_right (by decide) hpow_step
  have hCf : P.C_front ≤ 2 ^ (P.C_front * (ell + 1)) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos ell)))
  have henc : inputMetric (PublicInput.encode x) ≤ 2 ^ ((C_raw - 1) * (ell + 1)) := by
    refine (P.encode_metric x).trans ?_
    calc
      P.C_front * (PublicInput.R x + PublicInput.size x + 2) ^ P.d_front
          ≤ 2 ^ (P.C_front * (ell + 1)) *
            (2 ^ ((2 * max P.C_size 1 + 2) * (ell + 1))) ^ P.d_front :=
        Nat.mul_le_mul hCf (Nat.pow_le_pow_left hbase _)
      _ = 2 ^ ((P.C_front + (2 * max P.C_size 1 + 2) * P.d_front) * (ell + 1)) := by
        rw [← pow_mul, ← pow_add]; ring_nf
      _ ≤ 2 ^ ((C_raw - 1) * (ell + 1)) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by dsimp only [C_raw]; omega))
  refine (inputMetric_listNat_le _ (inputMetric (PublicInput.encode x))
    fun w hw => le_inputMetric _ hw).trans ?_
  have hlen := length_le_inputMetric (PublicInput.encode x)
  have h1 : 1 ≤ 2 ^ ((C_raw - 1) * (ell + 1)) := Nat.one_le_two_pow
  calc
    (Code.encode (Value := ℕ) (PublicInput.encode x)).length +
        inputMetric (PublicInput.encode x) + 1
        ≤ 3 * 2 ^ ((C_raw - 1) * (ell + 1)) := by omega
    _ ≤ 2 ^ (ell + 1) * 2 ^ ((C_raw - 1) * (ell + 1)) :=
      Nat.mul_le_mul_right _ (le_trans (by decide : 3 ≤ 2 ^ 2)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    _ = 2 ^ (C_raw * (ell + 1)) := by
      rw [← pow_add]
      have hC1 : 1 ≤ C_raw := by dsimp only [C_raw]; omega
      have : (ell + 1) + (C_raw - 1) * (ell + 1) = C_raw * (ell + 1) := by
        calc (ell + 1) + (C_raw - 1) * (ell + 1) = (1 + (C_raw - 1)) * (ell + 1) := by ring
          _ = C_raw * (ell + 1) := by rw [Nat.add_sub_cancel' hC1]
      rw [this]

theorem bits_pow_le {α : Type} [PublicInput α] {Store : Type}
    [Layout Store] [Code Store ℕ] [Loader Store] [Layout.MetricBound Store]
    [ClonePlan Store] [RawMetricPlan.Measure Store]
    (P : CoreProvider α Store) (bits : Budget) (x : α) :
    let C_bitsM := bits.factor + 2 * P.C_size + bits.degree + 2
    bits.eval x ≤ 2 ^ (C_bitsM * (Nat.clog 2 (PublicInput.R x) + 1)) := by
  intro C_bitsM
  let ell := Nat.clog 2 (PublicInput.R x)
  obtain ⟨_, _, _, hsize, _⟩ := scale_pow_bounds P x
  unfold Budget.eval logScale
  have hf : bits.factor ≤ 2 ^ (bits.factor * (ell + 1)) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos ell)))
  have hv_pow : (ell + 1) ^ bits.degree ≤ 2 ^ (bits.degree * (ell + 1)) := by
    calc (ell + 1) ^ bits.degree ≤ (2 ^ (ell + 1)) ^ bits.degree :=
          Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (bits.degree * (ell + 1)) := by rw [← pow_mul, Nat.mul_comm]
  calc
    bits.factor * PublicInput.size x * (ell + 1) ^ bits.degree
        ≤ 2 ^ (bits.factor * (ell + 1)) * 2 ^ (2 * P.C_size * (ell + 1)) *
          2 ^ (bits.degree * (ell + 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul hf hsize) hv_pow
    _ = 2 ^ ((bits.factor + 2 * P.C_size + bits.degree) * (ell + 1)) := by
      rw [← pow_add, ← pow_add]; ring_nf
    _ ≤ 2 ^ (C_bitsM * (ell + 1)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by dsimp only [C_bitsM]; omega))

theorem parsed_store_bits_metric_le {α : Type} [PublicInput α] {Store : Type}
    [Layout Store] [Code Store ℕ] [Loader Store] [Layout.MetricBound Store]
    [ClonePlan Store] [RawMetricPlan.Measure Store]
    (P : CoreProvider α Store) (bits : Budget) :
    ∃ C_in1 : ℕ, ∀ (x : α) (_ : 1 ≤ (P.core x).net.m) (xs : List ℕ),
      xs.length = bits.eval x → (∀ b ∈ xs, b < 2) →
      inputMetric ((P.core x).toParsed (PublicInput.R x), (P.core x).store, xs) ≤
        2 ^ (C_in1 * (Nat.clog 2 (PublicInput.R x) + 1)) := by
  let C_base := 4 * P.C_size + 2 * P.C_front + bits.factor + bits.degree + 20
  refine ⟨C_base + 10, fun x hm xs hlen hbits => ?_⟩
  let ell := Nat.clog 2 (PublicInput.R x)
  obtain ⟨_, _, hR2pow, hsize, _⟩ := scale_pow_bounds P x
  have hR2pow' : PublicInput.R x + 2 ≤ 2 ^ (ell + 1) := hR2pow
  have hsize' : PublicInput.size x ≤ 2 ^ (2 * P.C_size * (ell + 1)) := hsize
  have hparsed_m : inputMetric ((P.core x).toParsed (PublicInput.R x)) ≤
      2 ^ ((C_base + 2) * (ell + 1)) :=
    parsed_metric_le P x hm C_base (by dsimp only [C_base]; omega)
  have hstore_m : inputMetric (P.core x).store ≤ 2 ^ ((C_base + 2) * (ell + 1)) := by
    refine (P.store_metric x).trans ?_
    have h1 : (PublicInput.R x + 2) ^ P.C_front ≤ 2 ^ (P.C_front * (ell + 1)) := by
      calc (PublicInput.R x + 2) ^ P.C_front ≤ (2 ^ (ell + 1)) ^ P.C_front :=
            Nat.pow_le_pow_left hR2pow' _
        _ = 2 ^ (P.C_front * (ell + 1)) := by rw [← pow_mul, Nat.mul_comm]
    have h2 : PublicInput.size x + 1 ≤ 2 ^ ((2 * P.C_size + 1) * (ell + 1)) := by
      have hpos : 1 ≤ 2 ^ (2 * P.C_size * (ell + 1)) := Nat.one_le_two_pow
      have hexp : 2 * P.C_size * (ell + 1) + 1 ≤ (2 * P.C_size + 1) * (ell + 1) := by
        have : (2 * P.C_size + 1) * (ell + 1) = 2 * P.C_size * (ell + 1) + (ell + 1) := by ring
        omega
      calc
        PublicInput.size x + 1
            ≤ 2 ^ (2 * P.C_size * (ell + 1)) + 2 ^ (2 * P.C_size * (ell + 1)) := by omega
        _ = 2 ^ (2 * P.C_size * (ell + 1) + 1) := by rw [pow_succ]; ring
        _ ≤ 2 ^ ((2 * P.C_size + 1) * (ell + 1)) := Nat.pow_le_pow_right (by decide) hexp
    calc
      (PublicInput.R x + 2) ^ P.C_front * (PublicInput.size x + 1)
          ≤ 2 ^ (P.C_front * (ell + 1)) * 2 ^ ((2 * P.C_size + 1) * (ell + 1)) :=
        Nat.mul_le_mul h1 h2
      _ = 2 ^ ((P.C_front + 2 * P.C_size + 1) * (ell + 1)) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ ((C_base + 2) * (ell + 1)) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by dsimp only [C_base]; omega))
  have hxs_m : inputMetric xs ≤ 2 ^ ((C_base + 2) * (ell + 1)) := by
    refine (inputMetric_listNat_le xs 2 fun b hb => (hbits b hb).le).trans ?_
    rw [hlen]
    have hbpow : bits.eval x ≤ 2 ^ ((bits.factor + 2 * P.C_size + bits.degree + 2) * (ell + 1)) :=
      bits_pow_le P bits x
    have hle1 : 2 ^ ((bits.factor + 2 * P.C_size + bits.degree + 2) * (ell + 1)) ≤
        2 ^ (C_base * (ell + 1)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by dsimp only [C_base]; omega))
    have h3 : 3 ≤ 2 ^ (C_base * (ell + 1)) := le_trans (by decide : 3 ≤ 2 ^ 2)
      (Nat.pow_le_pow_right (by decide) (by
        have : 20 ≤ C_base := by dsimp only [C_base]; omega
        have := Nat.le_mul_of_pos_right C_base (by omega : 0 < ell + 1); omega))
    have h2x : 2 ^ (C_base * (ell + 1)) + 2 ^ (C_base * (ell + 1)) ≤
        2 ^ ((C_base + 2) * (ell + 1)) := by
      rw [← two_mul, ← pow_succ']
      apply Nat.pow_le_pow_right (by decide)
      have : (C_base + 2) * (ell + 1) = C_base * (ell + 1) + 2 * (ell + 1) := by ring
      omega
    have hbe : bits.eval x ≤ 2 ^ (C_base * (ell + 1)) := hbpow.trans hle1
    omega
  have hcomb1 := inputMetric_prod_le ((P.core x).toParsed (PublicInput.R x)) ((P.core x).store, xs)
  have hcomb2 := inputMetric_prod_le (P.core x).store xs
  have h3x : 3 * 2 ^ ((C_base + 2) * (ell + 1)) ≤ 2 ^ ((C_base + 10) * (ell + 1)) := by
    have h3 : 3 ≤ 2 ^ (8 * (ell + 1)) := le_trans (by decide : 3 ≤ 2 ^ 8)
      (Nat.pow_le_pow_right (by decide) (by omega))
    calc
      3 * 2 ^ ((C_base + 2) * (ell + 1)) ≤ 2 ^ (8 * (ell + 1)) * 2 ^ ((C_base + 2) * (ell + 1)) :=
        Nat.mul_le_mul_right _ h3
      _ = 2 ^ ((C_base + 10) * (ell + 1)) := by rw [← pow_add]; ring_nf
  change inputMetric ((P.core x).toParsed (PublicInput.R x), (P.core x).store, xs) ≤
    2 ^ ((C_base + 10) * (ell + 1))
  omega

/-! ## 3. Generic wide-VM exact replay lemmas -/

private theorem seed_image_eq (T : ℕ) (xs : List ℕ) :
    seedValue T xs = VM.image T (initial xs) := by
  funext i
  unfold seedValue VM.image initial
  split_ifs <;> rfl

theorem replay_wide_exact {I : Type} [Code I ℕ]
    {p : Prog} {x : I} {stf : NatState} {k W maxMem maxTape : ℕ} (L T : ℕ)
    (hr : NatRun (MachineKit.Portable.flat p) W maxMem maxTape
      (initial (Code.encode (Value := ℕ) x)) stf k)
    (hW1 : 1 < W) (hWL : W ≤ 2 ^ L) (hkT : k ≤ T) (hMT : maxMem ≤ T) (hNT : maxTape ≤ T)
    (hinit : ∀ i, (initial (Code.encode (Value := ℕ) x)).tape i < W) :
    Bank.Rep L (16 + T + T) (VM.image T stf)
      (simulate (VM.frame T 0 0 L T (VM.table (MachineKit.Portable.flat p))
        (seed L T (Code.encode (Value := ℕ) x)))) ∧
    VM.Fits L (VM.image T stf) := by
  obtain ⟨Kp, dp, hp⟩ := VM.binaryArithmetic.priced
  let xs := Code.encode (Value := ℕ) x
  have hf : VM.Fits L (VM.image T (initial xs)) := by
    rw [← seed_image_eq]
    intro i
    exact (seed_value_lt T xs (by omega) hinit i).trans_le hWL
  have hrp : Bank.Rep L (VM.slots T) (VM.image T (initial xs)) (seed L T xs) := by
    rw [← seed_image_eq]
    exact seed_rep L T xs
  have tr := VM.interpret hr hWL hMT hNT hf
  obtain ⟨hb, _⟩ := MachineKit.Wide.execute hp tr hf hrp hkT
  exact ⟨hb, tr.final_fits hf⟩

/-! ## 4. Factored Stage 2 & Stage 1 wide-replay theorems -/

private theorem materializeSeeds_metricCap (pkt : SeedPacket) :
    (materializeSeeds pkt).metricCap = 2 ^ pkt.2.2.1 := rfl

private theorem mat_of_reps (ell unit kb wb reps fuel hb r qual ov fe capE hw : ℕ) :
    (materializeSeeds (seedPacketOf ell unit kb wb reps fuel hb r qual ov fe capE hw)).reps =
      reps := rfl

private theorem seedPacket_reps_eq (a A_setup C_w C_κ C_W₀ D_cap d_cap e_cap ell : ℕ) :
    (materializeSeeds (seedPacket a A_setup C_w C_κ C_W₀ D_cap d_cap e_cap ell)).reps =
      a * ell + 15 * ell + 2 :=
  mat_of_reps _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem pkt_of_capE (ell unit kb wb reps fuel hb r qual ov fe capE hw : ℕ) :
    (seedPacketOf ell unit kb wb reps fuel hb r qual ov fe capE hw).2.2.1 = capE := rfl

private theorem seedPacket_capExp_exists (a A_setup C_w C_κ C_W₀ D_cap d_cap e_cap ell : ℕ) :
    ∃ rest : ℕ, (seedPacket a A_setup C_w C_κ C_W₀ D_cap d_cap e_cap ell).2.2.1 =
      e_cap * (rest + D_cap * (ell + 1) ^ d_cap + 500) :=
  ⟨_, pkt_of_capE _ _ _ _ _ _ _ _ _ _ _ _ _⟩

private theorem outCap_pos (Rpub : ℕ) : 1 ≤ outCap Rpub := by
  unfold outCap
  exact Nat.one_le_pow _ _ (by omega)

private theorem two_le_outCap (Rpub : ℕ) : 2 ≤ outCap Rpub := by
  unfold outCap
  exact le_trans (by decide : 2 ≤ 2 ^ 700) (Nat.pow_le_pow_left (by omega) 700)

private theorem rpub_le_outCap (Rpub : ℕ) : Rpub ≤ outCap Rpub := by
  unfold outCap
  exact (show Rpub ≤ 2 * Rpub + 2 by omega).trans (le_self_pow₀ (by omega) (by decide))

private theorem stage2_exact_replay {α : Type} [PublicInput α] {Store : Type}
    [Layout Store] [Code Store ℕ] [Loader Store] [Layout.MetricBound Store]
    [ClonePlan Store] [RawMetricPlan.Measure Store]
    (P : CoreProvider α Store)
    (bits : Budget) (hbits_ge_size : ∀ x : α, PublicInput.size x ≤ bits.eval x)
    (hbits_ge_minTape : ∀ x : α, P.minTape x ≤ bits.eval x)
    (a A_setup C_w C_sm C_ce d_ce C2 e2 K2 Cg2 dg2 : ℕ)
    (R2 : VerifiedRegion (fun inp : Stage2Input Store =>
      replyToOutput (Exit.exitRun P.evaluator (wideCheckPrep inp)).2))
    (hR2 : ∀ (ci : CoreInstance Store) (hm : 1 ≤ ci.net.m)
      (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
      (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
      (hRcurv : ci.L ≤ Rpub)
      (hE : Implements P.evaluator ci.family ci.store ci.κ ci.W₀ ci.queryWork ci.queryExp)
      (a_hier A_setup C_w : ℕ) (w : WideSeeds)
      (hw : SeedsValid a_hier A_setup C_w Rpub ci.κ ci.W₀ w)
      (flowOut priceW : List Parts),
      let inp : Stage2Input Store := (ci.toParsed Rpub, w, ci.store, flowOut, priceW)
      ∀ (T_q : ℕ),
        (∀ W b, W ≤ C2 * w.smallSum → b ≤ C2 * w.smallSum → ci.queryWork W b ≤ T_q) →
        R2.plan.cost inp ≤
          C2 * (ci.net.n + ci.net.m + ci.J + ci.K * (1 + T_q) +
            flowOut.length + priceW.length + 1) * w.smallSum ^ e2)
    (cfg : StageCfg)
    (hC_ce : 500 ≤ C_ce)
    (hcfg_L2 : cfg.C_L2 = (Cg2 + 2 * dg2 + 2) *
      (C_ce + (P.C_front + (2 * max P.C_size 1 + 2) * P.d_front + 2) +
        (bits.factor + 2 * P.C_size + bits.degree + 2) + 1500 + 1) ∧
      cfg.d_L2 = max d_ce 1)
    (hcfg_T2 :
      let Q2 := P.C_eval * (2 * C2 * C_sm + 1) ^ P.d_eval + 1
      cfg.d_T2 = max P.d_front (P.d_eval + e2) ∧
      cfg.C_T2 = K2 * (2 * P.C_front + C2 * (4 * (Q2 + 1) * P.C_size + 5) * C_sm ^ e2 +
        4 * P.C_size + 50) + 50)
    (hcfg_p2 : cfg.p2 = (wideStage2Region P.frontRegion R2).code.program)
    (hex2 : let WR2 := wideStage2Region P.frontRegion R2
      ∀ x : WideStage2Raw,
        ∃ (y : Output) (final : NatState) (steps width maxMem maxTape : ℕ),
          y = wideStage2Fn P.front (fun inp => replyToOutput (Exit.exitRun P.evaluator (wideCheckPrep inp)).2) x ∧
          NatRun (MachineKit.Portable.flat WR2.code.program) width maxMem maxTape
            (initial (Code.encode (Value := ℕ) x)) final steps ∧
          steps + maxMem + maxTape + (Code.encode (Value := ℕ) y).length ≤
            K2 * (WR2.plan.cost x + (Code.encode (Value := ℕ) x).length + 1 + 1) ∧
          width ≤ Cg2 * (inputMetric x + 2) ^ dg2 ∧
          1 < width ∧
          (∀ i, (initial (Code.encode (Value := ℕ) x)).tape i < width) ∧
          3 + 3 * ((Code.encode (Value := ℕ) x).length + (Code.encode (Value := ℕ) y).length) ≤ maxTape ∧
          (∀ j (hj : j < (Code.encode (Value := ℕ) y).length),
            final.tape (3 + 3 * (Code.encode (Value := ℕ) x).length + 3 * j + 1) =
              (Code.encode (Value := ℕ) y)[j]))
    (x : α) (hm : 1 ≤ (P.core x).net.m)
    (hSV : SeedsValid a A_setup C_w (PublicInput.R x) (coreWithW₀ P x).κ (coreWithW₀ P x).W₀
      (materializeSeeds (cfg.pkt (Nat.clog 2 (PublicInput.R x)))))
    (hsm : (materializeSeeds (cfg.pkt (Nat.clog 2 (PublicInput.R x)))).smallSum ≤
      C_sm * (Nat.clog 2 (PublicInput.R x) + 1))
    (hce : (cfg.pkt (Nat.clog 2 (PublicInput.R x))).2.2.1 ≤
      C_ce * (Nat.clog 2 (PublicInput.R x) + 1) ^ d_ce)
    (hbw : (materializeSeeds (cfg.pkt (Nat.clog 2 (PublicInput.R x)))).baseScale ≤
      2 ^ (cfg.pkt (Nat.clog 2 (PublicInput.R x))).2.2.1)
    (fl pr : List Parts)
    (hfl_len : fl.length = (P.core x).net.m) (hpr_len : pr.length ≤ (P.core x).net.n)
    (hfl_b : ∀ p ∈ fl, p.1 ≤ outCap (PublicInput.R x) ∧ p.2 ≤ outCap (PublicInput.R x))
    (hpr_b : ∀ p ∈ pr, p.1 ≤ outCap (PublicInput.R x) ∧ p.2 ≤ outCap (PublicInput.R x)) :
    let Rpub := PublicInput.R x
    let ell := Nat.clog 2 Rpub
    let raw := Code.encode (Value := ℕ) (PublicInput.encode x)
    let w := materializeSeeds (cfg.pkt ell)
    let L2 := cfg.L2 ell
    let T2 := cfg.T2 raw.length (bits.eval x) ell
    let y2 := replyToOutput (Exit.exitRun P.evaluator
      (wideCheckPrep ((P.core x).toParsed Rpub, w, (P.core x).store, fl, pr))).2
    let out2 := readStage2 (L2, (Code.encode (Value := ℕ) (w, raw, bits.eval x, fl, pr)).length,
      outCap Rpub, simulate (VM.frame T2 0 0 L2 T2 (VM.table (MachineKit.Portable.flat cfg.p2))
        (seed L2 T2 (Code.encode (Value := ℕ) (w, raw, bits.eval x, fl, pr)))))
    out2.1 = min (outCap Rpub) y2.1 ∧
    ((∀ v ∈ Code.encode (Value := ℕ) y2, v ≤ outCap Rpub) → out2 = y2) := by
  intro Rpub ell raw w L2 T2 y2 out2
  let ci' := coreWithW₀ P x
  let f2 : Stage2Input Store → Stage2Output := fun inp =>
    replyToOutput (Exit.exitRun P.evaluator (wideCheckPrep inp)).2
  let WR2 := wideStage2Region P.frontRegion R2
  let pkt := cfg.pkt ell
  let C_raw := P.C_front + (2 * max P.C_size 1 + 2) * P.d_front + 2
  let C_bitsM := bits.factor + 2 * P.C_size + bits.degree + 2
  let C_m2 := C_ce + C_raw + C_bitsM + 1500
  let d_m2 := max d_ce 1
  let Q2 := P.C_eval * (2 * C2 * C_sm + 1) ^ P.d_eval + 1
  obtain ⟨hell, hRpow, hR2pow, _, _⟩ := scale_pow_bounds P x
  have hR2pow' : Rpub + 2 ≤ 2 ^ (ell + 1) := hR2pow
  have hbw' : w.baseScale ≤ 2 ^ pkt.2.2.1 := hbw
  obtain ⟨_, _, hlin_sz, _, hJ, _⟩ := core_size_bounds P x
  have hmcap : w.metricCap = 2 ^ pkt.2.2.1 := materializeSeeds_metricCap pkt
  let z2 : WideStage2Raw := (w, raw, bits.eval x, fl, pr)
  obtain ⟨y2', stf, k2, W2, maxMem2, maxTape2, hy2', hrun2, hcost2, hW2, hW2_pos,
    hinit2, hroom2, hpost2⟩ := hex2 z2
  have hy2_eq : y2' = y2 := by
    rw [hy2']; unfold wideStage2Fn
    dsimp only [z2, raw, y2]
    rw [P.front_eq x (bits.eval x) (hbits_ge_minTape x)]
  subst hy2_eq
  -- Bound `W2 ≤ 2 ^ L2`
  have hM2 : inputMetric z2 ≤ 2 ^ (C_m2 * (ell + 1) ^ d_m2) := by
    have hv1 : 1 ≤ ell + 1 := Nat.succ_pos ell
    have hP1 : ell + 1 ≤ (ell + 1) ^ d_m2 := le_self_pow₀ hv1 (by dsimp only [d_m2]; omega)
    have hPce : (ell + 1) ^ d_ce ≤ (ell + 1) ^ d_m2 := Nat.pow_le_pow_right hv1 (le_max_left _ _)
    have hmw : inputMetric w ≤ 2 ^ ((C_ce + 3) * (ell + 1) ^ d_m2) := by
      refine (inputMetric_wideSeeds_le w).trans ?_
      have h3 : 2 ^ pkt.2.2.1 ≤ 2 ^ (C_ce * (ell + 1) ^ d_m2) :=
        Nat.pow_le_pow_right (by decide) (hce.trans (Nat.mul_le_mul_left _ hPce))
      have h20 : 20 ≤ 2 ^ (C_ce * (ell + 1) ^ d_m2) := le_trans (by decide : 20 ≤ 2 ^ 5)
        (Nat.pow_le_pow_right (by decide) (by
          have hpow1 : 1 ≤ (ell + 1) ^ d_m2 := Nat.one_le_pow _ _ hv1
          have := Nat.le_mul_of_pos_right C_ce hpow1; omega))
      have h4 : 3 * 2 ^ (C_ce * (ell + 1) ^ d_m2) ≤ 2 ^ ((C_ce + 3) * (ell + 1) ^ d_m2) := by
        have h3p : 3 ≤ 2 ^ (3 * (ell + 1) ^ d_m2) := le_trans (by decide : 3 ≤ 2 ^ 3)
          (Nat.pow_le_pow_right (by decide) (by have : 1 ≤ (ell + 1) ^ d_m2 := Nat.one_le_pow _ _ hv1; omega))
        calc 3 * 2 ^ (C_ce * (ell + 1) ^ d_m2)
            ≤ 2 ^ (3 * (ell + 1) ^ d_m2) * 2 ^ (C_ce * (ell + 1) ^ d_m2) :=
              Nat.mul_le_mul_right _ h3p
          _ = 2 ^ ((C_ce + 3) * (ell + 1) ^ d_m2) := by rw [← pow_add]; ring_nf
      have hmw' : w.baseScale ≤ 2 ^ pkt.2.2.1 := hbw
      rw [hmcap]
      omega
    have hmraw : inputMetric raw ≤ 2 ^ (C_raw * (ell + 1) ^ d_m2) :=
      (raw_metric_le P x).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hP1))
    have hmxs : inputMetric (bits.eval x) ≤ 2 ^ ((C_bitsM + 1) * (ell + 1) ^ d_m2) := by
      refine (inputMetric_nat_le _).trans ?_
      have h1 : bits.eval x ≤ 2 ^ (C_bitsM * (ell + 1)) := bits_pow_le P bits x
      have h2 : 2 ^ (C_bitsM * (ell + 1)) + 1 ≤ 2 ^ ((C_bitsM + 1) * (ell + 1)) := by
        have : 1 ≤ 2 ^ (C_bitsM * (ell + 1)) := Nat.one_le_two_pow
        have hexp : C_bitsM * (ell + 1) + 1 ≤ (C_bitsM + 1) * (ell + 1) := by
          have : (C_bitsM + 1) * (ell + 1) = C_bitsM * (ell + 1) + (ell + 1) := by ring
          omega
        calc
          2 ^ (C_bitsM * (ell + 1)) + 1
              ≤ 2 ^ (C_bitsM * (ell + 1)) + 2 ^ (C_bitsM * (ell + 1)) := by omega
          _ = 2 ^ (C_bitsM * (ell + 1) + 1) := by rw [pow_succ]; ring
          _ ≤ 2 ^ ((C_bitsM + 1) * (ell + 1)) := Nat.pow_le_pow_right (by decide) hexp
      exact (Nat.add_le_add_right h1 1).trans
        (h2.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hP1)))
    have hout_pow : outCap Rpub ≤ 2 ^ (1400 * (ell + 1)) := by
      unfold outCap
      have h1 : 2 * Rpub + 2 ≤ 2 ^ (2 * (ell + 1)) := by
        have h2 : 2 * Rpub + 2 ≤ 2 * (Rpub + 2) := by omega
        calc
          2 * Rpub + 2 ≤ 2 * 2 ^ (ell + 1) := h2.trans (Nat.mul_le_mul_left 2 hR2pow)
          _ = 2 ^ (ell + 2) := (pow_succ' 2 (ell + 1)).symm
          _ ≤ 2 ^ (2 * (ell + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
      calc
        (2 * Rpub + 2) ^ 700 ≤ (2 ^ (2 * (ell + 1))) ^ 700 := Nat.pow_le_pow_left h1 700
        _ = 2 ^ (1400 * (ell + 1)) := by rw [← pow_mul]; ring_nf
    have hlist_parts : ∀ (ls : List Parts), ls.length ≤ Rpub →
        (∀ p ∈ ls, p.1 ≤ outCap Rpub ∧ p.2 ≤ outCap Rpub) →
        inputMetric ls ≤ 2 ^ (1420 * (ell + 1) ^ d_m2) := fun ls hls hlb => by
      refine (inputMetric_list_le ls (2 * outCap Rpub + 2) fun p hp =>
        inputMetric_parts_le p _ (hlb p hp).1 (hlb p hp).2).trans ?_
      have h1 : ls.length * (2 * outCap Rpub + 2) + ls.length + 1 ≤
          2 ^ (ell + 1) * (4 * 2 ^ (1400 * (ell + 1))) := by
        have hpos : 2 ≤ outCap Rpub := two_le_outCap Rpub
        have h4 : ls.length * (2 * outCap Rpub + 2) + ls.length + 1 ≤
            (ls.length + 1) * (2 * outCap Rpub + 3) := by nlinarith only
        have h5 : ls.length + 1 ≤ 2 ^ (ell + 1) := by omega
        have h6 : 2 * outCap Rpub + 3 ≤ 4 * 2 ^ (1400 * (ell + 1)) := by omega
        exact h4.trans (Nat.mul_le_mul h5 h6)
      have h2 : 2 ^ (ell + 1) * (4 * 2 ^ (1400 * (ell + 1))) ≤ 2 ^ (1420 * (ell + 1)) := by
        calc
          2 ^ (ell + 1) * (4 * 2 ^ (1400 * (ell + 1)))
              = 2 ^ (ell + 1) * (2 ^ 2 * 2 ^ (1400 * (ell + 1))) := by norm_num
          _ = 2 ^ ((ell + 1) + (2 + 1400 * (ell + 1))) := by rw [← pow_add, ← pow_add]
          _ ≤ 2 ^ (1420 * (ell + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
      exact (h1.trans h2).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hP1))
    have hRdims : (P.core x).net.n + (P.core x).net.m + (P.core x).K + 2 * (P.core x).net.U ≤ Rpub :=
      P.R_dims x
    have hmfl := hlist_parts fl (by omega) hfl_b
    have hmpr := hlist_parts pr (by omega) hpr_b
    have hc1 := inputMetric_prod_le w (raw, bits.eval x, fl, pr)
    have hc2 := inputMetric_prod_le raw (bits.eval x, fl, pr)
    have hc3 := inputMetric_prod_le (bits.eval x) (fl, pr)
    have hc4 := inputMetric_prod_le fl pr
    have hM_le : ∀ k, k ≤ C_ce + C_raw + C_bitsM + 1450 →
        2 ^ (k * (ell + 1) ^ d_m2) ≤ 2 ^ ((C_m2 - 10) * (ell + 1) ^ d_m2) := fun k hk =>
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by dsimp only [C_m2]; omega))
    have h5x : 5 * 2 ^ ((C_m2 - 10) * (ell + 1) ^ d_m2) ≤ 2 ^ (C_m2 * (ell + 1) ^ d_m2) := by
      have h1 : 5 ≤ 2 ^ (10 * (ell + 1) ^ d_m2) := le_trans (by decide : 5 ≤ 2 ^ 10)
        (Nat.pow_le_pow_right (by decide)
          (by have : 1 ≤ (ell + 1) ^ d_m2 := Nat.one_le_pow _ _ hv1; omega))
      calc
        5 * 2 ^ ((C_m2 - 10) * (ell + 1) ^ d_m2)
            ≤ 2 ^ (10 * (ell + 1) ^ d_m2) * 2 ^ ((C_m2 - 10) * (ell + 1) ^ d_m2) :=
          Nat.mul_le_mul_right _ h1
        _ = 2 ^ ((10 + (C_m2 - 10)) * (ell + 1) ^ d_m2) := by rw [← pow_add]; ring_nf
        _ = 2 ^ (C_m2 * (ell + 1) ^ d_m2) := by
          have : 10 ≤ C_m2 := by dsimp only [C_m2]; omega
          rw [Nat.add_sub_cancel' this]
    have ha1 := hmw.trans (hM_le _ (by omega))
    have ha2 := hmraw.trans (hM_le _ (by omega))
    have ha3 := hmxs.trans (hM_le _ (by omega))
    have ha4 := hmfl.trans (hM_le _ (by omega))
    have ha5 := hmpr.trans (hM_le _ (by omega))
    change inputMetric (w, raw, bits.eval x, fl, pr) ≤ _
    omega
  have hW2_le : W2 ≤ 2 ^ L2 := by
    refine hW2.trans ((Nat.mul_le_mul_left Cg2 (Nat.pow_le_pow_left
      (Nat.add_le_add_right hM2 2) dg2)).trans ((pow_envelope Cg2 dg2 _).trans ?_))
    apply Nat.pow_le_pow_right (by decide)
    dsimp only [L2, StageCfg.L2]
    rw [hcfg_L2.1, hcfg_L2.2]
    have h1 : 1 ≤ (ell + 1) ^ d_m2 := Nat.one_le_pow _ _ (Nat.succ_pos ell)
    have h2 : C_m2 * (ell + 1) ^ d_m2 + 1 ≤ (C_m2 + 1) * (ell + 1) ^ d_m2 := by
      have : (C_m2 + 1) * (ell + 1) ^ d_m2 = C_m2 * (ell + 1) ^ d_m2 + (ell + 1) ^ d_m2 := by ring
      omega
    calc
      (Cg2 + 2 * dg2 + 2) * (C_m2 * (ell + 1) ^ d_m2 + 1)
          ≤ (Cg2 + 2 * dg2 + 2) * ((C_m2 + 1) * (ell + 1) ^ d_m2) := Nat.mul_le_mul_left _ h2
      _ = (Cg2 + 2 * dg2 + 2) * (C_m2 + 1) * (ell + 1) ^ d_m2 := by ring
  -- Bound `k2 + maxMem2 + maxTape2 + (Code.encode y2).length ≤ T2`
  have hT2_le : k2 + maxMem2 + maxTape2 + (Code.encode (Value := ℕ) y2).length ≤ T2 := by
    refine hcost2.trans ?_
    have hwr2 : WR2.plan.cost z2 =
        1 + P.frontRegion.plan.cost (raw, bits.eval x) + 1 +
        R2.plan.cost ((P.core x).toParsed Rpub, w, (P.core x).store, fl, pr) := by
      dsimp only [WR2]
      rw [wideStage2Region_cost]
      dsimp only [z2, raw]
      rw [P.front_eq x (bits.eval x) (hbits_ge_minTape x)]
    rw [hwr2]
    have hfc := P.front_cost x (bits.eval x)
    let T_q2 := P.C_eval * (ci'.Tbase + 1) * ((2 * C2 * C_sm + 1) * (ell + 1)) ^ P.d_eval
    have hTq2 : ∀ W b, W ≤ C2 * w.smallSum → b ≤ C2 * w.smallSum → ci'.queryWork W b ≤ T_q2 := by
      intro W b hW hb
      refine (P.queryWork_le x W b).trans ?_
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_left
      have h1 : W ≤ C2 * C_sm * (ell + 1) :=
        hW.trans ((Nat.mul_le_mul_left C2 hsm).trans_eq (Nat.mul_assoc _ _ _).symm)
      have h2 : b ≤ C2 * C_sm * (ell + 1) :=
        hb.trans ((Nat.mul_le_mul_left C2 hsm).trans_eq (Nat.mul_assoc _ _ _).symm)
      have hdist : (2 * C2 * C_sm + 1) * (ell + 1) =
          C2 * C_sm * (ell + 1) + C2 * C_sm * (ell + 1) + (ell + 1) := by ring
      change b + W + (ell + 1) ≤ _
      omega
    have hr2 := hR2 ci' hm Rpub (P.R_two x) (P.R_dims x) (P.R_curv x)
      (coreWithW₀_implements P x) a A_setup C_w w hSV fl pr T_q2 hTq2
    have hTq2_le : 1 + T_q2 ≤ (Q2 + 1) * (1 + ci'.Tbase) * (ell + 1) ^ P.d_eval := by
      dsimp only [T_q2, Q2]
      rw [mul_pow]
      have h1 : 1 ≤ (1 + ci'.Tbase) * (ell + 1) ^ P.d_eval :=
        Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (Nat.succ_pos ell))
      have h2 : P.C_eval * (ci'.Tbase + 1) * ((2 * C2 * C_sm + 1) ^ P.d_eval * (ell + 1) ^ P.d_eval) =
          (P.C_eval * (2 * C2 * C_sm + 1) ^ P.d_eval) * (1 + ci'.Tbase) * (ell + 1) ^ P.d_eval := by
        ring
      have h3 : (P.C_eval * (2 * C2 * C_sm + 1) ^ P.d_eval + 1 + 1) * (1 + ci'.Tbase) * (ell + 1) ^ P.d_eval =
          (P.C_eval * (2 * C2 * C_sm + 1) ^ P.d_eval) * (1 + ci'.Tbase) * (ell + 1) ^ P.d_eval +
          2 * ((1 + ci'.Tbase) * (ell + 1) ^ P.d_eval) := by ring
      omega
    have hKT_le : ci'.K * (1 + T_q2) ≤ (Q2 + 1) * P.C_size * PublicInput.size x * (ell + 1) ^ P.d_eval := by
      have hKsz : ci'.K * (1 + ci'.Tbase) ≤ P.C_size * PublicInput.size x := by
        have hdom := P.size_dom x
        dsimp only at hdom; unfold solverSize at hdom
        have hD : 1 ≤ (ci'.Lnum + ci'.Lden - 1) / ci'.Lden :=
          (Nat.le_div_iff_mul_le ci'.Lden_pos).mpr (by have := ci'.L_one_le; omega)
        have hDsq : 1 ≤ ((ci'.Lnum + ci'.Lden - 1) / ci'.Lden) * (Nat.sqrt (ci'.net.U / ci'.net.eps) + 1) :=
          Nat.mul_pos hD (Nat.succ_pos _)
        have h1 : ci'.K * (1 + ci'.Tbase) ≤
            (ci'.net.n + ci'.net.m * ci'.arity ^ 2 * (ci'.arity ^ 2 + ci'.Tbase) +
              ci'.K * (1 + ci'.Tbase) + 1) *
            (((ci'.Lnum + ci'.Lden - 1) / ci'.Lden) * (Nat.sqrt (ci'.net.U / ci'.net.eps) + 1)) :=
          (show ci'.K * (1 + ci'.Tbase) ≤ _ by omega).trans (Nat.le_mul_of_pos_right _ hDsq)
        rw [← Nat.mul_assoc] at h1
        exact h1.trans hdom
      calc
        ci'.K * (1 + T_q2) ≤ ci'.K * ((Q2 + 1) * (1 + ci'.Tbase) * (ell + 1) ^ P.d_eval) :=
          Nat.mul_le_mul_left _ hTq2_le
        _ = (Q2 + 1) * (ci'.K * (1 + ci'.Tbase)) * (ell + 1) ^ P.d_eval := by ring
        _ ≤ (Q2 + 1) * (P.C_size * PublicInput.size x) * (ell + 1) ^ P.d_eval :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hKsz)
        _ = (Q2 + 1) * P.C_size * PublicInput.size x * (ell + 1) ^ P.d_eval := by ring
    have hdim_le : ci'.net.n + ci'.net.m + ci'.J + ci'.K * (1 + T_q2) +
        fl.length + pr.length + 1 ≤
        (4 * (Q2 + 1) * P.C_size + 5) * PublicInput.size x * (ell + 1) ^ P.d_eval := by
      have hpow1 : 1 ≤ (ell + 1) ^ P.d_eval := Nat.one_le_pow _ _ (Nat.succ_pos ell)
      have hnm : ci'.net.n + ci'.net.m + ci'.J + fl.length + pr.length + 1 ≤
          3 * (P.C_size * PublicInput.size x) := by
        change (P.core x).net.n + (P.core x).net.m + (P.core x).J + fl.length + pr.length + 1 ≤ _
        omega
      have hnm2 : 3 * (P.C_size * PublicInput.size x) ≤
          3 * P.C_size * PublicInput.size x * (ell + 1) ^ P.d_eval := by
        have := Nat.le_mul_of_pos_right (3 * P.C_size * PublicInput.size x) hpow1
        simpa only [Nat.mul_assoc] using this
      have hdist : (4 * (Q2 + 1) * P.C_size + 5) * PublicInput.size x * (ell + 1) ^ P.d_eval =
          3 * (Q2 + 1) * P.C_size * PublicInput.size x * (ell + 1) ^ P.d_eval +
          (Q2 + 1) * P.C_size * PublicInput.size x * (ell + 1) ^ P.d_eval +
          5 * PublicInput.size x * (ell + 1) ^ P.d_eval := by ring
      have h3p : 3 * P.C_size * PublicInput.size x * (ell + 1) ^ P.d_eval ≤
          3 * (Q2 + 1) * P.C_size * PublicInput.size x * (ell + 1) ^ P.d_eval := by
        have := Nat.mul_le_mul_right (P.C_size * PublicInput.size x * (ell + 1) ^ P.d_eval)
          (show 3 ≤ 3 * (Q2 + 1) by omega)
        simpa only [Nat.mul_assoc] using this
      omega
    let U := (raw.length + bits.eval x + 1) * (ell + 1) ^ cfg.d_T2
    have hr2_le : R2.plan.cost ((P.core x).toParsed Rpub, w, (P.core x).store, fl, pr) ≤
        C2 * (4 * (Q2 + 1) * P.C_size + 5) * C_sm ^ e2 * U := by
      refine hr2.trans ?_
      have hsm_p : w.smallSum ^ e2 ≤ C_sm ^ e2 * (ell + 1) ^ e2 := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left hsm e2
      have hsize_le : PublicInput.size x ≤ raw.length + bits.eval x + 1 :=
        (hbits_ge_size x).trans (by omega)
      have hpow_d : (ell + 1) ^ (P.d_eval + e2) ≤ (ell + 1) ^ cfg.d_T2 :=
        Nat.pow_le_pow_right (Nat.succ_pos ell) (by rw [hcfg_T2.1]; exact le_max_right _ _)
      calc
        C2 * (ci'.net.n + ci'.net.m + ci'.J + ci'.K * (1 + T_q2) + fl.length + pr.length + 1) *
            w.smallSum ^ e2
            ≤ C2 * ((4 * (Q2 + 1) * P.C_size + 5) * PublicInput.size x * (ell + 1) ^ P.d_eval) *
              (C_sm ^ e2 * (ell + 1) ^ e2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hdim_le) hsm_p
        _ = C2 * (4 * (Q2 + 1) * P.C_size + 5) * C_sm ^ e2 * PublicInput.size x *
              (ell + 1) ^ (P.d_eval + e2) := by rw [pow_add]; ring
        _ ≤ C2 * (4 * (Q2 + 1) * P.C_size + 5) * C_sm ^ e2 *
              (raw.length + bits.eval x + 1) * (ell + 1) ^ cfg.d_T2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hsize_le) hpow_d
        _ = C2 * (4 * (Q2 + 1) * P.C_size + 5) * C_sm ^ e2 * U := by dsimp only [U]; ring
    have hfc_le : P.frontRegion.plan.cost (raw, bits.eval x) ≤ 2 * P.C_front * U := by
      refine hfc.trans ?_
      have hs : PublicInput.size x + 1 ≤ 2 * (raw.length + bits.eval x + 1) := by
        have := hbits_ge_size x; omega
      have hp : (ell + 1) ^ P.d_front ≤ (ell + 1) ^ cfg.d_T2 :=
        Nat.pow_le_pow_right (Nat.succ_pos ell) (by rw [hcfg_T2.1]; exact le_max_left _ _)
      calc
        P.C_front * (PublicInput.size x + 1) * (ell + 1) ^ P.d_front
            ≤ P.C_front * (2 * (raw.length + bits.eval x + 1)) * (ell + 1) ^ cfg.d_T2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) hp
        _ = 2 * P.C_front * U := by dsimp only [U]; ring
    have hz2_len : (Code.encode (Value := ℕ) z2).length ≤ (4 * P.C_size + 25) * U := by
      dsimp only [z2]
      rw [← stage2Payload_eq_encode]
      unfold stage2Payload stage2PayloadLen
      rw [Coordinates.length_tabulate]
      have hsz : PublicInput.size x ≤ bits.eval x := hbits_ge_size x
      have h2mn : 2 * fl.length + 2 * pr.length ≤ 2 * (P.C_size * bits.eval x) := by
        have h1 : fl.length + pr.length ≤ P.C_size * PublicInput.size x := by omega
        have h2 : P.C_size * PublicInput.size x ≤ P.C_size * bits.eval x :=
          Nat.mul_le_mul_left _ hsz
        omega
      have h1 : 20 + raw.length + 2 * fl.length + 2 * pr.length ≤
          (4 * P.C_size + 25) * (raw.length + bits.eval x + 1) := by
        have hdist : (4 * P.C_size + 25) * (raw.length + bits.eval x + 1) =
            4 * (P.C_size * raw.length) + 4 * (P.C_size * bits.eval x) + 4 * P.C_size +
            25 * raw.length + 25 * bits.eval x + 25 := by ring
        omega
      calc
        20 + raw.length + 2 * fl.length + 2 * pr.length
            ≤ (4 * P.C_size + 25) * (raw.length + bits.eval x + 1) := h1
        _ ≤ (4 * P.C_size + 25) * (raw.length + bits.eval x + 1) * (ell + 1) ^ cfg.d_T2 :=
          Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos ell))
        _ = (4 * P.C_size + 25) * U := by dsimp only [U]; ring
    have h4_le : 4 ≤ 25 * U := by
      have : 1 ≤ U := Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow _ _ (Nat.succ_pos ell))
      omega
    have hsum : 1 + P.frontRegion.plan.cost (raw, bits.eval x) + 1 +
        R2.plan.cost ((P.core x).toParsed Rpub, w, (P.core x).store, fl, pr) +
        (Code.encode (Value := ℕ) z2).length + 1 + 1 ≤
        (2 * P.C_front + C2 * (4 * (Q2 + 1) * P.C_size + 5) * C_sm ^ e2 +
          4 * P.C_size + 50) * U := by
      have hdist : (2 * P.C_front + C2 * (4 * (Q2 + 1) * P.C_size + 5) * C_sm ^ e2 +
          4 * P.C_size + 50) * U =
          2 * P.C_front * U +
          C2 * (4 * (Q2 + 1) * P.C_size + 5) * C_sm ^ e2 * U +
          (4 * P.C_size + 25) * U + 25 * U := by ring
      omega
    calc
      K2 * (1 + P.frontRegion.plan.cost (raw, bits.eval x) + 1 +
          R2.plan.cost ((P.core x).toParsed Rpub, w, (P.core x).store, fl, pr) +
          (Code.encode (Value := ℕ) z2).length + 1 + 1)
          ≤ K2 * ((2 * P.C_front + C2 * (4 * (Q2 + 1) * P.C_size + 5) * C_sm ^ e2 +
            4 * P.C_size + 50) * U) := Nat.mul_le_mul_left K2 hsum
      _ = (K2 * (2 * P.C_front + C2 * (4 * (Q2 + 1) * P.C_size + 5) * C_sm ^ e2 +
            4 * P.C_size + 50)) * U := by ring
      _ ≤ cfg.C_T2 * U := Nat.mul_le_mul_right U (by dsimp only [Q2]; rw [hcfg_T2.2]; omega)
      _ = T2 := by dsimp only [T2, StageCfg.T2, U]; ring
  -- Replay Stage 2 wide VM via `replay_wide_exact`!
  dsimp only [out2]
  rw [hcfg_p2]
  have hk2_le : k2 ≤ T2 := by omega
  have hM2_le : maxMem2 ≤ T2 := by omega
  have hN2_le : maxTape2 ≤ T2 := by omega
  have hroom2_le : 3 + 3 * ((Code.encode (Value := ℕ) z2).length +
      (Code.encode (Value := ℕ) y2).length) ≤ T2 := hroom2.trans hN2_le
  obtain ⟨hbank2, hfit2⟩ := replay_wide_exact L2 T2 hrun2 hW2_pos hW2_le hk2_le hM2_le hN2_le hinit2
  have hval2 : ∀ v ∈ Code.encode (Value := ℕ) y2, v < 2 ^ L2 := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    have heq := hpost2 j hj
    rw [← heq, ← VM.read_tape T2 stf (by omega)]
    exact hfit2 _
  have htape2 : ∀ j < T2, VM.image T2 stf (16 + j) = stf.tape j := fun j hj =>
    VM.read_tape T2 stf hj
  refine ⟨readStage2_flag_tape hbank2 y2 hroom2_le hval2 htape2 hpost2, fun hcap => ?_⟩
  have hfl2 : y2.2.2.1.length ≤ outCap Rpub := hcap _ (by rw [code_stage2]; simp [s2Packet])
  have hpr2 : y2.2.2.2.length ≤ outCap Rpub := hcap _ (by rw [code_stage2]; simp [s2Packet])
  rw [readStage2_tape hbank2 y2 hroom2_le hval2 htape2 hpost2 hfl2 hpr2,
    clippedStage2_eq y2 (outCap Rpub) hcap]

private theorem stage1_good_replay {α : Type} [PublicInput α] {Store : Type}
    [Layout Store] [Code Store ℕ] [Loader Store] [Layout.MetricBound Store]
    [ClonePlan Store] [RawMetricPlan.Measure Store]
    (P : CoreProvider α Store)
    (bits : Budget) (hbits_ge_size : ∀ x : α, PublicInput.size x ≤ bits.eval x)
    (hbits_ge_minTape : ∀ x : α, P.minTape x ≤ bits.eval x)
    (a A_setup C_w C_sm C_ce d_ce C1 e1 K1 Cg1 dg1 : ℕ)
    (hbits_def : bits.factor = P.C_size + C1 * (a + 18) * P.C_size * C_sm ^ e1 + 10 ∧
      bits.degree = e1 + 1)
    (setupBuild : Store × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx Store))
    (R1 : VerifiedRegion (fun inp : Stage1Input Store =>
      let dec := Loop.output P.evaluator (compiledRefine P.evaluator setupBuild) (wideStartup inp)
      if dec.1 = 2 then (1, dec.2.1) else (0, emptyReply)))
    (hR1 : ∀ (a_h : ℕ) (ci : CoreInstance Store) (hm : 1 ≤ ci.net.m)
      (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
      (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
      (hRcurv : ci.L ≤ Rpub)
      (hE : Implements P.evaluator ci.family ci.store ci.κ ci.W₀ ci.queryWork ci.queryExp)
      (w : WideSeeds) (hw : SeedsValid a_h A_setup C_w Rpub ci.κ ci.W₀ w),
      let g : ArcRowsWords.Input :=
        (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val))
      ∀ (num : ci.inst.G.Hub ≃ Fin (collapseGraph g).1),
        (∀ u : Fin ci.net.n,
          (collapseGraph g).2.getD u.val 0 = (ci.inst.G.collapseWith num u).val) →
        let I := ci.inst.joinWith ci.net.startFlow num
        ∃ (tapeNeed : ℕ) (goodTape : List (Fin 2) → Prop),
          tapeNeed ≤ C1 * (w.reps + 1) *
            (I.n + I.m * ci.arity + I.K + 1) *
            ((ci.Lnum + ci.Lden - 1) / ci.Lden) *
            (Nat.sqrt (ci.net.U / ci.net.eps) + 1) *
            (w.ell + w.unit + w.kappaBits + w.widthBase + 1) ^ e1 ∧
          (∀ N : ℕ, tapeNeed ≤ N →
            ENNReal.ofReal (tapeFraction N
              (fun bs => ¬ goodTape (bs.map fun b => if b then 1 else 0)) : ℝ) ≤
              ENNReal.ofReal (1 / (Rpub : ℝ) ^ a_h)) ∧
          (∀ (bits : List (Fin 2)), tapeNeed ≤ bits.length → goodTape bits →
            ∀ (T_q : ℕ),
              (∀ W b, W ≤ C1 * w.smallSum → b ≤ C1 * w.smallSum →
                ci.queryWork W b ≤ T_q) →
              let xs := bits.map Fin.val
              let inp : Stage1Input Store := (ci.toParsed Rpub, w, ci.store, xs)
              C1 * (inputMetric (ci.toParsed Rpub, ci.store, xs) + w.baseScale) ^ e1 ≤
                  w.metricCap →
              let dec := Loop.output P.evaluator (compiledRefine P.evaluator setupBuild) (wideStartup inp)
              let out := if dec.1 = 2 then (1, dec.2.1) else (0, emptyReply)
              out.1 = 1 ∧
              Exit.flag out.2 = 1 ∧
              (∃ x1 : Exit.Call,
                out.2 = (Exit.exitRun P.evaluator (ci.store, x1)).2 ∧
                ExitStaticMatch x1.1
                  (wideCheckPrep (ci.toParsed Rpub, w, ci.store, [], [])).2.1 ∧
                x1.2.1 = (wideCheckPrep (ci.toParsed Rpub, w, ci.store, [], [])).2.2.1 ∧
                Exit.collapse x1 = List.range x1.1.1.1) ∧
              R1.plan.cost inp ≤
                C1 * (w.reps + 1) *
                  (P.copyStore.plan.cost ci.store + P.measureStore.plan.cost ci.store +
                    (ci.net.n + I.m * ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + I.K * (1 + T_q) + 1) *
                    ((ci.Lnum + ci.Lden - 1) / ci.Lden) *
                    (Nat.sqrt (ci.net.U / ci.net.eps) + 1) + 1) *
                  w.smallSum ^ e1 +
                C1 * w.fuel * (xs.length + 1)))
    (cfg : StageCfg)
    (hC_ce : 500 ≤ C_ce)
    (hcfg_a : cfg.a = a)
    (hcfg_L1 : cfg.C_L1 = (Cg1 + 2 * dg1 + 2) *
      (C_ce + (P.C_front + (2 * max P.C_size 1 + 2) * P.d_front + 2) +
        (bits.factor + 2 * P.C_size + bits.degree + 2) + 20 + 1) ∧
      cfg.d_L1 = max d_ce 1)
    (hcfg_T1 :
      let Q1 := P.C_eval * (2 * C1 * C_sm + 1) ^ P.d_eval + 1
      cfg.d_T1 = max (max P.d_front P.d_eval + e1 + 1) (bits.degree + 2) ∧
      cfg.C_T1 = K1 * (2 * P.C_front +
        C1 * (a + 18) * (4 * P.C_front + (Q1 + 1) * P.C_size + 2) * C_sm ^ e1 +
        C1 * 4000 * 2 + 50) + 50)
    (hcfg_p1 : cfg.p1 = (wideStage1Region P.frontRegion R1).code.program)
    (hex1 : let WR1 := wideStage1Region P.frontRegion R1
      let f1 : Stage1Input Store → Stage1Output := fun inp =>
        let dec := Loop.output P.evaluator (compiledRefine P.evaluator setupBuild) (wideStartup inp)
        if dec.1 = 2 then (1, dec.2.1) else (0, emptyReply)
      ∀ x : WideStage1Raw,
        ∃ (y : Stage1Output) (final : NatState) (steps width maxMem maxTape : ℕ),
          y = wideStage1Fn P.front f1 x ∧
          NatRun (MachineKit.Portable.flat WR1.code.program) width maxMem maxTape
            (initial (Code.encode (Value := ℕ) x)) final steps ∧
          steps + maxMem + maxTape + (Code.encode (Value := ℕ) y).length ≤
            K1 * (WR1.plan.cost x + (Code.encode (Value := ℕ) x).length + 1 + 1) ∧
          width ≤ Cg1 * (inputMetric x + 2) ^ dg1 ∧
          1 < width ∧
          (∀ i, (initial (Code.encode (Value := ℕ) x)).tape i < width) ∧
          3 + 3 * ((Code.encode (Value := ℕ) x).length + (Code.encode (Value := ℕ) y).length) ≤ maxTape ∧
          (∀ j (hj : j < (Code.encode (Value := ℕ) y).length),
            final.tape (3 + 3 * (Code.encode (Value := ℕ) x).length + 3 * j + 1) =
              (Code.encode (Value := ℕ) y)[j]))
    (x : α) (hm : 1 ≤ (P.core x).net.m)
    (hSV : SeedsValid a A_setup C_w (PublicInput.R x) (coreWithW₀ P x).κ (coreWithW₀ P x).W₀
      (materializeSeeds (cfg.pkt (Nat.clog 2 (PublicInput.R x)))))
    (hsm : (materializeSeeds (cfg.pkt (Nat.clog 2 (PublicInput.R x)))).smallSum ≤
      C_sm * (Nat.clog 2 (PublicInput.R x) + 1))
    (hce : (cfg.pkt (Nat.clog 2 (PublicInput.R x))).2.2.1 ≤
      C_ce * (Nat.clog 2 (PublicInput.R x) + 1) ^ d_ce)
    (hbw : (materializeSeeds (cfg.pkt (Nat.clog 2 (PublicInput.R x)))).baseScale ≤
      2 ^ (cfg.pkt (Nat.clog 2 (PublicInput.R x))).2.2.1)
    (hcap_ok : ∀ (xs : List ℕ), xs.length = bits.eval x → (∀ b ∈ xs, b < 2) →
      C1 * (inputMetric ((coreWithW₀ P x).toParsed (PublicInput.R x), (coreWithW₀ P x).store, xs) +
        (materializeSeeds (cfg.pkt (Nat.clog 2 (PublicInput.R x)))).baseScale) ^ e1 ≤
        (materializeSeeds (cfg.pkt (Nat.clog 2 (PublicInput.R x)))).metricCap) :
    let Rpub := PublicInput.R x
    let ell := Nat.clog 2 Rpub
    let pkt := cfg.pkt ell
    let w := materializeSeeds pkt
    ∃ goodTape : List (Fin 2) → Prop,
      (ENNReal.ofReal (tapeFraction (bits.eval x)
        (fun bs => ¬ goodTape (bs.map fun b => if b then 1 else 0)) : ℝ) ≤
        ENNReal.ofReal (1 / (Rpub : ℝ) ^ a)) ∧
      (∀ (bs : List (Fin 2)), bs.length = bits.eval x → goodTape bs →
        let xs := bs.map Fin.val
        let raw := Code.encode (Value := ℕ) (PublicInput.encode x)
        let out1 := stage1SimFn cfg ((cfg.L1 ell, cfg.T1 raw.length xs.length ell, outCap Rpub),
          pkt, raw, xs)
        out1.1 = 1 ∧
        out1.2.2.1.length = (P.core x).net.m ∧
        out1.2.2.2.1.length ≤ (P.core x).net.n ∧
        Exit.flag (Exit.exitRun P.evaluator
          (wideCheckPrep ((P.core x).toParsed Rpub, w, (P.core x).store,
            out1.2.2.1, out1.2.2.2.1))).2 = 1) := by
  intro Rpub ell pkt w
  let ci' := coreWithW₀ P x
  let f1 : Stage1Input Store → Stage1Output := fun inp =>
    let dec := Loop.output P.evaluator (compiledRefine P.evaluator setupBuild) (wideStartup inp)
    if dec.1 = 2 then (1, dec.2.1) else (0, emptyReply)
  let WR1 := wideStage1Region P.frontRegion R1
  let C_raw := P.C_front + (2 * max P.C_size 1 + 2) * P.d_front + 2
  let C_bitsM := bits.factor + 2 * P.C_size + bits.degree + 2
  let C_m1 := C_ce + C_raw + C_bitsM + 20
  let d_m1 := max d_ce 1
  let Q1 := P.C_eval * (2 * C1 * C_sm + 1) ^ P.d_eval + 1
  obtain ⟨hell, hRpow, hR2pow, _, _⟩ := scale_pow_bounds P x
  obtain ⟨_, hS1, hlin_sz, _, hJ, _⟩ := core_size_bounds P x
  have hmcap : w.metricCap = 2 ^ pkt.2.2.1 := materializeSeeds_metricCap pkt
  obtain ⟨hk, hkn, num, _, hcol, _⟩ := collapse_spec ci'.inst.G hm
  obtain ⟨tapeNeed, goodTape, htape, hfrac, hgood⟩ :=
    hR1 a ci' hm Rpub (P.R_two x) (P.R_dims x) (P.R_curv x) (coreWithW₀_implements P x)
      w hSV num hcol
  -- Show `tapeNeed ≤ bits.eval x`
  have hreps : w.reps + 1 ≤ (a + 18) * (ell + 1) := by
    have hr : w.reps = cfg.a * ell + 15 * ell + 2 := seedPacket_reps_eq _ _ _ _ _ _ _ _ _
    rw [hr, hcfg_a]
    have hdist : (a + 18) * (ell + 1) = a * ell + a + 18 * ell + 18 := by ring
    omega
  have htape_le : tapeNeed ≤ bits.eval x := by
    refine htape.trans ?_
    let I := ci'.inst.joinWith ci'.net.startFlow num
    have hIn : I.n ≤ ci'.net.n := ci'.inst.G.joinedWith_size num hm
    have hIm : I.m = ci'.net.m := rfl
    have hIK : I.K = ci'.K := rfl
    have har1 : 1 ≤ ci'.arity := le_max_left _ _
    have har_le : ci'.arity ≤ ci'.arity ^ 2 * (ci'.arity ^ 2 + ci'.Tbase) := by
      have h1 : ci'.arity ≤ ci'.arity ^ 2 := by
        calc ci'.arity = ci'.arity * 1 := (Nat.mul_one _).symm
          _ ≤ ci'.arity * ci'.arity := Nat.mul_le_mul_left _ har1
          _ = ci'.arity ^ 2 := (sq _).symm
      have h2 : 1 ≤ ci'.arity ^ 2 + ci'.Tbase := by
        have : 1 ≤ ci'.arity ^ 2 := Nat.one_le_pow 2 _ har1; omega
      exact h1.trans (Nat.le_mul_of_pos_right _ h2)
    have hdim : I.n + I.m * ci'.arity + I.K + 1 ≤
        ci'.net.n + ci'.net.m * ci'.arity ^ 2 * (ci'.arity ^ 2 + ci'.Tbase) +
          ci'.K * (1 + ci'.Tbase) + 1 := by
      have h1 : I.m * ci'.arity ≤ ci'.net.m * (ci'.arity ^ 2 * (ci'.arity ^ 2 + ci'.Tbase)) := by
        rw [hIm]; exact Nat.mul_le_mul_left _ har_le
      have h2 : I.K ≤ ci'.K * (1 + ci'.Tbase) := by
        rw [hIK]; exact Nat.le_mul_of_pos_right _ (by omega)
      rw [Nat.mul_assoc ci'.net.m]
      omega
    have hdom := P.size_dom x
    dsimp only at hdom; unfold solverSize at hdom
    have hsz : (I.n + I.m * ci'.arity + I.K + 1) * ((ci'.Lnum + ci'.Lden - 1) / ci'.Lden) *
        (Nat.sqrt (ci'.net.U / ci'.net.eps) + 1) ≤ P.C_size * PublicInput.size x :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hdim)).trans hdom
    have hsm_p : (w.ell + w.unit + w.kappaBits + w.widthBase + 1) ^ e1 ≤
        C_sm ^ e1 * (ell + 1) ^ e1 := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hsm e1
    calc
      C1 * (w.reps + 1) * (I.n + I.m * ci'.arity + I.K + 1) *
          ((ci'.Lnum + ci'.Lden - 1) / ci'.Lden) *
          (Nat.sqrt (ci'.net.U / ci'.net.eps) + 1) *
          (w.ell + w.unit + w.kappaBits + w.widthBase + 1) ^ e1
          = C1 * (w.reps + 1) *
            ((I.n + I.m * ci'.arity + I.K + 1) * ((ci'.Lnum + ci'.Lden - 1) / ci'.Lden) *
              (Nat.sqrt (ci'.net.U / ci'.net.eps) + 1)) *
            (w.ell + w.unit + w.kappaBits + w.widthBase + 1) ^ e1 := by ring
      _ ≤ C1 * ((a + 18) * (ell + 1)) * (P.C_size * PublicInput.size x) *
            (C_sm ^ e1 * (ell + 1) ^ e1) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hreps) hsz) hsm_p
      _ = (C1 * (a + 18) * P.C_size * C_sm ^ e1) * PublicInput.size x * (ell + 1) ^ (e1 + 1) := by
        rw [pow_succ]; ring
      _ ≤ bits.eval x := by
        unfold Budget.eval logScale
        rw [hbits_def.1, hbits_def.2]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  refine ⟨goodTape, hfrac (bits.eval x) htape_le, fun bs hbs hgb => ?_⟩
  let xs := bs.map Fin.val
  let raw := Code.encode (Value := ℕ) (PublicInput.encode x)
  have hxs_len : xs.length = bits.eval x := by simp [xs, hbs]
  have hxs_bits : ∀ b ∈ xs, b < 2 := fun b hb => by
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb; exact c.isLt
  let T_q1 := P.C_eval * (ci'.Tbase + 1) * ((2 * C1 * C_sm + 1) * (ell + 1)) ^ P.d_eval
  have hTq1 : ∀ W b, W ≤ C1 * w.smallSum → b ≤ C1 * w.smallSum → ci'.queryWork W b ≤ T_q1 := by
    intro W b hW hb
    refine (P.queryWork_le x W b).trans ?_
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    have h1 : W ≤ C1 * C_sm * (ell + 1) :=
      hW.trans ((Nat.mul_le_mul_left C1 hsm).trans_eq (Nat.mul_assoc _ _ _).symm)
    have h2 : b ≤ C1 * C_sm * (ell + 1) :=
      hb.trans ((Nat.mul_le_mul_left C1 hsm).trans_eq (Nat.mul_assoc _ _ _).symm)
    have hdist : (2 * C1 * C_sm + 1) * (ell + 1) =
        C1 * C_sm * (ell + 1) + C1 * C_sm * (ell + 1) + (ell + 1) := by ring
    change b + W + (ell + 1) ≤ _
    omega
  have hcap := hcap_ok xs hxs_len hxs_bits
  obtain ⟨hout1_fl, hexit1_fl, ⟨x1, hx1_eq, hstat1, hpar1, hcol1⟩, hR1_cost⟩ :=
    hgood bs (by omega) hgb T_q1 hTq1 hcap
  -- Extract wide Stage 1 run on `z1 := (w, raw, xs)`
  let z1 : WideStage1Raw := (w, raw, xs)
  obtain ⟨y1, stf, k1, W1, maxMem1, maxTape1, hy1, hrun1, hcost1, hW1, hW1_pos,
    hinit1, hroom1, hpost1⟩ := hex1 z1
  have hy1_eq : y1 = f1 (ci'.toParsed Rpub, w, ci'.store, xs) := by
    rw [hy1]; unfold wideStage1Fn
    dsimp only [z1, raw]
    rw [hxs_len, P.front_eq x (bits.eval x) (hbits_ge_minTape x)]
    rfl
  subst hy1_eq
  let L1 := cfg.L1 ell
  let T1 := cfg.T1 raw.length xs.length ell
  -- Bound `W1 ≤ 2 ^ L1`
  have hM1 : inputMetric z1 ≤ 2 ^ (C_m1 * (ell + 1) ^ d_m1) := by
    have hv1 : 1 ≤ ell + 1 := Nat.succ_pos ell
    have hP1 : ell + 1 ≤ (ell + 1) ^ d_m1 := le_self_pow₀ hv1 (by dsimp only [d_m1]; omega)
    have hPce : (ell + 1) ^ d_ce ≤ (ell + 1) ^ d_m1 := Nat.pow_le_pow_right hv1 (le_max_left _ _)
    have hmw : inputMetric w ≤ 2 ^ ((C_ce + 3) * (ell + 1) ^ d_m1) := by
      refine (inputMetric_wideSeeds_le w).trans ?_
      have h3 : 2 ^ pkt.2.2.1 ≤ 2 ^ (C_ce * (ell + 1) ^ d_m1) :=
        Nat.pow_le_pow_right (by decide) (hce.trans (Nat.mul_le_mul_left _ hPce))
      have h20 : 20 ≤ 2 ^ (C_ce * (ell + 1) ^ d_m1) := le_trans (by decide : 20 ≤ 2 ^ 5)
        (Nat.pow_le_pow_right (by decide) (by
          have hpow1 : 1 ≤ (ell + 1) ^ d_m1 := Nat.one_le_pow _ _ hv1
          have := Nat.le_mul_of_pos_right C_ce hpow1; omega))
      have h4 : 3 * 2 ^ (C_ce * (ell + 1) ^ d_m1) ≤ 2 ^ ((C_ce + 3) * (ell + 1) ^ d_m1) := by
        have h3p : 3 ≤ 2 ^ (3 * (ell + 1) ^ d_m1) := le_trans (by decide : 3 ≤ 2 ^ 3)
          (Nat.pow_le_pow_right (by decide)
            (by have : 1 ≤ (ell + 1) ^ d_m1 := Nat.one_le_pow _ _ hv1; omega))
        calc 3 * 2 ^ (C_ce * (ell + 1) ^ d_m1)
            ≤ 2 ^ (3 * (ell + 1) ^ d_m1) * 2 ^ (C_ce * (ell + 1) ^ d_m1) :=
              Nat.mul_le_mul_right _ h3p
          _ = 2 ^ ((C_ce + 3) * (ell + 1) ^ d_m1) := by rw [← pow_add]; ring_nf
      have hmw' : w.baseScale ≤ 2 ^ pkt.2.2.1 := hbw
      rw [hmcap]
      omega
    have hmraw : inputMetric raw ≤ 2 ^ (C_raw * (ell + 1) ^ d_m1) :=
      (raw_metric_le P x).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hP1))
    have hmxs : inputMetric xs ≤ 2 ^ ((C_bitsM + 2) * (ell + 1) ^ d_m1) := by
      refine (inputMetric_listNat_le xs 2 fun b hb => (hxs_bits b hb).le).trans ?_
      rw [hxs_len]
      have h1 : bits.eval x ≤ 2 ^ (C_bitsM * (ell + 1)) := bits_pow_le P bits x
      have h3 : 3 ≤ 2 ^ (C_bitsM * (ell + 1)) := le_trans (by decide : 3 ≤ 2 ^ 2)
        (Nat.pow_le_pow_right (by decide) (by
          have : 2 ≤ C_bitsM := by dsimp only [C_bitsM]; omega
          have := Nat.le_mul_of_pos_right C_bitsM hv1; omega))
      have h2 : 2 ^ (C_bitsM * (ell + 1)) + 2 ^ (C_bitsM * (ell + 1)) ≤
          2 ^ ((C_bitsM + 2) * (ell + 1)) := by
        rw [← two_mul, ← pow_succ']
        apply Nat.pow_le_pow_right (by decide)
        have : (C_bitsM + 2) * (ell + 1) = C_bitsM * (ell + 1) + 2 * (ell + 1) := by ring
        omega
      exact (by omega : bits.eval x + 2 + 1 ≤
          2 ^ (C_bitsM * (ell + 1)) + 2 ^ (C_bitsM * (ell + 1))).trans
        (h2.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hP1)))
    have hc1 := inputMetric_prod_le w (raw, xs)
    have hc2 := inputMetric_prod_le raw xs
    have hM_le : ∀ k, k ≤ C_ce + C_raw + C_bitsM + 10 →
        2 ^ (k * (ell + 1) ^ d_m1) ≤ 2 ^ ((C_m1 - 5) * (ell + 1) ^ d_m1) := fun k hk =>
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by dsimp only [C_m1]; omega))
    have h3x : 3 * 2 ^ ((C_m1 - 5) * (ell + 1) ^ d_m1) ≤ 2 ^ (C_m1 * (ell + 1) ^ d_m1) := by
      have h1 : 3 ≤ 2 ^ (5 * (ell + 1) ^ d_m1) := le_trans (by decide : 3 ≤ 2 ^ 5)
        (Nat.pow_le_pow_right (by decide)
          (by have : 1 ≤ (ell + 1) ^ d_m1 := Nat.one_le_pow _ _ hv1; omega))
      calc
        3 * 2 ^ ((C_m1 - 5) * (ell + 1) ^ d_m1)
            ≤ 2 ^ (5 * (ell + 1) ^ d_m1) * 2 ^ ((C_m1 - 5) * (ell + 1) ^ d_m1) :=
          Nat.mul_le_mul_right _ h1
        _ = 2 ^ ((5 + (C_m1 - 5)) * (ell + 1) ^ d_m1) := by rw [← pow_add]; ring_nf
        _ = 2 ^ (C_m1 * (ell + 1) ^ d_m1) := by
          have : 5 ≤ C_m1 := by dsimp only [C_m1]; omega
          rw [Nat.add_sub_cancel' this]
    have ha1 := hmw.trans (hM_le _ (by omega))
    have ha2 := hmraw.trans (hM_le _ (by omega))
    have ha3 := hmxs.trans (hM_le _ (by omega))
    change inputMetric (w, raw, xs) ≤ _
    omega
  have hW1_le : W1 ≤ 2 ^ L1 := by
    refine hW1.trans ((Nat.mul_le_mul_left Cg1 (Nat.pow_le_pow_left
      (Nat.add_le_add_right hM1 2) dg1)).trans ((pow_envelope Cg1 dg1 _).trans ?_))
    apply Nat.pow_le_pow_right (by decide)
    dsimp only [L1, StageCfg.L1]
    rw [hcfg_L1.1, hcfg_L1.2]
    have h1 : 1 ≤ (ell + 1) ^ d_m1 := Nat.one_le_pow _ _ (Nat.succ_pos ell)
    have h2 : C_m1 * (ell + 1) ^ d_m1 + 1 ≤ (C_m1 + 1) * (ell + 1) ^ d_m1 := by
      have : (C_m1 + 1) * (ell + 1) ^ d_m1 = C_m1 * (ell + 1) ^ d_m1 + (ell + 1) ^ d_m1 := by ring
      omega
    calc
      (Cg1 + 2 * dg1 + 2) * (C_m1 * (ell + 1) ^ d_m1 + 1)
          ≤ (Cg1 + 2 * dg1 + 2) * ((C_m1 + 1) * (ell + 1) ^ d_m1) := Nat.mul_le_mul_left _ h2
      _ = (Cg1 + 2 * dg1 + 2) * (C_m1 + 1) * (ell + 1) ^ d_m1 := by ring
  -- Bound `k1 + maxMem1 + maxTape1 + (Code.encode y1).length ≤ T1`
  have hT1_le : k1 + maxMem1 + maxTape1 +
      (Code.encode (Value := ℕ) (f1 (ci'.toParsed Rpub, w, ci'.store, xs))).length ≤ T1 := by
    refine hcost1.trans ?_
    have hwr1 : WR1.plan.cost z1 =
        1 + P.frontRegion.plan.cost (raw, bits.eval x) + 1 +
        R1.plan.cost (ci'.toParsed Rpub, w, ci'.store, xs) := by
      dsimp only [WR1]
      rw [wideStage1Region_cost]
      dsimp only [z1, raw]
      rw [hxs_len, P.front_eq x (bits.eval x) (hbits_ge_minTape x)]
      rfl
    rw [hwr1]
    let U := (raw.length + xs.length + 1) * (ell + 1) ^ cfg.d_T1
    have hU_sz : PublicInput.size x ≤ raw.length + xs.length + 1 := by
      rw [hxs_len]; exact (hbits_ge_size x).trans (by omega)
    have hfc_le : P.frontRegion.plan.cost (raw, bits.eval x) ≤ 2 * P.C_front * U := by
      refine (P.front_cost x (bits.eval x)).trans ?_
      have hs : PublicInput.size x + 1 ≤ 2 * (raw.length + xs.length + 1) := by omega
      have hp : (ell + 1) ^ P.d_front ≤ (ell + 1) ^ cfg.d_T1 :=
        Nat.pow_le_pow_right (Nat.succ_pos ell) (by rw [hcfg_T1.1]; omega)
      calc
        P.C_front * (PublicInput.size x + 1) * (ell + 1) ^ P.d_front
            ≤ P.C_front * (2 * (raw.length + xs.length + 1)) * (ell + 1) ^ cfg.d_T1 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) hp
        _ = 2 * P.C_front * U := by dsimp only [U]; ring
    have hcp_le : P.copyStore.plan.cost ci'.store + P.measureStore.plan.cost ci'.store ≤
        4 * P.C_front * PublicInput.size x * (ell + 1) ^ P.d_front := by
      have h1 : P.copyStore.plan.cost (P.core x).store ≤
          P.C_front * (PublicInput.size x + 1) * (ell + 1) ^ P.d_front := P.copyStore_cost x
      have h2 : P.measureStore.plan.cost (P.core x).store ≤
          P.C_front * (PublicInput.size x + 1) * (ell + 1) ^ P.d_front := P.measureStore_cost x
      have hs : PublicInput.size x + 1 ≤ 2 * PublicInput.size x := by omega
      have h3 : P.C_front * (PublicInput.size x + 1) * (ell + 1) ^ P.d_front ≤
          2 * P.C_front * PublicInput.size x * (ell + 1) ^ P.d_front := by
        calc
          P.C_front * (PublicInput.size x + 1) * (ell + 1) ^ P.d_front
              ≤ P.C_front * (2 * PublicInput.size x) * (ell + 1) ^ P.d_front :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
          _ = 2 * P.C_front * PublicInput.size x * (ell + 1) ^ P.d_front := by ring
      have h4 : 2 * P.C_front * PublicInput.size x * (ell + 1) ^ P.d_front +
          2 * P.C_front * PublicInput.size x * (ell + 1) ^ P.d_front =
          4 * P.C_front * PublicInput.size x * (ell + 1) ^ P.d_front := by ring
      change P.copyStore.plan.cost (P.core x).store + P.measureStore.plan.cost (P.core x).store ≤ _
      omega
    have hTq1_a : ci'.arity ^ 2 + T_q1 ≤ (Q1 + 1) * (ci'.arity ^ 2 + ci'.Tbase) * (ell + 1) ^ P.d_eval := by
      have ha1 : 1 ≤ ci'.arity := le_max_left _ _
      have ha2 : 1 ≤ ci'.arity ^ 2 := Nat.one_le_pow 2 _ ha1
      dsimp only [T_q1, Q1]
      rw [mul_pow]
      have h1 : ci'.Tbase + 1 ≤ ci'.arity ^ 2 + ci'.Tbase := by omega
      have h2 : P.C_eval * (ci'.Tbase + 1) * ((2 * C1 * C_sm + 1) ^ P.d_eval * (ell + 1) ^ P.d_eval) ≤
          (P.C_eval * (2 * C1 * C_sm + 1) ^ P.d_eval) * (ci'.arity ^ 2 + ci'.Tbase) * (ell + 1) ^ P.d_eval := by
        have := Nat.mul_le_mul_right ((2 * C1 * C_sm + 1) ^ P.d_eval * (ell + 1) ^ P.d_eval)
          (Nat.mul_le_mul_left P.C_eval h1)
        have hl : P.C_eval * (ci'.arity ^ 2 + ci'.Tbase) *
            ((2 * C1 * C_sm + 1) ^ P.d_eval * (ell + 1) ^ P.d_eval) =
            (P.C_eval * (2 * C1 * C_sm + 1) ^ P.d_eval) * (ci'.arity ^ 2 + ci'.Tbase) *
            (ell + 1) ^ P.d_eval := by ring
        rwa [hl] at this
      have h3 : ci'.arity ^ 2 ≤ (ci'.arity ^ 2 + ci'.Tbase) * (ell + 1) ^ P.d_eval :=
        (by omega : ci'.arity ^ 2 ≤ ci'.arity ^ 2 + ci'.Tbase).trans
          (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos ell)))
      have hdist : (P.C_eval * (2 * C1 * C_sm + 1) ^ P.d_eval + 1 + 1) *
          (ci'.arity ^ 2 + ci'.Tbase) * (ell + 1) ^ P.d_eval =
          (P.C_eval * (2 * C1 * C_sm + 1) ^ P.d_eval) * (ci'.arity ^ 2 + ci'.Tbase) * (ell + 1) ^ P.d_eval +
          2 * ((ci'.arity ^ 2 + ci'.Tbase) * (ell + 1) ^ P.d_eval) := by ring
      omega
    have hTq1_b : 1 + T_q1 ≤ (Q1 + 1) * (1 + ci'.Tbase) * (ell + 1) ^ P.d_eval := by
      dsimp only [T_q1, Q1]
      rw [mul_pow]
      have h1 : 1 ≤ (1 + ci'.Tbase) * (ell + 1) ^ P.d_eval :=
        Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (Nat.succ_pos ell))
      have h2 : P.C_eval * (ci'.Tbase + 1) * ((2 * C1 * C_sm + 1) ^ P.d_eval * (ell + 1) ^ P.d_eval) =
          (P.C_eval * (2 * C1 * C_sm + 1) ^ P.d_eval) * (1 + ci'.Tbase) * (ell + 1) ^ P.d_eval := by ring
      have h3 : (P.C_eval * (2 * C1 * C_sm + 1) ^ P.d_eval + 1 + 1) * (1 + ci'.Tbase) * (ell + 1) ^ P.d_eval =
          (P.C_eval * (2 * C1 * C_sm + 1) ^ P.d_eval) * (1 + ci'.Tbase) * (ell + 1) ^ P.d_eval +
          2 * ((1 + ci'.Tbase) * (ell + 1) ^ P.d_eval) := by ring
      omega
    have hsol_le : (ci'.net.n + (ci'.inst.joinWith ci'.net.startFlow num).m * ci'.arity ^ 2 *
        (ci'.arity ^ 2 + T_q1) + (ci'.inst.joinWith ci'.net.startFlow num).K * (1 + T_q1) + 1) *
        ((ci'.Lnum + ci'.Lden - 1) / ci'.Lden) * (Nat.sqrt (ci'.net.U / ci'.net.eps) + 1) ≤
        (Q1 + 1) * P.C_size * PublicInput.size x * (ell + 1) ^ P.d_eval := by
      have h1 : ci'.net.n + ci'.net.m * ci'.arity ^ 2 * (ci'.arity ^ 2 + T_q1) +
          ci'.K * (1 + T_q1) + 1 ≤
          (Q1 + 1) * (ci'.net.n + ci'.net.m * ci'.arity ^ 2 * (ci'.arity ^ 2 + ci'.Tbase) +
            ci'.K * (1 + ci'.Tbase) + 1) * (ell + 1) ^ P.d_eval := by
        have ha : ci'.net.m * ci'.arity ^ 2 * (ci'.arity ^ 2 + T_q1) ≤
            (Q1 + 1) * (ci'.net.m * ci'.arity ^ 2 * (ci'.arity ^ 2 + ci'.Tbase)) * (ell + 1) ^ P.d_eval := by
          calc
            ci'.net.m * ci'.arity ^ 2 * (ci'.arity ^ 2 + T_q1)
                ≤ ci'.net.m * ci'.arity ^ 2 * ((Q1 + 1) * (ci'.arity ^ 2 + ci'.Tbase) * (ell + 1) ^ P.d_eval) :=
              Nat.mul_le_mul_left _ hTq1_a
            _ = (Q1 + 1) * (ci'.net.m * ci'.arity ^ 2 * (ci'.arity ^ 2 + ci'.Tbase)) * (ell + 1) ^ P.d_eval := by
              ring
        have hb : ci'.K * (1 + T_q1) ≤
            (Q1 + 1) * (ci'.K * (1 + ci'.Tbase)) * (ell + 1) ^ P.d_eval := by
          calc
            ci'.K * (1 + T_q1) ≤ ci'.K * ((Q1 + 1) * (1 + ci'.Tbase) * (ell + 1) ^ P.d_eval) :=
              Nat.mul_le_mul_left _ hTq1_b
            _ = (Q1 + 1) * (ci'.K * (1 + ci'.Tbase)) * (ell + 1) ^ P.d_eval := by ring
        have hc : ci'.net.n + 1 ≤ (Q1 + 1) * (ci'.net.n + 1) * (ell + 1) ^ P.d_eval :=
          (Nat.le_mul_of_pos_left _ (Nat.succ_pos Q1)).trans
            (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos ell)))
        have hdist : (Q1 + 1) * (ci'.net.n + ci'.net.m * ci'.arity ^ 2 * (ci'.arity ^ 2 + ci'.Tbase) +
            ci'.K * (1 + ci'.Tbase) + 1) * (ell + 1) ^ P.d_eval =
            (Q1 + 1) * (ci'.net.n + 1) * (ell + 1) ^ P.d_eval +
            (Q1 + 1) * (ci'.net.m * ci'.arity ^ 2 * (ci'.arity ^ 2 + ci'.Tbase)) * (ell + 1) ^ P.d_eval +
            (Q1 + 1) * (ci'.K * (1 + ci'.Tbase)) * (ell + 1) ^ P.d_eval := by ring
        omega
      have hdom := P.size_dom x
      dsimp only at hdom; unfold solverSize at hdom
      calc
        _ ≤ ((Q1 + 1) * (ci'.net.n + ci'.net.m * ci'.arity ^ 2 * (ci'.arity ^ 2 + ci'.Tbase) +
            ci'.K * (1 + ci'.Tbase) + 1) * (ell + 1) ^ P.d_eval) *
            ((ci'.Lnum + ci'.Lden - 1) / ci'.Lden) * (Nat.sqrt (ci'.net.U / ci'.net.eps) + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
        _ = (Q1 + 1) * ((ci'.net.n + ci'.net.m * ci'.arity ^ 2 * (ci'.arity ^ 2 + ci'.Tbase) +
            ci'.K * (1 + ci'.Tbase) + 1) * ((ci'.Lnum + ci'.Lden - 1) / ci'.Lden) *
            (Nat.sqrt (ci'.net.U / ci'.net.eps) + 1)) * (ell + 1) ^ P.d_eval := by ring
        _ ≤ (Q1 + 1) * (P.C_size * PublicInput.size x) * (ell + 1) ^ P.d_eval :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdom)
        _ = (Q1 + 1) * P.C_size * PublicInput.size x * (ell + 1) ^ P.d_eval := by ring
    have hr1_le : R1.plan.cost (ci'.toParsed Rpub, w, ci'.store, xs) ≤
        (C1 * (a + 18) * (4 * P.C_front + (Q1 + 1) * P.C_size + 2) * C_sm ^ e1 +
          C1 * 4000 * 2) * U := by
      refine hR1_cost.trans ?_
      have hfuel : w.fuel ≤ 4000 * (ell + 1) ^ 2 := by
        have hell_eq : w.ell = ell := by
          rw [hSV.ell_eq]; unfold BlockFlow.Gen.scaleBits; rw [Nat.ceil_natCast]
        rw [hSV.fuel_eq, hell_eq]
        nlinarith only
      have hsm_p : w.smallSum ^ e1 ≤ C_sm ^ e1 * (ell + 1) ^ e1 := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left hsm e1
      let dA := max P.d_front P.d_eval
      have hmid : P.copyStore.plan.cost ci'.store + P.measureStore.plan.cost ci'.store +
          (ci'.net.n + (ci'.inst.joinWith ci'.net.startFlow num).m * ci'.arity ^ 2 *
            (ci'.arity ^ 2 + T_q1) + (ci'.inst.joinWith ci'.net.startFlow num).K * (1 + T_q1) + 1) *
            ((ci'.Lnum + ci'.Lden - 1) / ci'.Lden) * (Nat.sqrt (ci'.net.U / ci'.net.eps) + 1) + 1 ≤
          (4 * P.C_front + (Q1 + 1) * P.C_size + 2) * PublicInput.size x * (ell + 1) ^ dA := by
        have ha : P.copyStore.plan.cost ci'.store + P.measureStore.plan.cost ci'.store ≤
            4 * P.C_front * PublicInput.size x * (ell + 1) ^ dA :=
          hcp_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos ell)
            (le_max_left P.d_front P.d_eval)))
        have hb : (ci'.net.n + (ci'.inst.joinWith ci'.net.startFlow num).m * ci'.arity ^ 2 *
              (ci'.arity ^ 2 + T_q1) + (ci'.inst.joinWith ci'.net.startFlow num).K * (1 + T_q1) + 1) *
              ((ci'.Lnum + ci'.Lden - 1) / ci'.Lden) * (Nat.sqrt (ci'.net.U / ci'.net.eps) + 1) ≤
            (Q1 + 1) * P.C_size * PublicInput.size x * (ell + 1) ^ dA :=
          hsol_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos ell)
            (le_max_right P.d_front P.d_eval)))
        have hc : 1 ≤ 2 * PublicInput.size x * (ell + 1) ^ dA := by
          have : 1 ≤ PublicInput.size x * (ell + 1) ^ dA :=
            Nat.mul_pos hS1 (Nat.one_le_pow _ _ (Nat.succ_pos ell))
          rw [Nat.mul_assoc]; omega
        have hdist : (4 * P.C_front + (Q1 + 1) * P.C_size + 2) * PublicInput.size x * (ell + 1) ^ dA =
            4 * P.C_front * PublicInput.size x * (ell + 1) ^ dA +
            (Q1 + 1) * P.C_size * PublicInput.size x * (ell + 1) ^ dA +
            2 * PublicInput.size x * (ell + 1) ^ dA := by ring
        omega
      have hdA_le : dA + e1 + 1 ≤ cfg.d_T1 := by
        rw [hcfg_T1.1]; exact le_max_left _ _
      have hpart1 : C1 * (w.reps + 1) *
          (P.copyStore.plan.cost ci'.store + P.measureStore.plan.cost ci'.store +
            (ci'.net.n + (ci'.inst.joinWith ci'.net.startFlow num).m * ci'.arity ^ 2 *
              (ci'.arity ^ 2 + T_q1) + (ci'.inst.joinWith ci'.net.startFlow num).K * (1 + T_q1) + 1) *
            ((ci'.Lnum + ci'.Lden - 1) / ci'.Lden) * (Nat.sqrt (ci'.net.U / ci'.net.eps) + 1) + 1) *
          w.smallSum ^ e1 ≤
          (C1 * (a + 18) * (4 * P.C_front + (Q1 + 1) * P.C_size + 2) * C_sm ^ e1) * U := by
        calc
          _ ≤ C1 * ((a + 18) * (ell + 1)) *
              ((4 * P.C_front + (Q1 + 1) * P.C_size + 2) * PublicInput.size x * (ell + 1) ^ dA) *
              (C_sm ^ e1 * (ell + 1) ^ e1) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hreps) hmid) hsm_p
          _ = (C1 * (a + 18) * (4 * P.C_front + (Q1 + 1) * P.C_size + 2) * C_sm ^ e1) *
              (PublicInput.size x * (ell + 1) ^ (dA + e1 + 1)) := by
            rw [pow_add, pow_add, pow_one]; ring
          _ ≤ (C1 * (a + 18) * (4 * P.C_front + (Q1 + 1) * P.C_size + 2) * C_sm ^ e1) * U :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hU_sz
              (Nat.pow_le_pow_right (Nat.succ_pos ell) hdA_le))
      have hpart2 : C1 * w.fuel * (xs.length + 1) ≤ (C1 * 4000 * 2) * U := by
        have h2 : 2 ≤ cfg.d_T1 := by rw [hcfg_T1.1]; omega
        have hx1 : xs.length + 1 ≤ 2 * (raw.length + xs.length + 1) := by omega
        calc
          C1 * w.fuel * (xs.length + 1)
              ≤ C1 * (4000 * (ell + 1) ^ 2) * (2 * (raw.length + xs.length + 1)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hfuel) hx1
          _ = (C1 * 4000 * 2) * ((raw.length + xs.length + 1) * (ell + 1) ^ 2) := by ring
          _ ≤ (C1 * 4000 * 2) * U :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos ell) h2))
      exact (Nat.add_le_add hpart1 hpart2).trans_eq (Nat.add_mul _ _ _).symm
    have hz1_len : (Code.encode (Value := ℕ) z1).length ≤ 25 * U := by
      dsimp only [z1]
      rw [← stage1Payload_eq_encode]
      unfold stage1Payload stage1PayloadLen
      rw [Coordinates.length_tabulate]
      have h1 : 18 + raw.length + xs.length ≤ 25 * (raw.length + xs.length + 1) := by omega
      calc
        18 + raw.length + xs.length ≤ 25 * (raw.length + xs.length + 1) := h1
        _ ≤ 25 * (raw.length + xs.length + 1) * (ell + 1) ^ cfg.d_T1 :=
          Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos ell))
        _ = 25 * U := by dsimp only [U]; ring
    have h4_le : 4 ≤ 25 * U := by
      have : 1 ≤ U := Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow _ _ (Nat.succ_pos ell))
      omega
    have hsum : 1 + P.frontRegion.plan.cost (raw, bits.eval x) + 1 +
        R1.plan.cost (ci'.toParsed Rpub, w, ci'.store, xs) +
        (Code.encode (Value := ℕ) z1).length + 1 + 1 ≤
        (2 * P.C_front + C1 * (a + 18) * (4 * P.C_front + (Q1 + 1) * P.C_size + 2) * C_sm ^ e1 +
          C1 * 4000 * 2 + 50) * U := by
      have hdist : (2 * P.C_front + C1 * (a + 18) * (4 * P.C_front + (Q1 + 1) * P.C_size + 2) * C_sm ^ e1 +
          C1 * 4000 * 2 + 50) * U =
          2 * P.C_front * U +
          (C1 * (a + 18) * (4 * P.C_front + (Q1 + 1) * P.C_size + 2) * C_sm ^ e1 +
            C1 * 4000 * 2) * U + 25 * U + 25 * U := by ring
      omega
    calc
      K1 * (1 + P.frontRegion.plan.cost (raw, bits.eval x) + 1 +
          R1.plan.cost (ci'.toParsed Rpub, w, ci'.store, xs) +
          (Code.encode (Value := ℕ) z1).length + 1 + 1)
          ≤ K1 * ((2 * P.C_front + C1 * (a + 18) * (4 * P.C_front + (Q1 + 1) * P.C_size + 2) * C_sm ^ e1 +
            C1 * 4000 * 2 + 50) * U) := Nat.mul_le_mul_left K1 hsum
      _ = (K1 * (2 * P.C_front + C1 * (a + 18) * (4 * P.C_front + (Q1 + 1) * P.C_size + 2) * C_sm ^ e1 +
            C1 * 4000 * 2 + 50)) * U := by ring
      _ ≤ cfg.C_T1 * U := Nat.mul_le_mul_right U (by dsimp only [Q1]; rw [hcfg_T1.2]; omega)
      _ = T1 := by dsimp only [T1, StageCfg.T1, U]; ring
  -- Prove Stage 1 accepting output has all encoded words `≤ outCap Rpub`
  have hdec2 : (Loop.output P.evaluator (compiledRefine P.evaluator setupBuild)
      (wideStartup (ci'.toParsed Rpub, w, ci'.store, xs))).1 = 2 := by
    by_contra hne
    rw [if_neg hne] at hout1_fl
    norm_num at hout1_fl
  have hprice0 : Coordinates.read (f1 (ci'.toParsed Rpub, w, ci'.store, xs)).2.2.2.1 0 = (0, 0) := by
    obtain ⟨base, static, params, cfg0, c0, hws, _, _, _, hcol_s, _, _, _, _, _, _, hsn, _⟩ :=
      wideStartup_spec P.evaluator ci' hm Rpub (P.R_two x) (P.R_dims x) (P.R_curv x)
        (coreWithW₀_implements P x) a A_setup C_w w hSV xs num hcol
    have hIn_pos : 0 < (ci'.inst.joinWith ci'.net.startFlow num).n :=
      Fin.pos ((ci'.inst.joinWith ci'.net.startFlow num).G.tail ⟨0, hm⟩)
    have hcol_eq : (wideStartup (ci'.toParsed Rpub, w, ci'.store, xs)).2.2.2.2.1.2.1.2.2.2.2.2.2.2.2.1 =
        List.range (ci'.inst.joinWith ci'.net.startFlow num).n := by
      rw [hws]; exact hcol_s
    have hcol0 : Coordinates.read
        (wideStartup (ci'.toParsed Rpub, w, ci'.store, xs)).2.2.2.2.1.2.1.2.2.2.2.2.2.2.2.1 0 = 0 := by
      rw [hcol_eq, Coordinates.read, List.getElem?_range hIn_pos]; rfl
    have hlen0 : 0 <
        (wideStartup (ci'.toParsed Rpub, w, ci'.store, xs)).2.2.2.2.1.2.1.2.2.2.2.2.2.2.2.1.length := by
      rw [hcol_eq, List.length_range]; exact hIn_pos
    have hp := loop_accepting_price_zero P.evaluator setupBuild
      (wideStartup (ci'.toParsed Rpub, w, ci'.store, xs)) hcol0 hlen0 hdec2
    change Coordinates.read ((if (Loop.output P.evaluator (compiledRefine P.evaluator setupBuild)
      (wideStartup (ci'.toParsed Rpub, w, ci'.store, xs))).1 = 2 then
      (1, (Loop.output P.evaluator (compiledRefine P.evaluator setupBuild)
        (wideStartup (ci'.toParsed Rpub, w, ci'.store, xs))).2.1)
      else (0, emptyReply)).2.2.2.1) 0 = (0, 0)
    rw [if_pos hdec2]
    exact hp
  have hy_eq : (f1 (ci'.toParsed Rpub, w, ci'.store, xs)).2 =
      (Exit.exitRun P.evaluator (ci'.store, x1)).2 := hx1_eq
  have hprice0' : Coordinates.read (Exit.exitRun P.evaluator (ci'.store, x1)).2.2.2.1 0 = (0, 0) := by
    rwa [hy_eq] at hprice0
  have hexit1_fl' : Exit.flag (Exit.exitRun P.evaluator (ci'.store, x1)).2 = 1 := by
    rwa [← hy_eq]
  obtain ⟨hfl_len1, hpr_len1, hmu1, hfl_b1, hpr_b1⟩ :=
    stage1_accepting_bounds P.evaluator ci' hm Rpub (P.R_two x) (P.R_dims x) (P.R_curv x)
      (coreWithW₀_implements P x) a A_setup C_w w hSV x1 hexit1_fl' hstat1 hpar1 hcol1 hprice0'
  have hcap1 : ∀ v ∈ Code.encode (Value := ℕ) (f1 (ci'.toParsed Rpub, w, ci'.store, xs)),
      v ≤ outCap Rpub := by
    intro v hv
    rw [code_stage1] at hv
    unfold s1Packet at hv
    have hR_le : Rpub ≤ outCap Rpub := rpub_le_outCap Rpub
    have h2_le : 2 ≤ outCap Rpub := two_le_outCap Rpub
    have hRdims : ci'.net.n + ci'.net.m + ci'.K + 2 * ci'.net.U ≤ Rpub := P.R_dims x
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with ((((hv1 | hfl) | rfl) | hpr) | rfl)
    · rcases hv1 with rfl | rfl | rfl
      · exact hout1_fl.le.trans (by omega)
      · exact hexit1_fl.le.trans (by omega)
      · rw [hy_eq, hfl_len1]; omega
    · obtain ⟨p, hp, hvp⟩ := List.mem_flatMap.mp hfl
      rw [hy_eq] at hp
      have hb := hfl_b1 p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hvp
      rcases hvp with rfl | rfl <;> [exact hb.1; exact hb.2]
    · rw [hy_eq]; omega
    · obtain ⟨p, hp, hvp⟩ := List.mem_flatMap.mp hpr
      rw [hy_eq] at hp
      have hb := hpr_b1 p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hvp
      rcases hvp with rfl | rfl <;> [exact hb.1; exact hb.2]
    · rw [hy_eq]; exact hmu1
  -- Replay Stage 1 wide VM via `replay_wide_exact` + `readStage1_tape`!
  have hk1_le : k1 ≤ T1 := by omega
  have hM1_le : maxMem1 ≤ T1 := by omega
  have hN1_le : maxTape1 ≤ T1 := by omega
  have hroom1_le : 3 + 3 * ((Code.encode (Value := ℕ) z1).length +
      (Code.encode (Value := ℕ) (f1 (ci'.toParsed Rpub, w, ci'.store, xs))).length) ≤ T1 :=
    hroom1.trans hN1_le
  obtain ⟨hbank1, hfit1⟩ := replay_wide_exact L1 T1 hrun1 hW1_pos hW1_le hk1_le hM1_le hN1_le hinit1
  have hval1 : ∀ v ∈ Code.encode (Value := ℕ) (f1 (ci'.toParsed Rpub, w, ci'.store, xs)),
      v < 2 ^ L1 := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    have heq := hpost1 j hj
    rw [← heq, ← VM.read_tape T1 stf (by omega)]
    exact hfit1 _
  have hsim1 : stage1SimFn cfg ((L1, T1, outCap Rpub), pkt, raw, xs) =
      f1 (ci'.toParsed Rpub, w, ci'.store, xs) := by
    rw [stage1Sim_eq, hcfg_p1]
    exact readStage1_tape hbank1 _ hroom1_le hval1 (fun j hj => VM.read_tape T1 stf hj) hpost1 hcap1
  dsimp only
  rw [hsim1]
  have hidem := wideCheckPrep_idempotent P.evaluator ci' hm Rpub (P.R_two x) (P.R_dims x)
    (P.R_curv x) (coreWithW₀_implements P x) a A_setup C_w w hSV x1 hexit1_fl'
    hstat1 hpar1 hcol1
  refine ⟨hout1_fl, ?_, ?_, ?_⟩
  · rw [hy_eq]; exact hfl_len1
  · rw [hy_eq]; exact hpr_len1
  · rw [hy_eq]; exact hidem.1

private theorem inner_bounds_and_accepts {α : Type} [PublicInput α] {Store : Type}
    [Layout Store] [Code Store ℕ] [Loader Store] [Layout.MetricBound Store]
    [ClonePlan Store] [RawMetricPlan.Measure Store]
    (P : CoreProvider α Store) (bits : Budget) (cfg : StageCfg)
    (a A_setup C_w : ℕ)
    (hbits_ge_minTape : ∀ x : α, P.minTape x ≤ bits.eval x)
    (hSV_all : ∀ (x : α), 1 ≤ (P.core x).net.m →
      SeedsValid a A_setup C_w (PublicInput.R x) (coreWithW₀ P x).κ (coreWithW₀ P x).W₀
        (materializeSeeds (cfg.pkt (Nat.clog 2 (PublicInput.R x)))))
    (hStage2_exact : ∀ (x : α) (hm : 1 ≤ (P.core x).net.m) (fl pr : List Parts),
      fl.length = (P.core x).net.m → pr.length ≤ (P.core x).net.n →
      (∀ p ∈ fl, p.1 ≤ outCap (PublicInput.R x) ∧ p.2 ≤ outCap (PublicInput.R x)) →
      (∀ p ∈ pr, p.1 ≤ outCap (PublicInput.R x) ∧ p.2 ≤ outCap (PublicInput.R x)) →
      let Rpub := PublicInput.R x
      let ell := Nat.clog 2 Rpub
      let raw := Code.encode (Value := ℕ) (PublicInput.encode x)
      let w := materializeSeeds (cfg.pkt ell)
      let L2 := cfg.L2 ell
      let T2 := cfg.T2 raw.length (bits.eval x) ell
      let y2 := replyToOutput (Exit.exitRun P.evaluator
        (wideCheckPrep ((P.core x).toParsed Rpub, w, (P.core x).store, fl, pr))).2
      let out2 := readStage2 (L2, (Code.encode (Value := ℕ) (w, raw, bits.eval x, fl, pr)).length,
        outCap Rpub, simulate (VM.frame T2 0 0 L2 T2 (VM.table (MachineKit.Portable.flat cfg.p2))
          (seed L2 T2 (Code.encode (Value := ℕ) (w, raw, bits.eval x, fl, pr)))))
      out2.1 = min (outCap Rpub) y2.1 ∧
      ((∀ v ∈ Code.encode (Value := ℕ) y2, v ≤ outCap Rpub) → out2 = y2))
    (t : Trial α bits.eval) :
    let raw := Code.encode (Value := ℕ) (PublicInput.encode t.input)
    let xs := (List.ofFn t.bits).map Fin.val
    let yIn := runInnerFn P.front cfg (raw, xs)
    (yIn.1 = 0 ∨ yIn.1 = 1) ∧
    yIn.2.2.1.length ≤ (P.core t.input).net.m ∧
    yIn.2.2.2.length ≤ (P.core t.input).net.n ∧
    (yIn.1 = 1 → AcceptsDual (P.core t.input).inst (P.core t.input).net.ε
      (P.core t.input).net.δ yIn) := by
  intro raw xs yIn
  let x := t.input
  have hxs_len : xs.length = bits.eval x := by simp [xs]; rfl
  have hfeq : P.front (raw, xs.length) =
      ((P.core x).toParsed (PublicInput.R x), (P.core x).store) := by
    rw [hxs_len]; exact P.front_eq x (bits.eval x) (hbits_ge_minTape x)
  dsimp only [yIn]
  unfold runInnerFn
  rw [hfeq]
  dsimp only
  have hn : ((P.core x).toParsed (PublicInput.R x)).n = (P.core x).net.n := rfl
  have hm : ((P.core x).toParsed (PublicInput.R x)).m = (P.core x).net.m := rfl
  have hR : ((P.core x).toParsed (PublicInput.R x)).Rpub = PublicInput.R x := rfl
  rw [hn, hm, hR]
  by_cases hm0 : (P.core x).net.m = 0
  · rw [if_pos hm0]
    refine ⟨Or.inr rfl, by simp [emptyEdgeOutput], by simp [emptyEdgeOutput]; exact le_rfl,
      fun _ => emptyEdge_accepts (P.core x) hm0⟩
  · rw [if_neg hm0]
    have hm1 : 1 ≤ (P.core x).net.m := Nat.pos_of_ne_zero hm0
    unfold runPosFn
    dsimp only [StageCfg.schedule]
    let ell := Nat.clog 2 (PublicInput.R x)
    let pkt := cfg.pkt ell
    let w := materializeSeeds pkt
    generalize hout1_def : stage1SimFn cfg
      ((cfg.L1 ell, cfg.T1 raw.length xs.length ell, outCap (PublicInput.R x)), pkt, raw, xs) = out1
    by_cases hguard : out1.1 = 1 ∧ out1.2.2.1.length = (P.core x).net.m ∧
        out1.2.2.2.1.length ≤ (P.core x).net.n
    · rw [if_pos hguard]
      rw [stage2Sim_eq]
      dsimp only
      have hent : (∀ p ∈ out1.2.2.1, p.1 ≤ outCap (PublicInput.R x) ∧ p.2 ≤ outCap (PublicInput.R x)) ∧
          (∀ p ∈ out1.2.2.2.1, p.1 ≤ outCap (PublicInput.R x) ∧ p.2 ≤ outCap (PublicInput.R x)) := by
        rw [← hout1_def, stage1Sim_eq]; exact readStage1_entries_le _
      have hS2 := hStage2_exact x hm1 out1.2.2.1 out1.2.2.2.1 hguard.2.1 hguard.2.2 hent.1 hent.2
      dsimp only at hS2
      rw [hxs_len]
      generalize hout2_def : readStage2 (cfg.L2 ell,
        (Code.encode (Value := ℕ) (w, raw, bits.eval x, out1.2.2.1, out1.2.2.2.1)).length,
        outCap (PublicInput.R x),
        simulate (VM.frame (cfg.T2 raw.length (bits.eval x) ell) 0 0 (cfg.L2 ell)
          (cfg.T2 raw.length (bits.eval x) ell)
          (VM.table (MachineKit.Portable.flat cfg.p2))
          (seed (cfg.L2 ell) (cfg.T2 raw.length (bits.eval x) ell)
            (Code.encode (Value := ℕ) (w, raw, bits.eval x, out1.2.2.1, out1.2.2.2.1))))) = out2
      rw [hout2_def] at hS2
      let y2 := replyToOutput (Exit.exitRun P.evaluator
        (wideCheckPrep ((P.core x).toParsed (PublicInput.R x), w, (P.core x).store,
          out1.2.2.1, out1.2.2.2.1))).2
      unfold normOutput
      by_cases hfl2 : out2.1 = 1
      · rw [if_pos hfl2]
        have hc2 : 2 ≤ outCap (PublicInput.R x) := two_le_outCap (PublicInput.R x)
        have hy2_fl1 : y2.1 = 1 := by
          have h1 : out2.1 = min (outCap (PublicInput.R x)) y2.1 := hS2.1
          rw [hfl2] at h1; omega
        have hexit2_fl1 : (Exit.exitRun P.evaluator
            (wideCheckPrep ((P.core x).toParsed (PublicInput.R x), w,
              (P.core x).store, out1.2.2.1, out1.2.2.2.1))).2.1 = 1 := by
          by_contra hne
          dsimp only [y2, replyToOutput] at hy2_fl1
          rw [if_neg hne] at hy2_fl1
          norm_num at hy2_fl1
        have hSV := hSV_all x hm1
        obtain ⟨hfl_len2, hpr_len2, hmu2, hfl_b2, hpr_b2⟩ :=
          stage2_accepting_bounds P.evaluator (coreWithW₀ P x) hm1 (PublicInput.R x)
            (P.R_two x) (P.R_dims x) (P.R_curv x) (coreWithW₀_implements P x)
            a A_setup C_w w hSV out1.2.2.1 out1.2.2.2.1 hexit2_fl1
        have hfl_len2' : (Exit.exitRun P.evaluator (wideCheckPrep ((P.core x).toParsed (PublicInput.R x), w,
            (P.core x).store, out1.2.2.1, out1.2.2.2.1))).2.2.1.length = (P.core x).net.m := hfl_len2
        have hpr_len2' : (Exit.exitRun P.evaluator (wideCheckPrep ((P.core x).toParsed (PublicInput.R x), w,
            (P.core x).store, out1.2.2.1, out1.2.2.2.1))).2.2.2.1.length = (P.core x).net.n := hpr_len2
        have hcap2 : ∀ v ∈ Code.encode (Value := ℕ) y2, v ≤ outCap (PublicInput.R x) := by
          intro v hv
          rw [code_stage2] at hv; unfold s2Packet at hv
          have hR_le : PublicInput.R x ≤ outCap (PublicInput.R x) := rpub_le_outCap (PublicInput.R x)
          have hRdims := P.R_dims x
          have hy2_def : y2 = (1,
              (Exit.exitRun P.evaluator (wideCheckPrep ((P.core x).toParsed (PublicInput.R x), w,
                (P.core x).store, out1.2.2.1, out1.2.2.2.1))).2.2.2.2,
              (Exit.exitRun P.evaluator (wideCheckPrep ((P.core x).toParsed (PublicInput.R x), w,
                (P.core x).store, out1.2.2.1, out1.2.2.2.1))).2.2.1,
              (Exit.exitRun P.evaluator (wideCheckPrep ((P.core x).toParsed (PublicInput.R x), w,
                (P.core x).store, out1.2.2.1, out1.2.2.2.1))).2.2.2.1) := by
            dsimp only [y2, replyToOutput]; rw [if_pos hexit2_fl1]
          rw [hy2_def] at hv
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with ((((hv1 | hfl) | rfl) | hpr))
          · rcases hv1 with rfl | rfl | rfl
            · omega
            · exact hmu2
            · rw [hfl_len2']; omega
          · obtain ⟨p, hp, hvp⟩ := List.mem_flatMap.mp hfl
            have hb := hfl_b2 p hp
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hvp
            rcases hvp with rfl | rfl <;> [exact hb.1; exact hb.2]
          · rw [hpr_len2']; omega
          · obtain ⟨p, hp, hvp⟩ := List.mem_flatMap.mp hpr
            have hb := hpr_b2 p hp
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hvp
            rcases hvp with rfl | rfl <;> [exact hb.1; exact hb.2]
        have hout2_eq : out2 = y2 := hS2.2 hcap2
        rw [hout2_eq]
        have hy2_fl : y2.2.2.1.length = (P.core x).net.m := by
          dsimp only [y2, replyToOutput]; rw [if_pos hexit2_fl1]; exact hfl_len2'
        have hy2_pr : y2.2.2.2.length = (P.core x).net.n := by
          dsimp only [y2, replyToOutput]; rw [if_pos hexit2_fl1]; exact hpr_len2'
        refine ⟨Or.inr hy2_fl1, hy2_fl.le, hy2_pr.le, fun _ => ?_⟩
        exact stage2_sound P.evaluator (coreWithW₀ P x) hm1 (PublicInput.R x)
          (P.R_two x) (P.R_dims x) (P.R_curv x) (coreWithW₀_implements P x)
          a A_setup C_w w hSV out1.2.2.1 out1.2.2.2.1 hexit2_fl1
      · rw [if_neg hfl2]
        exact ⟨Or.inl rfl, by simp, by simp, fun h => by norm_num at h⟩
    · rw [if_neg hguard]
      exact ⟨Or.inl rfl, by simp, by simp, fun h => by norm_num at h⟩

/-! ## 5. Factored startup & halting bounds for `coreWitnessPost_aux` -/

private theorem pos_setup_bounds {α : Type} [PublicInput α] {Store : Type}
    [Layout Store] [Code Store ℕ] [Loader Store] [Layout.MetricBound Store]
    [ClonePlan Store] [RawMetricPlan.Measure Store]
    (P : CoreProvider α Store) (bits : Budget)
    (a A_setup C_w C_sm D_base d_base C_in1 C1 e1 D_cap d_cap e_cap : ℕ)
    (he_cap : e_cap = e1 + 2)
    (hD_cap : D_base ≤ D_cap ∧ C_in1 + C1 + e1 + 20 ≤ D_cap)
    (hd_cap : d_base ≤ d_cap ∧ 2 ≤ d_cap)
    (hSeed : ∀ (D_cap d_cap e_cap : ℕ) (Rpub : ℕ) (_ : 2 ≤ Rpub)
      (κ : ℝ) (_ : κ ≤ (2 : ℝ) ^ (P.C_κ * (Nat.clog 2 Rpub + 2))),
      let ell := Nat.clog 2 Rpub
      let pkt := seedPacket a A_setup C_w P.C_κ P.C_W₀ D_cap d_cap e_cap ell
      let w := materializeSeeds pkt
      SeedsValid a A_setup C_w Rpub κ (P.C_W₀ * (ell + 1)) w ∧
      w.smallSum ≤ C_sm * (ell + 1) ∧
      pkt.2.2.1 ≤ e_cap * (3 * D_base + D_cap + 500) * (ell + 1) ^ (Nat.max d_base d_cap) ∧
      w.baseScale ≤ 2 ^ (2 * pkt.2.2.2.1 + pkt.2.1.2.1 + pkt.2.1.2.2 + pkt.2.2.2.2 +
        D_base * (ell + 1) ^ d_base) ∧
      (1 ≤ e_cap → D_base ≤ D_cap → d_base ≤ d_cap → w.baseScale ≤ 2 ^ (pkt.2.2.1 / e_cap)))
    (hC_in1 : ∀ (x : α) (_ : 1 ≤ (P.core x).net.m) (xs : List ℕ),
      xs.length = bits.eval x → (∀ b ∈ xs, b < 2) →
      inputMetric ((P.core x).toParsed (PublicInput.R x), (P.core x).store, xs) ≤
        2 ^ (C_in1 * (Nat.clog 2 (PublicInput.R x) + 1)))
    (x : α) (hm : 1 ≤ (P.core x).net.m) :
    let ci' := coreWithW₀ P x
    let Rpub := PublicInput.R x
    let ell := Nat.clog 2 Rpub
    let pkt := seedPacket a A_setup C_w P.C_κ P.C_W₀ D_cap d_cap e_cap ell
    let w := materializeSeeds pkt
    SeedsValid a A_setup C_w Rpub ci'.κ ci'.W₀ w ∧
    w.smallSum ≤ C_sm * (ell + 1) ∧
    pkt.2.2.1 ≤ e_cap * (3 * D_base + D_cap + 500) * (ell + 1) ^ (Nat.max d_base d_cap) ∧
    w.baseScale ≤ 2 ^ pkt.2.2.1 ∧
    (∀ (xs : List ℕ), xs.length = bits.eval x → (∀ b ∈ xs, b < 2) →
      C1 * (inputMetric (ci'.toParsed Rpub, ci'.store, xs) + w.baseScale) ^ e1 ≤ w.metricCap) := by
  intro ci' Rpub ell pkt w
  obtain ⟨_, _, _, _, hκ⟩ := scale_pow_bounds P x
  obtain ⟨hSV, hsm, hce, _, hbase_div⟩ := hSeed D_cap d_cap e_cap Rpub (P.R_two x) ci'.κ hκ
  have he1 : 1 ≤ e_cap := by omega
  have hbd : w.baseScale ≤ 2 ^ (pkt.2.2.1 / e_cap) := hbase_div he1 hD_cap.1 hd_cap.1
  have hbw : w.baseScale ≤ 2 ^ pkt.2.2.1 :=
    hbd.trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _))
  have hmcap : w.metricCap = 2 ^ pkt.2.2.1 := materializeSeeds_metricCap pkt
  refine ⟨hSV, hsm, hce, hbw, fun xs hlen hbits => ?_⟩
  have hMin : inputMetric (ci'.toParsed Rpub, ci'.store, xs) ≤ 2 ^ (C_in1 * (ell + 1)) :=
    hC_in1 x hm xs hlen hbits
  obtain ⟨rest, hcap_eq⟩ := seedPacket_capExp_exists a A_setup C_w P.C_κ P.C_W₀ D_cap d_cap e_cap ell
  have hdiv_ge : C_in1 * (ell + 1) + C1 + e1 + 20 ≤ pkt.2.2.1 / e_cap := by
    rw [hcap_eq, Nat.mul_div_cancel_left _ he1]
    have hd1 : ell + 1 ≤ (ell + 1) ^ d_cap := le_self_pow₀ (Nat.succ_pos _) (by omega)
    have hD : (C_in1 + C1 + e1 + 20) * (ell + 1) ≤ D_cap * (ell + 1) ^ d_cap :=
      Nat.mul_le_mul hD_cap.2 hd1
    have hdist : (C_in1 + C1 + e1 + 20) * (ell + 1) =
        C_in1 * (ell + 1) + (C1 + e1 + 20) * (ell + 1) := by ring
    have h1 : C1 + e1 + 20 ≤ (C1 + e1 + 20) * (ell + 1) :=
      Nat.le_mul_of_pos_right _ (by omega : 0 < ell + 1)
    omega
  set E := pkt.2.2.1 / e_cap
  have hMin_le : inputMetric (ci'.toParsed Rpub, ci'.store, xs) ≤ 2 ^ E :=
    hMin.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hsum : inputMetric (ci'.toParsed Rpub, ci'.store, xs) + w.baseScale ≤ 2 ^ (E + 1) := by
    rw [pow_succ]; omega
  have hC1pow : C1 ≤ 2 ^ C1 := Nat.lt_two_pow_self.le
  have hmul_div : e_cap * E = pkt.2.2.1 := by
    dsimp only [E]; rw [hcap_eq, Nat.mul_div_cancel_left _ he1]
  rw [hmcap]
  calc
    C1 * (inputMetric (ci'.toParsed Rpub, ci'.store, xs) + w.baseScale) ^ e1
        ≤ 2 ^ C1 * (2 ^ (E + 1)) ^ e1 := Nat.mul_le_mul hC1pow (Nat.pow_le_pow_left hsum e1)
    _ = 2 ^ (C1 + (E + 1) * e1) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ pkt.2.2.1 := by
      apply Nat.pow_le_pow_right (by decide)
      rw [← hmul_div]
      have hdist : e_cap * E = e1 * E + 2 * E := by rw [he_cap]; ring
      have hdist2 : (E + 1) * e1 = e1 * E + e1 := by ring
      omega

private theorem witness_halts_bound {α : Type} [PublicInput α] {Store : Type}
    [Layout Store] [Code Store ℕ] [Loader Store] [Layout.MetricBound Store]
    [ClonePlan Store] [RawMetricPlan.Measure Store]
    (P : CoreProvider α Store) (bits : Budget) (cfg : StageCfg)
    {post : List ℕ × Output → Output}
    (postRegion : VerifiedRegion post)
    (C_post d_post C_rx d_rx C_run C_ld d_time C_time : ℕ)
    (R_run : VerifiedRegion (runRawPostFn P.front cfg post))
    (hbits_ge_minTape : ∀ x : α, P.minTape x ≤ bits.eval x)
    (hrx_le : ∀ (x : α),
      (Code.encode (Value := ℕ) (PublicInput.encode x)).length + bits.eval x + 1 ≤
        C_rx * PublicInput.size x * logScale x ^ d_rx)
    (hpost_cost : ∀ (x : α) (y : Output),
      postRegion.plan.cost (Code.encode (Value := ℕ) (PublicInput.encode x), y) ≤
        C_post * (PublicInput.size x + y.2.2.1.length + y.2.2.2.length + 1) *
          (logScale x) ^ d_post)
    (hR_run : ∀ z : List ℕ × List ℕ,
      let p := (P.front (z.1, z.2.length)).1
      R_run.plan.cost z ≤
        P.frontRegion.plan.cost (z.1, z.2.length) +
        postRegion.plan.cost (z.1, runInnerFn P.front cfg z) +
        C_run * (z.1.length + p.n + 1) +
        if p.m = 0 then 0 else
          C_run * ((cfg.L1 (Nat.clog 2 p.Rpub) + 1) ^ 2 *
              (cfg.T1 z.1.length z.2.length (Nat.clog 2 p.Rpub) + 1) +
            (cfg.L2 (Nat.clog 2 p.Rpub) + 1) ^ 2 *
              (cfg.T2 z.1.length z.2.length (Nat.clog 2 p.Rpub) + 1) +
            z.1.length + z.2.length + p.n + p.m + Nat.clog 2 p.Rpub + p.Rpub.log2 + 1))
    (hd_front : P.d_front ≤ d_time)
    (hd_post : d_post ≤ d_time)
    (hd_rx : d_rx ≤ d_time)
    (hd_1 : 2 * cfg.d_L1 + (d_rx + cfg.d_T1) ≤ d_time)
    (hd_2 : 2 * cfg.d_L2 + (d_rx + cfg.d_T2) ≤ d_time)
    (hd_pos : 1 ≤ d_time)
    (hC_time : C_ld * (C_rx + 2 * P.C_front + C_post * (2 * P.C_size + 2) +
      C_run * (2 * P.C_front + P.C_size + 2) +
      C_run * ((cfg.C_L1 + 1) ^ 2 * (cfg.C_T1 * C_rx + 1) +
        (cfg.C_L2 + 1) ^ 2 * (cfg.C_T2 * C_rx + 1) + C_rx + P.C_size + 10) + 10) ≤ C_time)
    (t : Trial α bits.eval)
    (hfl_b : (runInnerFn P.front cfg (Code.encode (Value := ℕ) (PublicInput.encode t.input),
      (List.ofFn t.bits).map Fin.val)).2.2.1.length ≤ (P.core t.input).net.m)
    (hpr_b : (runInnerFn P.front cfg (Code.encode (Value := ℕ) (PublicInput.encode t.input),
      (List.ofFn t.bits).map Fin.val)).2.2.2.length ≤ (P.core t.input).net.n) :
    C_ld * ((Code.encode (Value := ℕ) (PublicInput.encode t.input)).length +
      ((List.ofFn t.bits).map Fin.val).length +
      R_run.plan.cost (Code.encode (Value := ℕ) (PublicInput.encode t.input),
        (List.ofFn t.bits).map Fin.val) + 1) ≤
      (⟨C_time, d_time⟩ : Budget).eval t.input := by
  let x := t.input
  let raw := Code.encode (Value := ℕ) (PublicInput.encode x)
  let xs := (List.ofFn t.bits).map Fin.val
  have hxs_len : xs.length = bits.eval x := by simp [xs]; rfl
  have hfeq : P.front (raw, xs.length) =
      ((P.core x).toParsed (PublicInput.R x), (P.core x).store) := by
    rw [hxs_len]; exact P.front_eq x (bits.eval x) (hbits_ge_minTape x)
  obtain ⟨_, hS1, hlin_sz, _, _, _⟩ := core_size_bounds P x
  let v := logScale x
  have hv1 : 1 ≤ v := by dsimp only [v]; unfold logScale; omega
  let S := PublicInput.size x
  let M := S * v ^ d_time
  have hS1' : 1 ≤ S := hS1
  have hlin_sz' : (P.core x).net.n + (P.core x).net.m + (P.core x).K + 1 ≤ P.C_size * S := hlin_sz
  have hfl_b' : (runInnerFn P.front cfg (raw, xs)).2.2.1.length ≤ (P.core x).net.m := hfl_b
  have hpr_b' : (runInnerFn P.front cfg (raw, xs)).2.2.2.length ≤ (P.core x).net.n := hpr_b
  have hM1 : 1 ≤ M := Nat.mul_pos hS1' (Nat.one_le_pow _ _ hv1)
  have hrx : raw.length + xs.length + 1 ≤ C_rx * M := by
    rw [hxs_len]
    calc
      raw.length + bits.eval x + 1 ≤ C_rx * S * v ^ d_rx := hrx_le x
      _ ≤ C_rx * S * v ^ d_time := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hv1 hd_rx)
      _ = C_rx * M := by dsimp only [M]; ring
  have hfc : P.frontRegion.plan.cost (raw, xs.length) ≤ 2 * P.C_front * M := by
    refine (P.front_cost x xs.length).trans ?_
    have hs : S + 1 ≤ 2 * S := by omega
    have hp : v ^ P.d_front ≤ v ^ d_time := Nat.pow_le_pow_right hv1 hd_front
    calc
      P.C_front * (S + 1) * v ^ P.d_front ≤ P.C_front * (2 * S) * v ^ d_time :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) hp
      _ = 2 * P.C_front * M := by dsimp only [M]; ring
  have hpc : postRegion.plan.cost (raw, runInnerFn P.front cfg (raw, xs)) ≤
      C_post * (2 * P.C_size + 2) * M := by
    refine (hpost_cost x _).trans ?_
    have hs : S + (runInnerFn P.front cfg (raw, xs)).2.2.1.length +
        (runInnerFn P.front cfg (raw, xs)).2.2.2.length + 1 ≤ (2 * P.C_size + 2) * S := by
      have hdist : (2 * P.C_size + 2) * S = 2 * (P.C_size * S) + 2 * S := by ring
      omega
    have hp : v ^ d_post ≤ v ^ d_time := Nat.pow_le_pow_right hv1 hd_post
    calc
      C_post * _ * v ^ d_post ≤ C_post * ((2 * P.C_size + 2) * S) * v ^ d_time :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) hp
      _ = C_post * (2 * P.C_size + 2) * M := by dsimp only [M]; ring
  have hrc := hR_run (raw, xs)
  dsimp only at hrc
  rw [hfeq] at hrc
  dsimp only at hrc
  have hrc_n : ((P.core x).toParsed (PublicInput.R x)).n = (P.core x).net.n := rfl
  have hrc_m : ((P.core x).toParsed (PublicInput.R x)).m = (P.core x).net.m := rfl
  have hrc_R : ((P.core x).toParsed (PublicInput.R x)).Rpub = PublicInput.R x := rfl
  rw [hrc_n, hrc_m, hrc_R] at hrc
  have hraw_n : C_run * (raw.length + (P.core x).net.n + 1) ≤
      C_run * (2 * P.C_front + P.C_size + 2) * M := by
    have h1 : raw.length ≤ 2 * P.C_front * M := by
      refine (P.encode_len x).trans ?_
      have hs : S + 1 ≤ 2 * S := by omega
      have hp : v ^ P.d_front ≤ v ^ d_time := Nat.pow_le_pow_right hv1 hd_front
      calc
        P.C_front * (S + 1) * v ^ P.d_front ≤ P.C_front * (2 * S) * v ^ d_time :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) hp
        _ = 2 * P.C_front * M := by dsimp only [M]; ring
    have h2 : (P.core x).net.n + 1 ≤ P.C_size * M :=
      (show (P.core x).net.n + 1 ≤ P.C_size * S by omega).trans
        (Nat.mul_le_mul_left P.C_size (Nat.le_mul_of_pos_right S (Nat.one_le_pow _ _ hv1)))
    have hdist : C_run * (2 * P.C_front + P.C_size + 2) * M =
        C_run * (2 * P.C_front * M + P.C_size * M + 2 * M) := by ring
    rw [hdist]
    exact Nat.mul_le_mul_left C_run (by omega)
  have hpos_branch : (if (P.core x).net.m = 0 then 0 else
      C_run * ((cfg.L1 (Nat.clog 2 (PublicInput.R x)) + 1) ^ 2 *
          (cfg.T1 raw.length xs.length (Nat.clog 2 (PublicInput.R x)) + 1) +
        (cfg.L2 (Nat.clog 2 (PublicInput.R x)) + 1) ^ 2 *
          (cfg.T2 raw.length xs.length (Nat.clog 2 (PublicInput.R x)) + 1) +
        raw.length + xs.length + (P.core x).net.n + (P.core x).net.m +
        Nat.clog 2 (PublicInput.R x) + (PublicInput.R x).log2 + 1)) ≤
      C_run * ((cfg.C_L1 + 1) ^ 2 * (cfg.C_T1 * C_rx + 1) +
        (cfg.C_L2 + 1) ^ 2 * (cfg.C_T2 * C_rx + 1) + C_rx + P.C_size + 10) * M := by
    split_ifs
    · exact Nat.zero_le _
    · let ell := Nat.clog 2 (PublicInput.R x)
      have hL1_le : cfg.L1 ell + 1 ≤ (cfg.C_L1 + 1) * v ^ cfg.d_L1 := by
        change cfg.C_L1 * v ^ cfg.d_L1 + 1 ≤ (cfg.C_L1 + 1) * v ^ cfg.d_L1
        have : 1 ≤ v ^ cfg.d_L1 := Nat.one_le_pow _ _ hv1
        have : (cfg.C_L1 + 1) * v ^ cfg.d_L1 = cfg.C_L1 * v ^ cfg.d_L1 + v ^ cfg.d_L1 := by ring
        omega
      have hL2_le : cfg.L2 ell + 1 ≤ (cfg.C_L2 + 1) * v ^ cfg.d_L2 := by
        change cfg.C_L2 * v ^ cfg.d_L2 + 1 ≤ (cfg.C_L2 + 1) * v ^ cfg.d_L2
        have : 1 ≤ v ^ cfg.d_L2 := Nat.one_le_pow _ _ hv1
        have : (cfg.C_L2 + 1) * v ^ cfg.d_L2 = cfg.C_L2 * v ^ cfg.d_L2 + v ^ cfg.d_L2 := by ring
        omega
      have hT1_le : cfg.T1 raw.length xs.length ell + 1 ≤
          (cfg.C_T1 * C_rx + 1) * S * v ^ (d_rx + cfg.d_T1) := by
        change cfg.C_T1 * (raw.length + xs.length + 1) * v ^ cfg.d_T1 + 1 ≤ _
        rw [hxs_len]
        have h1 : raw.length + bits.eval x + 1 ≤ C_rx * S * v ^ d_rx := hrx_le x
        have h2 : 1 ≤ S * v ^ (d_rx + cfg.d_T1) := Nat.mul_pos hS1' (Nat.one_le_pow _ _ hv1)
        calc
          cfg.C_T1 * (raw.length + bits.eval x + 1) * v ^ cfg.d_T1 + 1
              ≤ cfg.C_T1 * (C_rx * S * v ^ d_rx) * v ^ cfg.d_T1 + S * v ^ (d_rx + cfg.d_T1) := by
            have := Nat.mul_le_mul_right (v ^ cfg.d_T1) (Nat.mul_le_mul_left cfg.C_T1 h1); omega
          _ = (cfg.C_T1 * C_rx + 1) * S * v ^ (d_rx + cfg.d_T1) := by rw [pow_add]; ring
      have hT2_le : cfg.T2 raw.length xs.length ell + 1 ≤
          (cfg.C_T2 * C_rx + 1) * S * v ^ (d_rx + cfg.d_T2) := by
        change cfg.C_T2 * (raw.length + xs.length + 1) * v ^ cfg.d_T2 + 1 ≤ _
        rw [hxs_len]
        have h1 : raw.length + bits.eval x + 1 ≤ C_rx * S * v ^ d_rx := hrx_le x
        have h2 : 1 ≤ S * v ^ (d_rx + cfg.d_T2) := Nat.mul_pos hS1' (Nat.one_le_pow _ _ hv1)
        calc
          cfg.C_T2 * (raw.length + bits.eval x + 1) * v ^ cfg.d_T2 + 1
              ≤ cfg.C_T2 * (C_rx * S * v ^ d_rx) * v ^ cfg.d_T2 + S * v ^ (d_rx + cfg.d_T2) := by
            have := Nat.mul_le_mul_right (v ^ cfg.d_T2) (Nat.mul_le_mul_left cfg.C_T2 h1); omega
          _ = (cfg.C_T2 * C_rx + 1) * S * v ^ (d_rx + cfg.d_T2) := by rw [pow_add]; ring
      have hP1 : (cfg.L1 ell + 1) ^ 2 * (cfg.T1 raw.length xs.length ell + 1) ≤
          (cfg.C_L1 + 1) ^ 2 * (cfg.C_T1 * C_rx + 1) * M := by
        calc
          _ ≤ ((cfg.C_L1 + 1) * v ^ cfg.d_L1) ^ 2 *
                ((cfg.C_T1 * C_rx + 1) * S * v ^ (d_rx + cfg.d_T1)) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hL1_le 2) hT1_le
          _ = (cfg.C_L1 + 1) ^ 2 * (cfg.C_T1 * C_rx + 1) *
                (S * v ^ (2 * cfg.d_L1 + (d_rx + cfg.d_T1))) := by
            rw [mul_pow, ← pow_mul, pow_add]; ring
          _ ≤ (cfg.C_L1 + 1) ^ 2 * (cfg.C_T1 * C_rx + 1) * M :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left S (Nat.pow_le_pow_right hv1 hd_1))
      have hP2 : (cfg.L2 ell + 1) ^ 2 * (cfg.T2 raw.length xs.length ell + 1) ≤
          (cfg.C_L2 + 1) ^ 2 * (cfg.C_T2 * C_rx + 1) * M := by
        calc
          _ ≤ ((cfg.C_L2 + 1) * v ^ cfg.d_L2) ^ 2 *
                ((cfg.C_T2 * C_rx + 1) * S * v ^ (d_rx + cfg.d_T2)) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hL2_le 2) hT2_le
          _ = (cfg.C_L2 + 1) ^ 2 * (cfg.C_T2 * C_rx + 1) *
                (S * v ^ (2 * cfg.d_L2 + (d_rx + cfg.d_T2))) := by
            rw [mul_pow, ← pow_mul, pow_add]; ring
          _ ≤ (cfg.C_L2 + 1) ^ 2 * (cfg.C_T2 * C_rx + 1) * M :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left S (Nat.pow_le_pow_right hv1 hd_2))
      have hlog2 : (PublicInput.R x).log2 ≤ ell := by
        have hRpow : PublicInput.R x ≤ 2 ^ ell := Nat.le_pow_clog (by decide) _
        have hRpos : PublicInput.R x ≠ 0 := by have := P.R_two x; omega
        exact Nat.le_of_lt_succ ((Nat.log2_lt hRpos).mpr
          (hRpow.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self ell))))
      have hrest : ell + (PublicInput.R x).log2 + 1 ≤ 10 * M := by
        have hvM : v ≤ M := by
          calc v = 1 * v ^ 1 := by ring
            _ ≤ S * v ^ d_time := Nat.mul_le_mul hS1' (Nat.pow_le_pow_right hv1 hd_pos)
        have : ell ≤ v := by dsimp only [v, ell]; unfold logScale; omega
        omega
      have hnm : (P.core x).net.n + (P.core x).net.m ≤ P.C_size * M :=
        (show (P.core x).net.n + (P.core x).net.m ≤ P.C_size * S by omega).trans
          (Nat.mul_le_mul_left P.C_size (Nat.le_mul_of_pos_right S (Nat.one_le_pow _ _ hv1)))
      have hdist : C_run * ((cfg.C_L1 + 1) ^ 2 * (cfg.C_T1 * C_rx + 1) +
          (cfg.C_L2 + 1) ^ 2 * (cfg.C_T2 * C_rx + 1) + C_rx + P.C_size + 10) * M =
          C_run * ((cfg.C_L1 + 1) ^ 2 * (cfg.C_T1 * C_rx + 1) * M +
            (cfg.C_L2 + 1) ^ 2 * (cfg.C_T2 * C_rx + 1) * M + C_rx * M + P.C_size * M + 10 * M) := by ring
      rw [hdist]
      dsimp only [ell] at hP1 hP2
      exact Nat.mul_le_mul_left C_run (by omega)
  have htime_eq : (⟨C_time, d_time⟩ : Budget).eval x = C_time * M := by
    unfold Budget.eval; dsimp only [M, S, v]; rw [Nat.mul_assoc]
  rw [htime_eq]
  have hinner_tot : raw.length + xs.length + R_run.plan.cost (raw, xs) + 1 ≤
      (C_rx + 2 * P.C_front + C_post * (2 * P.C_size + 2) +
        C_run * (2 * P.C_front + P.C_size + 2) +
        C_run * ((cfg.C_L1 + 1) ^ 2 * (cfg.C_T1 * C_rx + 1) +
          (cfg.C_L2 + 1) ^ 2 * (cfg.C_T2 * C_rx + 1) + C_rx + P.C_size + 10) + 10) * M := by
    have hdist : (C_rx + 2 * P.C_front + C_post * (2 * P.C_size + 2) +
        C_run * (2 * P.C_front + P.C_size + 2) +
        C_run * ((cfg.C_L1 + 1) ^ 2 * (cfg.C_T1 * C_rx + 1) +
          (cfg.C_L2 + 1) ^ 2 * (cfg.C_T2 * C_rx + 1) + C_rx + P.C_size + 10) + 10) * M =
        C_rx * M + 2 * P.C_front * M + C_post * (2 * P.C_size + 2) * M +
        C_run * (2 * P.C_front + P.C_size + 2) * M +
        C_run * ((cfg.C_L1 + 1) ^ 2 * (cfg.C_T1 * C_rx + 1) +
          (cfg.C_L2 + 1) ^ 2 * (cfg.C_T2 * C_rx + 1) + C_rx + P.C_size + 10) * M + 10 * M := by ring
    omega
  calc
    C_ld * (raw.length + xs.length + R_run.plan.cost (raw, xs) + 1)
        ≤ C_ld * ((C_rx + 2 * P.C_front + C_post * (2 * P.C_size + 2) +
          C_run * (2 * P.C_front + P.C_size + 2) +
          C_run * ((cfg.C_L1 + 1) ^ 2 * (cfg.C_T1 * C_rx + 1) +
            (cfg.C_L2 + 1) ^ 2 * (cfg.C_T2 * C_rx + 1) + C_rx + P.C_size + 10) + 10) * M) :=
      Nat.mul_le_mul_left C_ld hinner_tot
    _ = (C_ld * (C_rx + 2 * P.C_front + C_post * (2 * P.C_size + 2) +
          C_run * (2 * P.C_front + P.C_size + 2) +
          C_run * ((cfg.C_L1 + 1) ^ 2 * (cfg.C_T1 * C_rx + 1) +
            (cfg.C_L2 + 1) ^ 2 * (cfg.C_T2 * C_rx + 1) + C_rx + P.C_size + 10) + 10)) * M := by ring
    _ ≤ C_time * M := Nat.mul_le_mul_right M hC_time

/-! ## 6. Main theorem: `coreWitnessPost_aux` -/

-- Reason: final assembly binds the two wide-VM schedules and proves all 7 `Witness` fields.
set_option maxHeartbeats 800000 in
theorem coreWitnessPost_aux {α : Type} [PublicInput α] {Store : Type}
    [Layout Store] [Code Store ℕ] [Loader Store] [Layout.MetricBound Store]
    [ClonePlan Store] [RawMetricPlan.Measure Store]
    (P : CoreProvider α Store)
    {post : List ℕ × Output → Output}
    (postRegion : VerifiedRegion post)
    (C_post d_post : ℕ)
    (hpost_flag : ∀ raw y, (post (raw, y)).1 = y.1)
    (hpost_cost : ∀ (x : α) (y : Output),
      postRegion.plan.cost (Code.encode (Value := ℕ) (PublicInput.encode x), y) ≤
        C_post * (PublicInput.size x + y.2.2.1.length + y.2.2.2.length + 1) *
          (logScale x) ^ d_post)
    (_hpost_metric : ∀ (x : α) (y : Output),
      inputMetric (post (Code.encode (Value := ℕ) (PublicInput.encode x), y)) ≤
        C_post * (inputMetric (PublicInput.encode x) + inputMetric y + 2) ^ d_post)
    {accepts : α → Output → Prop}
    (hacc : ∀ x y, AcceptsDual (P.core x).inst (P.core x).net.ε (P.core x).net.δ y →
      accepts x (post (Code.encode (Value := ℕ) (PublicInput.encode x), y)))
    (a : ℕ)
    (hVM : ∀ x : VM.State, (VM.region VM.binaryArithmetic).plan.cost x ≤
      VM.fuel x * (300 * (VM.width x.1 + 1) ^ 2 + 10 * VM.width x.1 + 30) + 1)
    (hStage1 :
      ∃ (setupBuild : Store × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx Store))
        (R1 : VerifiedRegion (fun inp : Stage1Input Store =>
          let dec := Loop.output P.evaluator (compiledRefine P.evaluator setupBuild) (wideStartup inp)
          if dec.1 = 2 then (1, dec.2.1) else (0, emptyReply)))
        (A_setup C_w C1 e1 : ℕ),
        ∀ (a_h : ℕ) (ci : CoreInstance Store) (hm : 1 ≤ ci.net.m)
          (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
          (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
          (hRcurv : ci.L ≤ Rpub)
          (hE : Implements P.evaluator ci.family ci.store ci.κ ci.W₀ ci.queryWork ci.queryExp)
          (w : WideSeeds) (hw : SeedsValid a_h A_setup C_w Rpub ci.κ ci.W₀ w),
          let g : ArcRowsWords.Input :=
            (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val))
          ∀ (num : ci.inst.G.Hub ≃ Fin (collapseGraph g).1),
            (∀ u : Fin ci.net.n,
              (collapseGraph g).2.getD u.val 0 = (ci.inst.G.collapseWith num u).val) →
            let I := ci.inst.joinWith ci.net.startFlow num
            ∃ (tapeNeed : ℕ) (goodTape : List (Fin 2) → Prop),
              tapeNeed ≤ C1 * (w.reps + 1) *
                (I.n + I.m * ci.arity + I.K + 1) *
                ((ci.Lnum + ci.Lden - 1) / ci.Lden) *
                (Nat.sqrt (ci.net.U / ci.net.eps) + 1) *
                (w.ell + w.unit + w.kappaBits + w.widthBase + 1) ^ e1 ∧
              (∀ N : ℕ, tapeNeed ≤ N →
                ENNReal.ofReal (tapeFraction N
                  (fun bs => ¬ goodTape (bs.map fun b => if b then 1 else 0)) : ℝ) ≤
                  ENNReal.ofReal (1 / (Rpub : ℝ) ^ a_h)) ∧
              (∀ (bits : List (Fin 2)), tapeNeed ≤ bits.length → goodTape bits →
                ∀ (T_q : ℕ),
                  (∀ W b, W ≤ C1 * w.smallSum → b ≤ C1 * w.smallSum →
                    ci.queryWork W b ≤ T_q) →
                  let xs := bits.map Fin.val
                  let inp : Stage1Input Store := (ci.toParsed Rpub, w, ci.store, xs)
                  C1 * (inputMetric (ci.toParsed Rpub, ci.store, xs) + w.baseScale) ^ e1 ≤
                      w.metricCap →
                  let dec := Loop.output P.evaluator (compiledRefine P.evaluator setupBuild) (wideStartup inp)
                  let out := if dec.1 = 2 then (1, dec.2.1) else (0, emptyReply)
                  out.1 = 1 ∧
                  Exit.flag out.2 = 1 ∧
                  (∃ x1 : Exit.Call,
                    out.2 = (Exit.exitRun P.evaluator (ci.store, x1)).2 ∧
                    ExitStaticMatch x1.1
                      (wideCheckPrep (ci.toParsed Rpub, w, ci.store, [], [])).2.1 ∧
                    x1.2.1 = (wideCheckPrep (ci.toParsed Rpub, w, ci.store, [], [])).2.2.1 ∧
                    Exit.collapse x1 = List.range x1.1.1.1) ∧
                  R1.plan.cost inp ≤
                    C1 * (w.reps + 1) *
                      (P.copyStore.plan.cost ci.store + P.measureStore.plan.cost ci.store +
                        (ci.net.n + I.m * ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + I.K * (1 + T_q) + 1) *
                        ((ci.Lnum + ci.Lden - 1) / ci.Lden) *
                        (Nat.sqrt (ci.net.U / ci.net.eps) + 1) + 1) *
                      w.smallSum ^ e1 +
                    C1 * w.fuel * (xs.length + 1)))
    (hStage2 :
      ∃ (R2 : VerifiedRegion (fun inp : Stage2Input Store =>
          replyToOutput (Exit.exitRun P.evaluator (wideCheckPrep inp)).2)) (C2 e2 : ℕ),
        ∀ (ci : CoreInstance Store) (hm : 1 ≤ ci.net.m)
          (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
          (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
          (hRcurv : ci.L ≤ Rpub)
          (hE : Implements P.evaluator ci.family ci.store ci.κ ci.W₀ ci.queryWork ci.queryExp)
          (a_hier A_setup C_w : ℕ) (w : WideSeeds)
          (hw : SeedsValid a_hier A_setup C_w Rpub ci.κ ci.W₀ w)
          (flowOut priceW : List Parts),
          let inp : Stage2Input Store := (ci.toParsed Rpub, w, ci.store, flowOut, priceW)
          ∀ (T_q : ℕ),
            (∀ W b, W ≤ C2 * w.smallSum → b ≤ C2 * w.smallSum → ci.queryWork W b ≤ T_q) →
            R2.plan.cost inp ≤
              C2 * (ci.net.n + ci.net.m + ci.J + ci.K * (1 + T_q) +
                flowOut.length + priceW.length + 1) *
                w.smallSum ^ e2)
    (hTrialMetric : ∀ bits : Budget, ∃ C : ℕ, ∀ t : Trial α bits.eval,
      inputMetric t ≤ 2 ^ (C * logScale t.input)) :
    Nonempty (Witness α accepts a) := by
  -- Step 1: Unpack inner Stage 1 & Stage 2 regions and seed envelopes
  obtain ⟨setupBuild, R1, A_setup, C_w, C1, e1, hR1⟩ := hStage1
  obtain ⟨R2, C2, e2, hR2⟩ := hStage2
  obtain ⟨D_base, d_base, C_sm, hSeed⟩ := seedPacket_valid a A_setup C_w P.C_κ P.C_W₀
  -- Step 2: Choose tape budget `bits`
  let bits : Budget :=
    ⟨P.C_size + C1 * (a + 18) * P.C_size * C_sm ^ e1 + 10, e1 + 1⟩
  have hbits_ge_size : ∀ x : α, PublicInput.size x ≤ bits.eval x := fun x => by
    unfold Budget.eval
    have h1 : 1 ≤ bits.factor := by dsimp only [bits]; omega
    have h2 : 1 ≤ logScale x ^ bits.degree := Nat.one_le_pow _ _ (by unfold logScale; omega)
    calc
      PublicInput.size x = 1 * PublicInput.size x * 1 := by ring
      _ ≤ bits.factor * PublicInput.size x * logScale x ^ bits.degree :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ h1) h2
  have hbits_ge_minTape : ∀ x : α, P.minTape x ≤ bits.eval x := fun x => by
    refine (P.minTape_le x).trans ?_
    unfold Budget.eval
    have h1 : P.C_size ≤ bits.factor := by dsimp only [bits]; omega
    have h2 : 1 ≤ logScale x ^ bits.degree := Nat.one_le_pow _ _ (by unfold logScale; omega)
    calc
      P.C_size * PublicInput.size x = P.C_size * PublicInput.size x * 1 := (Nat.mul_one _).symm
      _ ≤ bits.factor * PublicInput.size x * logScale x ^ bits.degree :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ h1) h2
  -- Step 3: Choose `D_cap, d_cap, e_cap` for Stage 1 `metricCap`
  obtain ⟨C_in1, hC_in1⟩ := parsed_store_bits_metric_le P bits
  let e_cap := e1 + 2
  let D_cap := max D_base (C_in1 + C1 + e1 + 20)
  let d_cap := max d_base 2
  -- Step 4: Compile & extract full wide Stage 1 and Stage 2 regions
  let f1 : Stage1Input Store → Stage1Output := fun inp =>
    let dec := Loop.output P.evaluator (compiledRefine P.evaluator setupBuild) (wideStartup inp)
    if dec.1 = 2 then (1, dec.2.1) else (0, emptyReply)
  let f2 : Stage2Input Store → Stage2Output := fun inp =>
    replyToOutput (Exit.exitRun P.evaluator (wideCheckPrep inp)).2
  let WR1 : VerifiedRegion (wideStage1Fn P.front f1) := wideStage1Region P.frontRegion R1
  let WR2 : VerifiedRegion (wideStage2Fn P.front f2) := wideStage2Region P.frontRegion R2
  letI := WR1.growth
  obtain ⟨K1, Cg1, dg1, hex1_raw⟩ :=
    MachineKit.Wide.extract (WR1.code.certificate WR1.plan.correct)
  letI := WR2.growth
  obtain ⟨K2, Cg2, dg2, hex2_raw⟩ :=
    MachineKit.Wide.extract (WR2.code.certificate WR2.plan.correct)
  -- Step 5: Choose fixed schedule constants `(C_L1, d_L1, C_T1, d_T1, C_L2, d_L2, C_T2, d_T2)`
  let d_ce := Nat.max d_base d_cap
  let C_ce := e_cap * (3 * D_base + D_cap + 500)
  let C_raw := P.C_front + (2 * max P.C_size 1 + 2) * P.d_front + 2
  let C_bitsM := bits.factor + 2 * P.C_size + bits.degree + 2
  let C_m1 := C_ce + C_raw + C_bitsM + 20
  let d_m1 := max d_ce 1
  let C_m2 := C_ce + C_raw + C_bitsM + 1500
  let d_m2 := max d_ce 1
  let C_L1 := (Cg1 + 2 * dg1 + 2) * (C_m1 + 1)
  let d_L1 := d_m1
  let C_L2 := (Cg2 + 2 * dg2 + 2) * (C_m2 + 1)
  let d_L2 := d_m2
  let Q1 := P.C_eval * (2 * C1 * C_sm + 1) ^ P.d_eval + 1
  let d_T1 := max (max P.d_front P.d_eval + e1 + 1) (bits.degree + 2)
  let C_T1 := K1 * (2 * P.C_front +
    C1 * (a + 18) * (4 * P.C_front + (Q1 + 1) * P.C_size + 2) * C_sm ^ e1 +
    C1 * 4000 * 2 + 50) + 50
  let Q2 := P.C_eval * (2 * C2 * C_sm + 1) ^ P.d_eval + 1
  let d_T2 := max P.d_front (P.d_eval + e2)
  let C_T2 := K2 * (2 * P.C_front + C2 * (4 * (Q2 + 1) * P.C_size + 5) * C_sm ^ e2 +
    4 * P.C_size + 50) + 50
  let cfg : StageCfg :=
    { a := a, A_setup := A_setup, C_w := C_w, C_κ := P.C_κ, C_W₀ := P.C_W₀
      D_cap := D_cap, d_cap := d_cap, e_cap := e_cap
      C_L1 := C_L1, d_L1 := d_L1, C_T1 := C_T1, d_T1 := d_T1
      C_L2 := C_L2, d_L2 := d_L2, C_T2 := C_T2, d_T2 := d_T2
      p1 := WR1.code.program, p2 := WR2.code.program }
  -- Step 6: Build complete small-word region & expose its `Portable.Certificate`
  obtain ⟨R_run, C_run, hR_run⟩ := runRawPost_region P.frontRegion cfg postRegion hVM
  let C_ld : ℕ := 3
  -- Helper: `rawCode.length + bits.eval x + 1 ≤ C_rx * size x * logScale^d_rx`
  let d_rx := max P.d_front bits.degree
  let C_rx := 2 * P.C_front + bits.factor + 2
  have hrx_le : ∀ (x : α),
      (Code.encode (Value := ℕ) (PublicInput.encode x)).length + bits.eval x + 1 ≤
        C_rx * PublicInput.size x * logScale x ^ d_rx := fun x => by
    obtain ⟨_, hS1, _, _, _, _⟩ := core_size_bounds P x
    have hv1 : 1 ≤ logScale x := by unfold logScale; omega
    have he1' : (Code.encode (Value := ℕ) (PublicInput.encode x)).length ≤
        2 * P.C_front * PublicInput.size x * logScale x ^ d_rx := by
      refine (P.encode_len x).trans ?_
      have hs : PublicInput.size x + 1 ≤ 2 * PublicInput.size x := by omega
      have hp : logScale x ^ P.d_front ≤ logScale x ^ d_rx :=
        Nat.pow_le_pow_right hv1 (le_max_left _ _)
      calc
        P.C_front * (PublicInput.size x + 1) * logScale x ^ P.d_front
            ≤ P.C_front * (2 * PublicInput.size x) * logScale x ^ d_rx :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) hp
        _ = 2 * P.C_front * PublicInput.size x * logScale x ^ d_rx := by ring
    have hb1' : bits.eval x ≤ bits.factor * PublicInput.size x * logScale x ^ d_rx := by
      unfold Budget.eval
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hv1 (le_max_right _ _))
    have h1' : 1 ≤ 2 * PublicInput.size x * logScale x ^ d_rx := by
      have : 1 ≤ PublicInput.size x * logScale x ^ d_rx := Nat.mul_pos hS1 (Nat.one_le_pow _ _ hv1)
      rw [Nat.mul_assoc]; omega
    have hdist : C_rx * PublicInput.size x * logScale x ^ d_rx =
        2 * P.C_front * PublicInput.size x * logScale x ^ d_rx +
        bits.factor * PublicInput.size x * logScale x ^ d_rx +
        2 * PublicInput.size x * logScale x ^ d_rx := by dsimp only [C_rx]; ring
    omega
  -- Time budget `time`
  let d_time := max (max (max P.d_front d_post) (max bits.degree d_rx))
    (max (2 * d_L1 + d_T1 + d_rx) (2 * d_L2 + d_T2 + d_rx) + 2)
  let C_time := bits.factor + C_ld * (C_rx + 2 * P.C_front +
    C_post * (2 * P.C_size + 2) +
    C_run * (2 * P.C_front + P.C_size + 2) +
    C_run * ((C_L1 + 1) ^ 2 * (C_T1 * C_rx + 1) + (C_L2 + 1) ^ 2 * (C_T2 * C_rx + 1) +
      C_rx + P.C_size + 10) + 10) + 10
  let time : Budget := ⟨C_time, d_time⟩
  -- Step 7: Reusable seed & metricCap bounds for `m ≥ 1`
  have hPosSetup := fun (x : α) (hm : 1 ≤ (P.core x).net.m) =>
    pos_setup_bounds P bits a A_setup C_w C_sm D_base d_base C_in1 C1 e1 D_cap d_cap e_cap
      rfl ⟨le_max_left _ _, le_max_right _ _⟩ ⟨le_max_left _ _, le_max_right _ _⟩
      hSeed hC_in1 x hm
  have hC_ce500 : 500 ≤ C_ce := by
    dsimp only [C_ce, e_cap]; nlinarith
  -- Step 8: Instantiate Stage 2 exact replay & Stage 1 good replay
  have hStage2_exact := fun (x : α) (hm : 1 ≤ (P.core x).net.m) (fl pr : List Parts)
      hfl hpr hfl_b hpr_b =>
    stage2_exact_replay P bits hbits_ge_size hbits_ge_minTape
      a A_setup C_w C_sm C_ce d_ce C2 e2 K2 Cg2 dg2 R2 hR2 cfg hC_ce500
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl
      (fun z => by
        obtain ⟨y, stf, k, W, mM, mT, hy, hr, hc, hW, hWp, _, _, hi, hrm, _, hp⟩ := hex2_raw z
        exact ⟨y, stf, k, W, mM, mT, hy, hr, hc, hW, hWp, hi, hrm, fun j hj => (hp j hj).2.1⟩)
      x hm (hPosSetup x hm).1 (hPosSetup x hm).2.1 (hPosSetup x hm).2.2.1
      (hPosSetup x hm).2.2.2.1 fl pr hfl hpr hfl_b hpr_b
  have hGoodEx := fun (x : α) (hm : 1 ≤ (P.core x).net.m) =>
    stage1_good_replay P bits hbits_ge_size hbits_ge_minTape
      a A_setup C_w C_sm C_ce d_ce C1 e1 K1 Cg1 dg1 ⟨rfl, rfl⟩ setupBuild R1 hR1 cfg hC_ce500 rfl
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl
      (fun z => by
        obtain ⟨y, stf, k, W, mM, mT, hy, hr, hc, hW, hWp, _, _, hi, hrm, _, hp⟩ := hex1_raw z
        exact ⟨y, stf, k, W, mM, mT, hy, hr, hc, hW, hWp, hi, hrm, fun j hj => (hp j hj).2.1⟩)
      x hm (hPosSetup x hm).1 (hPosSetup x hm).2.1 (hPosSetup x hm).2.2.1
      (hPosSetup x hm).2.2.2.1 (hPosSetup x hm).2.2.2.2
  have hInner_bounds := fun (t : Trial α bits.eval) =>
    inner_bounds_and_accepts P bits cfg a A_setup C_w hbits_ge_minTape
      (fun x hm => (hPosSetup x hm).1) hStage2_exact t
  -- Step 9: Define `bad`, `run`, `cert`, and assemble `Witness α accepts a`!
  let bad : Trial α bits.eval → Prop := fun t =>
    if h : 1 ≤ (P.core t.input).net.m then
      ¬ (Classical.choose (hGoodEx t.input h)) (List.ofFn t.bits)
    else False
  let run : List ℕ × List ℕ → Output := runRawPostFn P.front cfg post
  have hcert : MachineKit.Portable.Certificate R_run.code.program ⟨fun z y => y = run z⟩
      (MachineKit.Control.total R_run.plan.cost) := by
    letI := R_run.growth
    exact R_run.code.certificate R_run.plan.correct
  have hd_front_le : P.d_front ≤ d_time :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hd_post_le : d_post ≤ d_time :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hd_bits_le : bits.degree ≤ d_time :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have hd_rx_le : d_rx ≤ d_time :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  have hd_1_le : 2 * cfg.d_L1 + (d_rx + cfg.d_T1) ≤ d_time := by
    have h1 : 2 * d_L1 + (d_rx + d_T1) = 2 * d_L1 + d_T1 + d_rx := by ring
    change 2 * d_L1 + (d_rx + d_T1) ≤ d_time
    rw [h1]
    exact le_trans (le_trans (le_max_left _ _) (Nat.le_add_right _ 2)) (le_max_right _ _)
  have hd_2_le : 2 * cfg.d_L2 + (d_rx + cfg.d_T2) ≤ d_time := by
    have h1 : 2 * d_L2 + (d_rx + d_T2) = 2 * d_L2 + d_T2 + d_rx := by ring
    change 2 * d_L2 + (d_rx + d_T2) ≤ d_time
    rw [h1]
    exact le_trans (le_trans (le_max_right _ _) (Nat.le_add_right _ 2)) (le_max_right _ _)
  have hd_pos_le : 1 ≤ d_time :=
    le_trans (by decide : 1 ≤ 2) (le_trans (Nat.le_add_left 2 _) (le_max_right _ _))
  have hC_time_le : C_ld * (C_rx + 2 * P.C_front + C_post * (2 * P.C_size + 2) +
      C_run * (2 * P.C_front + P.C_size + 2) +
      C_run * ((cfg.C_L1 + 1) ^ 2 * (cfg.C_T1 * C_rx + 1) +
        (cfg.C_L2 + 1) ^ 2 * (cfg.C_T2 * C_rx + 1) + C_rx + P.C_size + 10) + 10) ≤ C_time :=
    le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ 10)
  have hbits_C_le : bits.factor ≤ C_time :=
    le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ 10)
  refine ⟨⟨time, bits, bad, run, R_run.code.program, MachineKit.Control.total R_run.plan.cost,
    hcert, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- `halts`
    intro t
    set raw := Code.encode (Value := ℕ) (PublicInput.encode t.input)
    set xs := (List.ofFn t.bits).map Fin.val
    have htot : MachineKit.Control.total R_run.plan.cost (raw, xs) ≤
        C_ld * (raw.length + xs.length + R_run.plan.cost (raw, xs) + 1) := by
      unfold MachineKit.Control.total MachineKit.Control.words
      have hlen : (Code.encode (Value := ℕ) (raw, xs)).length = raw.length + xs.length + 2 := by
        change (Code.encode (Value := ℕ) raw ++ Code.encode (Value := ℕ) xs).length = _
        rw [CoreRawLoader.code_list_nat, CoreRawLoader.code_list_nat]
        simp; omega
      rw [hlen]; dsimp only [C_ld]; omega
    exact htot.trans (witness_halts_bound P bits cfg postRegion C_post d_post C_rx d_rx C_run C_ld
      d_time C_time R_run hbits_ge_minTape hrx_le hpost_cost hR_run
      hd_front_le hd_post_le hd_rx_le hd_1_le hd_2_le hd_pos_le hC_time_le
      t (hInner_bounds t).2.1 (hInner_bounds t).2.2.1)
  · -- `accepted`
    intro t hfl
    have hfl' : (runInnerFn P.front cfg
        (Code.encode (Value := ℕ) (PublicInput.encode t.input), (List.ofFn t.bits).map Fin.val)).1 = 1 := by
      dsimp only [run, runRawPostFn] at hfl
      rwa [hpost_flag] at hfl
    exact hacc t.input _ ((hInner_bounds t).2.2.2 hfl')
  · -- `coverage`
    intro t hne
    have hflag01 := (hInner_bounds t).1
    have hrun_fl : (run (Code.encode (Value := ℕ) (PublicInput.encode t.input),
        (List.ofFn t.bits).map Fin.val)).1 = (runInnerFn P.front cfg
        (Code.encode (Value := ℕ) (PublicInput.encode t.input), (List.ofFn t.bits).map Fin.val)).1 :=
      hpost_flag _ _
    have hfl0 : (run (Code.encode (Value := ℕ) (PublicInput.encode t.input),
        (List.ofFn t.bits).map Fin.val)).1 = 0 := by rw [hrun_fl] at hne ⊢; omega
    refine ⟨hfl0, ?_⟩
    let x := t.input
    let raw := Code.encode (Value := ℕ) (PublicInput.encode x)
    let xs := (List.ofFn t.bits).map Fin.val
    have hxs_len : xs.length = bits.eval x := by simp [xs]; rfl
    have hfeq : P.front (raw, xs.length) =
        ((P.core x).toParsed (PublicInput.R x), (P.core x).store) := by
      rw [hxs_len]; exact P.front_eq x (bits.eval x) (hbits_ge_minTape x)
    dsimp only [bad]
    split_ifs with hm
    · intro hgood_t
      have hm1 : 1 ≤ (P.core x).net.m := hm
      have hspec := Classical.choose_spec (hGoodEx x hm1)
      obtain ⟨hout1_fl, hfl1, hpr1, hexit2_fl⟩ :=
        hspec.2 (List.ofFn t.bits) List.length_ofFn hgood_t
      have hinner_eq1 : (runInnerFn P.front cfg (raw, xs)).1 = 1 := by
        unfold runInnerFn
        rw [hfeq]
        dsimp only
        have hn : ((P.core x).toParsed (PublicInput.R x)).n = (P.core x).net.n := rfl
        have hm' : ((P.core x).toParsed (PublicInput.R x)).m = (P.core x).net.m := rfl
        have hR : ((P.core x).toParsed (PublicInput.R x)).Rpub = PublicInput.R x := rfl
        rw [hn, hm', hR, if_neg (by omega)]
        unfold runPosFn
        dsimp only [StageCfg.schedule]
        generalize hout1_def : stage1SimFn cfg ((cfg.L1 (Nat.clog 2 (PublicInput.R x)),
            cfg.T1 raw.length xs.length (Nat.clog 2 (PublicInput.R x)), outCap (PublicInput.R x)),
            cfg.pkt (Nat.clog 2 (PublicInput.R x)), raw, xs) = out1
        rw [hout1_def] at hout1_fl hfl1 hpr1 hexit2_fl
        have hguard : out1.1 = 1 ∧ out1.2.2.1.length = (P.core x).net.m ∧
            out1.2.2.2.1.length ≤ (P.core x).net.n :=
          ⟨hout1_fl, hfl1, hpr1⟩
        rw [if_pos hguard, stage2Sim_eq]
        dsimp only
        have hent : (∀ p ∈ out1.2.2.1, p.1 ≤ outCap (PublicInput.R x) ∧ p.2 ≤ outCap (PublicInput.R x)) ∧
            (∀ p ∈ out1.2.2.2.1, p.1 ≤ outCap (PublicInput.R x) ∧ p.2 ≤ outCap (PublicInput.R x)) := by
          rw [← hout1_def, stage1Sim_eq]; exact readStage1_entries_le _
        have hS2 := hStage2_exact x hm1 out1.2.2.1 out1.2.2.2.1 hfl1 hpr1 hent.1 hent.2
        dsimp only at hS2
        rw [hxs_len]
        have hy2_fl1 : (replyToOutput (Exit.exitRun P.evaluator
            (wideCheckPrep ((P.core x).toParsed (PublicInput.R x),
              materializeSeeds (cfg.pkt (Nat.clog 2 (PublicInput.R x))),
              (P.core x).store, out1.2.2.1, out1.2.2.2.1))).2).1 = 1 := by
          unfold Exit.flag at hexit2_fl
          unfold replyToOutput; rw [if_pos hexit2_fl]
        have hc2 : 2 ≤ outCap (PublicInput.R x) := two_le_outCap (PublicInput.R x)
        have hout2_fl1 : (readStage2 (cfg.L2 (Nat.clog 2 (PublicInput.R x)),
            (Code.encode (Value := ℕ) (materializeSeeds (cfg.pkt (Nat.clog 2 (PublicInput.R x))),
              raw, bits.eval x, out1.2.2.1, out1.2.2.2.1)).length,
            outCap (PublicInput.R x),
            simulate (VM.frame (cfg.T2 raw.length (bits.eval x) (Nat.clog 2 (PublicInput.R x))) 0 0
              (cfg.L2 (Nat.clog 2 (PublicInput.R x)))
              (cfg.T2 raw.length (bits.eval x) (Nat.clog 2 (PublicInput.R x)))
              (VM.table (MachineKit.Portable.flat cfg.p2))
              (seed (cfg.L2 (Nat.clog 2 (PublicInput.R x)))
                (cfg.T2 raw.length (bits.eval x) (Nat.clog 2 (PublicInput.R x)))
                (Code.encode (Value := ℕ) (materializeSeeds (cfg.pkt (Nat.clog 2 (PublicInput.R x))),
                  raw, bits.eval x, out1.2.2.1, out1.2.2.2.1)))))).1 = 1 := by
          rw [hS2.1, hy2_fl1]; omega
        unfold normOutput
        rw [if_pos hout2_fl1]
        exact hout2_fl1
      exact hne (by rw [hrun_fl]; exact hinner_eq1)
    · have hm0 : (P.core x).net.m = 0 := by
        have hnot : ¬ 1 ≤ (P.core x).net.m := hm
        omega
      have hinner_eq1 : (runInnerFn P.front cfg (raw, xs)).1 = 1 := by
        unfold runInnerFn; rw [hfeq]; dsimp only
        have hm' : ((P.core x).toParsed (PublicInput.R x)).m = 0 := hm0
        rw [hm', if_pos rfl]; rfl
      exact hne (by rw [hrun_fl]; exact hinner_eq1)
  · -- `rare`
    intro x
    by_cases hm : 1 ≤ (P.core x).net.m
    · have hspec := Classical.choose_spec (hGoodEx x hm)
      have heq : failureProbability bad x =
          failureProbability (fun t : Trial α bits.eval =>
            ¬ Classical.choose (hGoodEx x hm) (List.ofFn t.bits)) x := by
        unfold failureProbability
        congr 1
        apply congrArg (Nat.cast (R := ℚ))
        refine Finset.card_bij (fun b _ => b) ?_ (fun _ _ _ _ h => h) ?_
        · intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
          simpa [bad, hm] using hb
        · intro b hb
          refine ⟨b, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
          simpa [bad, hm] using hb
      rw [heq]
      exact failureProbability_le_of_tapeFraction _ x a hspec.1
    · have hzero : failureProbability bad x = 0 := by
        unfold failureProbability
        apply div_eq_zero_iff.mpr
        left
        rw [Nat.cast_eq_zero, Finset.card_eq_zero]
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        simp [bad, hm] at hb
      rw [hzero]
      positivity
  · -- `bits_le`
    intro x
    unfold Budget.eval
    have hv1 : 1 ≤ logScale x := by unfold logScale; omega
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hbits_C_le)
      (Nat.pow_le_pow_right hv1 hd_bits_le)

end BlockFlow.Word.Program.CorePipeline
