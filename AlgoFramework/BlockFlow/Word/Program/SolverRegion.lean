import BlockFlow.Word.Program.Core
import BlockFlow.Word.Program.CircuitCodec
import BlockFlow.Word.Applications.Direct.DualExports

/-!
# Compiled Standalone `VerifiedRegion` Solvers (`Program/SolverRegion.lean`)

Exposes standalone small-word `VerifiedRegion` solvers matching the exact `High.highSolverRegion`
interface (unconditional soundness for every `xs : List ℕ`, binary flag, near-linear cost,
polynomial output `inputMetric`, and `≤ 1 / R^a` failure probability on any tape length
`N ≥ tapeNeed`):

1. `coreSolverRegionPostGuarded` / `coreSolverRegionGuarded` / `coreSolverRegion`: generic
   compiled two-stage wide-VM `VerifiedRegion` solver for any `CoreProvider α Store` (with
   computable `coreTapeCap` slicing/bit-clamping so every `xs : List ℕ` is handled safely
   and unconditionally in near-linear time).
2. `circSolverRegion`: zero-hypothesis compiled `VerifiedRegion` solver for `CircInput`
   returning `AcceptsDual` (flows + certifying dual prices `y.price`), with an `O(1)`
   `Lnum ≤ 2 * xs.length` guard certifying `x.1.degree ≤ xs.length`.
3. `sqOverLinDualSolverRegion`: zero-hypothesis compiled `VerifiedRegion` solver for
   `SqOverLinInput` returning `SqOverLinInput.acceptsDual` (flows + dual prices `y.price`).
4. `minCostDualSolverRegion`: zero-hypothesis compiled `VerifiedRegion` solver for
   `MinCostInput` returning `MinCostInput.acceptsDual` (flows + dual prices `y.price`).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Program

open Engine Engine.Library Engine.FixedGrid Engine.Wide
open MachineKit.Control MachineKit.Control.Layout MachineKit.Portable MachineKit.Wide
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.BlockInstance BlockFlow.Ipm BlockFlow.Ipm.Nonlinear
open BlockFlow.Word BlockFlow.Word.Eval BlockFlow.Word.StageRegion
open BlockFlow.Word.Params.Primitives
open BlockFlow.Word.Program.CoreExitMag
open BlockFlow.Word.Program.CoreSeedPoly
open BlockFlow.Word.Program.CoreWideBank
open BlockFlow.Word.Program.CorePipelineRegions
open BlockFlow.Word.Program.CorePipeline
open BlockFlow.Word.Applications.Direct
open BlockFlow.Applications BlockFlow.Applications.Circuit.Precision
open scoped ENNReal

/-! ## 1. Small-word helper regions: bit-tape slicing, `sqrtApprox`, `coreTapeCap`, `tapeFraction` -/

private def sliceBitEntry (p : ℕ × List ℕ) (i : ℕ) : ℕ :=
  if p.2.getD i 0 = 1 then 1 else 0

private def sliceBitKeepFn (z : (ℕ × List ℕ) × ℕ) : ((ℕ × List ℕ) × ℕ) × ℕ :=
  (z, sliceBitEntry z.1 z.2)

private noncomputable def sliceBitKeepRegion :
    VerifiedRegion (fun z : (ℕ × List ℕ) × ℕ => (z, sliceBitEntry z.1 z.2)) :=
  (verified_action(sliceBitKeepFn)).congr (fun _ => rfl)

private noncomputable def sliceBitKeepTree :
    InvariantProgram sliceBitKeepRegion.plan.kernel := .infer _

private noncomputable def sliceBitKeepBound :
    OutputBound (fun z : (ℕ × List ℕ) × ℕ => (z, sliceBitEntry z.1 z.2)) :=
  Classical.choice
    (sliceBitKeepRegion.code.outputBound (ht := sliceBitKeepRegion.growth)
      sliceBitKeepRegion.plan.correct)

private noncomputable def sliceBitPlan :
    Algorithm (fun p : ℕ × List ℕ => (p, (List.range p.1).map (sliceBitEntry p))) :=
  OwnedTabulate.plan sliceBitEntry sliceBitKeepRegion.plan Prod.fst

private instance : Growth sliceBitPlan.cost := by
  letI := sliceBitKeepRegion.growth
  change Growth (fun p : ℕ × List ℕ =>
    p.1 + 1 + OwnedTabulate.traverseWork sliceBitEntry sliceBitKeepRegion.plan Prod.fst p)
  unfold OwnedTabulate.traverseWork
  infer_instance

private noncomputable def sliceBitTree : InvariantProgram sliceBitPlan.kernel :=
  OwnedTabulate.tree sliceBitEntry sliceBitKeepRegion.plan Prod.fst
    sliceBitKeepRegion.code sliceBitKeepTree sliceBitKeepBound

private noncomputable def sliceBitTabRegion :
    VerifiedRegion (fun p : ℕ × List ℕ => (p, (List.range p.1).map (sliceBitEntry p))) :=
  VerifiedRegion.ofPlan sliceBitPlan (compile_invariant_region(sliceBitTree))

/-- Slice and bit-clamp `xs` to exact length `cap`: entry `i` is `1` if `xs.getD i 0 = 1` else `0`. -/
def sliceBitTape (p : ℕ × List ℕ) : List ℕ :=
  (List.range p.1).map (sliceBitEntry p)

/-- Compiled `O(cap + 1)` region computing `sliceBitTape`. -/
noncomputable def sliceBitTapeRegion : VerifiedRegion sliceBitTape :=
  (sliceBitTabRegion.thenDo
    (verified_moving_action (fun z : (ℕ × List ℕ) × List ℕ => z.2))).congr (fun _ => rfl)

theorem sliceBitTape_cost (p : ℕ × List ℕ) :
    sliceBitTapeRegion.plan.cost p = 6 * p.1 + 5 := by
  have hc : sliceBitTabRegion.plan.cost p = 6 * p.1 + 4 :=
    ownedTabulate_action_cost Prod.fst sliceBitEntry sliceBitKeepRegion.plan (fun _ => rfl) p
  change sliceBitTabRegion.plan.cost p + 1 = 6 * p.1 + 5
  omega

theorem sliceBitTape_length (cap : ℕ) (xs : List ℕ) :
    (sliceBitTape (cap, xs)).length = cap := by
  simp [sliceBitTape]

theorem sliceBitTape_bits (cap : ℕ) (xs : List ℕ) :
    ∀ b ∈ sliceBitTape (cap, xs), b < 2 := by
  intro b hb
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
  unfold sliceBitEntry
  split_ifs <;> omega

theorem sliceBitTape_of_bools (cap : ℕ) (bs : List Bool) (hcap : cap ≤ bs.length) :
    sliceBitTape (cap, bs.map fun b => if b then 1 else 0) =
      (bs.take cap).map fun b => if b then 1 else 0 := by
  apply List.ext_getElem
  · simp [sliceBitTape, hcap]
  · intro i hi1 hi2
    have hi : i < cap := by simpa [sliceBitTape] using hi1
    have hlt : i < bs.length := lt_of_lt_of_le hi hcap
    simp only [sliceBitTape, sliceBitEntry, List.getElem_map, List.getElem_range,
      List.getElem_take]
    rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map]
    cases bs[i] <;> simp

/-- Power-of-two 2-approximation to `Nat.sqrt q + 1`: `2 ^ ((Nat.clog 2 (q + 1) + 1) / 2)`. -/
def sqrtApprox (q : ℕ) : ℕ :=
  2 ^ ((Nat.clog 2 (q + 1) + 1) / 2)

private theorem half_clog_pow_le_cap (q : ℕ) :
    2 ^ ((Nat.clog 2 (q + 1) + 1) / 2) ≤ 2 * (q + 1) + 1 := by
  have h := half_clog_pow_le (q + 1)
  omega

/-- Compiled `O(log (q + 1) + 1)` region computing `sqrtApprox`. -/
noncomputable def sqrtApproxRegion : VerifiedRegion sqrtApprox :=
  (((verified_action (fun q : ℕ => (q + 1, q + 1)))
    |>.thenDo (ceilLogRegion.first ℕ))
    |>.thenDo (verified_action (fun z : ℕ × ℕ => ((z.1 + 1) / 2, 2 * z.2 + 1))))
    |>.thenDo cappedDyadicRegion
    |>.congr (fun q => by
      dsimp only [sqrtApprox]
      exact cappedPower_of_le (half_clog_pow_le_cap q))

theorem sqrtApproxRegion_cost (q : ℕ) :
    sqrtApproxRegion.plan.cost q ≤ 2 * (q + 1).log2 + 2 * (2 * (q + 1) + 1).log2 + 16 := by
  simp only [sqrtApproxRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost, ceilLogRegion, cappedDyadicRegion,
    VerifiedRegion.ofBound_cost, ceilLogWork, cappedDyadicWork]
  omega

theorem sqrtApprox_ge (q : ℕ) : Nat.sqrt q + 1 ≤ sqrtApprox q := by
  unfold sqrtApprox
  have h1 : q < 2 ^ (2 * ((Nat.clog 2 (q + 1) + 1) / 2)) := by
    have hc : q + 1 ≤ 2 ^ Nat.clog 2 (q + 1) := Nat.le_pow_clog (by decide) _
    have hexp : Nat.clog 2 (q + 1) ≤ 2 * ((Nat.clog 2 (q + 1) + 1) / 2) := by omega
    have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp
    omega
  have hsq : q < (2 ^ ((Nat.clog 2 (q + 1) + 1) / 2)) ^ 2 := by
    rwa [← pow_mul, Nat.mul_comm]
  have hlt : Nat.sqrt q < 2 ^ ((Nat.clog 2 (q + 1) + 1) / 2) := Nat.sqrt_lt'.mpr hsq
  omega

theorem sqrtApprox_le (q : ℕ) : sqrtApprox q ≤ 2 * (Nat.sqrt q + 1) := by
  unfold sqrtApprox
  by_cases hq : q = 0
  · subst hq; norm_num
  · have hc_pos : 1 ≤ Nat.clog 2 (q + 1) := Nat.clog_pos (by decide) (by omega)
    have hlt_c : 2 ^ (Nat.clog 2 (q + 1) - 1) < q + 1 :=
      Nat.pow_pred_clog_lt_self (by decide) (by omega)
    have hle_q : 2 ^ (Nat.clog 2 (q + 1) - 1) ≤ q := by omega
    have hexp : 2 * ((Nat.clog 2 (q + 1) + 1) / 2) ≤ (Nat.clog 2 (q + 1) - 1) + 2 := by omega
    have hpow : (2 ^ ((Nat.clog 2 (q + 1) + 1) / 2)) ^ 2 ≤ 4 * q := by
      calc (2 ^ ((Nat.clog 2 (q + 1) + 1) / 2)) ^ 2
          = 2 ^ (2 * ((Nat.clog 2 (q + 1) + 1) / 2)) := by rw [← pow_mul, Nat.mul_comm]
        _ ≤ 2 ^ ((Nat.clog 2 (q + 1) - 1) + 2) := Nat.pow_le_pow_right (by decide) hexp
        _ = 4 * 2 ^ (Nat.clog 2 (q + 1) - 1) := by rw [pow_add]; ring
        _ ≤ 4 * q := Nat.mul_le_mul_left 4 hle_q
    have hqlt : q < (Nat.sqrt q + 1) ^ 2 := Nat.lt_succ_sqrt' q
    have hsq_lt : (2 ^ ((Nat.clog 2 (q + 1) + 1) / 2)) ^ 2 < (2 * (Nat.sqrt q + 1)) ^ 2 := by
      nlinarith
    nlinarith

/-- Computable per-instance tape cap derived solely from `ParsedCore`. -/
def coreTapeCapFn (C_b e_b : ℕ) (p : ParsedCore) : ℕ :=
  let ell := Nat.clog 2 p.Rpub
  let D := (p.Lnum + p.Lden - 1) / p.Lden
  let S := sqrtApprox (p.U / p.eps)
  let sz := (p.n + p.m * p.arity ^ 2 * (p.arity ^ 2 + p.baseWork) + p.K * (1 + p.baseWork) + 1) * D * S
  C_b * (sz + 1) * (ell + 1) ^ e_b

private def coreTapeCapIn (p : ParsedCore) : ℕ × (ℕ × ℕ) :=
  (p.Rpub,
   (p.U / p.eps,
    (p.n + p.m * p.arity ^ 2 * (p.arity ^ 2 + p.baseWork) + p.K * (1 + p.baseWork) + 1) *
      ((p.Lnum + p.Lden - 1) / p.Lden)))

private def coreTapeCapMid1 (z : ℕ × (ℕ × ℕ)) : ℕ × (ℕ × ℕ) :=
  (z.2.1, (z.1 + 1, z.2.2))

private def coreTapeCapMid2 (z : ℕ × (ℕ × ℕ)) : ℕ × ℕ :=
  (z.2.1, z.2.2 * z.1)

/-- Compiled `O(log Rpub + e_b + 1)` region computing `coreTapeCapFn C_b e_b`. -/
noncomputable def coreTapeCapRegion (C_b e_b : ℕ) : VerifiedRegion (coreTapeCapFn C_b e_b) :=
  (verified_moving_action (fun p : ParsedCore => coreTapeCapIn p))
    |>.thenDo (ceilLogRegion.first (ℕ × ℕ))
    |>.thenDo (verified_action(coreTapeCapMid1))
    |>.thenDo (sqrtApproxRegion.first (ℕ × ℕ))
    |>.thenDo (verified_action(coreTapeCapMid2))
    |>.thenDo ((powNatRegion e_b).first ℕ)
    |>.thenDo (verified_moving_action (fun z : ℕ × ℕ => ((0 : ℕ), z)))
    |>.thenDo ((BlockFlow.MaxFlow.Public.Write.tableRegion [C_b]).first (ℕ × ℕ))
    |>.thenDo (verified_moving_action (fun z : List ℕ × (ℕ × ℕ) =>
      Coordinates.read z.1 0 * (z.2.2 + 1) * z.2.1))
    |>.congr (fun p => by
      dsimp only [coreTapeCapFn, coreTapeCapIn, coreTapeCapMid1, coreTapeCapMid2]
      simp only [Coordinates.read, List.getElem?_cons_zero, Option.getD_some])

theorem coreTapeCapRegion_cost_le (C_b e_b : ℕ) (p : ParsedCore) :
    (coreTapeCapRegion C_b e_b).plan.cost p ≤
      2 * p.Rpub.log2 + 2 * (p.U / p.eps + 1).log2 +
      2 * (2 * (p.U / p.eps + 1) + 1).log2 + 2 * e_b + 36 := by
  simp only [coreTapeCapRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost, ceilLogRegion,
    VerifiedRegion.ofBound_cost, ceilLogWork, coreTapeCapIn, coreTapeCapMid1, coreTapeCapMid2,
    BlockFlow.MaxFlow.Public.Write.table_cost, List.length_cons, List.length_nil]
  have hs := sqrtApproxRegion_cost (p.U / p.eps)
  have hp := powNatRegion_cost_le e_b (Nat.clog 2 p.Rpub + 1)
  omega

/-- Prefix projection preserves `tapeFraction` identically for any `tot ≤ N`. -/
theorem tapeFraction_take_eq (tot N : ℕ) (h : tot ≤ N) (bad : List Bool → Prop) :
    Formalgo.Algorithms.BlockConvexFlow.tapeFraction N (fun bs => bad (bs.take tot)) =
      Formalgo.Algorithms.BlockConvexFlow.tapeFraction tot bad := by
  classical
  unfold Formalgo.Algorithms.BlockConvexFlow.tapeFraction
  let d := N - tot
  have hN : N = tot + d := by omega
  let e : (Fin N → Fin 2) ≃ (Fin tot → Fin 2) × (Fin d → Fin 2) :=
    { toFun := fun b =>
        (fun i => b ⟨i.val, lt_of_lt_of_le i.isLt h⟩,
         fun j => b ⟨tot + j.val, by omega⟩)
      invFun := fun p i =>
        if hi : i.val < tot then p.1 ⟨i.val, hi⟩
        else p.2 ⟨i.val - tot, by omega⟩
      left_inv := fun b => by
        funext i; dsimp only; split_ifs with hi
        · rfl
        · congr 1; exact Fin.ext (by dsimp only; omega)
      right_inv := fun ⟨p1, p2⟩ => by
        ext i
        · simp [i.isLt]
        · have : ¬ (tot + i.val < tot) := by omega
          simp [this] }
  have htake : ∀ b : Fin N → Fin 2,
      ((List.ofFn b).map finTwoEquiv).take tot =
        (List.ofFn (e b).1).map finTwoEquiv := by
    intro b
    apply List.ext_getElem (by simp [h])
    intro i hi _
    simp [e, List.getElem_take]
  let SN := Finset.univ.filter (fun b : Fin N → Fin 2 =>
    bad (((List.ofFn b).map finTwoEquiv).take tot))
  let St := Finset.univ.filter (fun b : Fin tot → Fin 2 =>
    bad ((List.ofFn b).map finTwoEquiv))
  have hcard : SN.card = St.card * 2 ^ d := by
    have hbij : SN.card = (St ×ˢ (Finset.univ : Finset (Fin d → Fin 2))).card := by
      refine Finset.card_bij (fun b _ => e b) ?_ ?_ ?_
      · intro b hb
        simp only [SN, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        rw [htake b] at hb
        simpa [St] using hb
      · intro b1 _ b2 _ hEq; exact e.injective hEq
      · intro p hp
        simp only [Finset.mem_product, St, Finset.mem_filter, Finset.mem_univ,
          true_and, and_true] at hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [SN, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [htake (e.symm p), e.apply_symm_apply]
        exact hp
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
  change (SN.card : ℚ) / (2 : ℚ) ^ N = (St.card : ℚ) / (2 : ℚ) ^ tot
  rw [hcard, hN, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2d : ((2 : ℚ) ^ d) ≠ 0 := by positivity
  rw [mul_div_mul_right _ _ h2d]

private theorem foldr_max_le (ws : List ℕ) (init M : ℕ)
    (hinit : init ≤ M) (hmem : ∀ w ∈ ws, w ≤ M) : ws.foldr max init ≤ M := by
  induction ws with
  | nil => exact hinit
  | cons w ws ih =>
    simp only [List.foldr_cons]
    exact max_le (hmem w List.mem_cons_self) (ih (fun u hu => hmem u (List.mem_cons_of_mem _ hu)))

private theorem inputMetric_fst_le {A B : Type} [Code A ℕ] [Code B ℕ] (a : A) (b : B) :
    inputMetric a ≤ inputMetric (a, b) := by
  change (Code.encode (Value := ℕ) a).foldr max (Code.encode (Value := ℕ) a).length ≤ _
  have hmem : ∀ w ∈ Code.encode (Value := ℕ) a, w ≤ inputMetric (a, b) := fun w hw =>
    le_inputMetric (a, b) (List.mem_append_left _ hw)
  have hlen : (Code.encode (Value := ℕ) a).length ≤ inputMetric (a, b) := by
    have h1 : (Code.encode (Value := ℕ) (a, b)).length ≤ inputMetric (a, b) :=
      length_le_inputMetric (a, b)
    have h2 : (Code.encode (Value := ℕ) (a, b)).length =
        (Code.encode (Value := ℕ) a).length + (Code.encode (Value := ℕ) b).length :=
      List.length_append
    omega
  exact foldr_max_le _ _ _ hlen hmem

private theorem inputMetric_snd_le {A B : Type} [Code A ℕ] [Code B ℕ] (a : A) (b : B) :
    inputMetric b ≤ inputMetric (a, b) := by
  change (Code.encode (Value := ℕ) b).foldr max (Code.encode (Value := ℕ) b).length ≤ _
  have hmem : ∀ w ∈ Code.encode (Value := ℕ) b, w ≤ inputMetric (a, b) := fun w hw =>
    le_inputMetric (a, b) (List.mem_append_right _ hw)
  have hlen : (Code.encode (Value := ℕ) b).length ≤ inputMetric (a, b) := by
    have h1 : (Code.encode (Value := ℕ) (a, b)).length ≤ inputMetric (a, b) :=
      length_le_inputMetric (a, b)
    have h2 : (Code.encode (Value := ℕ) (a, b)).length =
        (Code.encode (Value := ℕ) a).length + (Code.encode (Value := ℕ) b).length :=
      List.length_append
    omega
  exact foldr_max_le _ _ _ hlen hmem

theorem output_inputMetric_le (y : Output) (Rpub : ℕ)
    (h1 : y.1 ≤ 1) (hmu : y.2.1 ≤ outCap Rpub)
    (hfl_len : y.2.2.1.length ≤ Rpub) (hpr_len : y.2.2.2.length ≤ Rpub)
    (hfl_b : ∀ p ∈ y.2.2.1, p.1 ≤ outCap Rpub ∧ p.2 ≤ outCap Rpub)
    (hpr_b : ∀ p ∈ y.2.2.2, p.1 ≤ outCap Rpub ∧ p.2 ≤ outCap Rpub) :
    inputMetric y ≤ 10 * (Rpub + 2) * (outCap Rpub + 2) := by
  have hm1 : inputMetric y.1 ≤ 2 := (inputMetric_nat_le y.1).trans (by omega)
  have hm2 : inputMetric y.2.1 ≤ outCap Rpub + 1 := (inputMetric_nat_le y.2.1).trans (by omega)
  have hm3 : inputMetric y.2.2.1 ≤ Rpub * (2 * outCap Rpub + 2) + Rpub + 1 := by
    refine (inputMetric_list_le y.2.2.1 (2 * outCap Rpub + 2) fun p hp =>
      inputMetric_parts_le p (outCap Rpub) (hfl_b p hp).1 (hfl_b p hp).2).trans ?_
    have := Nat.mul_le_mul_right (2 * outCap Rpub + 2) hfl_len
    omega
  have hm4 : inputMetric y.2.2.2 ≤ Rpub * (2 * outCap Rpub + 2) + Rpub + 1 := by
    refine (inputMetric_list_le y.2.2.2 (2 * outCap Rpub + 2) fun p hp =>
      inputMetric_parts_le p (outCap Rpub) (hpr_b p hp).1 (hpr_b p hp).2).trans ?_
    have := Nat.mul_le_mul_right (2 * outCap Rpub + 2) hpr_len
    omega
  have hc1 := inputMetric_prod_le y.1 y.2
  have hc2 := inputMetric_prod_le y.2.1 y.2.2
  have hc3 := inputMetric_prod_le y.2.2.1 y.2.2.2
  nlinarith

/-! ## 2. Guarded outer wrapper region (`coreWrappedFn`, `coreWrappedRegion`) -/

/-- Complete guarded small-word solver: checks `guard (parsed, xs.length)`, computes
`cap := coreTapeCapFn C_b e_b parsed`, slices+clamps `xs` to exact length `cap`,
and runs `runRawPostFn front cfg post`. -/
noncomputable def coreWrappedFn {Store : Type}
    (front : List ℕ × ℕ → ParsedCore × Store)
    (guard : ParsedCore × ℕ → Prop) [DecidablePred guard]
    (C_b e_b : ℕ) (cfg : StageCfg)
    (post : List ℕ × Output → Output) (z : List ℕ × List ℕ) : Output :=
  let raw := z.1
  let xs := z.2
  let parsed := (front (raw, xs.length)).1
  if guard (parsed, xs.length) then
    let cap := coreTapeCapFn C_b e_b parsed
    let xs' := sliceBitTape (cap, xs)
    runRawPostFn front cfg post (raw, xs')
  else
    (0, 1, [], [])

private abbrev WrapBranchIn := (ParsedCore × ℕ) × (List ℕ × List ℕ)

theorem coreWrapped_region {Store : Type}
    [Layout Store] [Code Store ℕ] [Loader Store] [Layout.MetricBound Store]
    {front : List ℕ × ℕ → ParsedCore × Store} (frontRegion : VerifiedRegion front)
    (guard : ParsedCore × ℕ → Prop) [DecidablePred guard]
    (guardProbe : CheckedProbe (fun w : WrapBranchIn => guard w.1))
    (C_b e_b : ℕ) (cfg : StageCfg)
    {post : List ℕ × Output → Output} (postRegion : VerifiedRegion post)
    (hVM : ∀ st : VM.State, (VM.region VM.binaryArithmetic).plan.cost st ≤
      VM.fuel st * (300 * (VM.width st.1 + 1) ^ 2 + 10 * VM.width st.1 + 30) + 1) :
    ∃ (R : VerifiedRegion (coreWrappedFn front guard C_b e_b cfg post)) (C : ℕ),
      ∀ z : List ℕ × List ℕ,
        let raw := z.1; let xs := z.2
        let parsed := (front (raw, xs.length)).1
        let cap := coreTapeCapFn C_b e_b parsed
        let xs' := sliceBitTape (cap, xs)
        let parsed' := (front (raw, cap)).1
        let n := parsed'.n; let m := parsed'.m; let Rpub := parsed'.Rpub
        let ell := Nat.clog 2 Rpub
        let L1 := cfg.L1 ell; let T1 := cfg.T1 raw.length cap ell
        let L2 := cfg.L2 ell; let T2 := cfg.T2 raw.length cap ell
        let yIn := runInnerFn front cfg (raw, xs')
        R.plan.cost z ≤
          frontRegion.plan.cost (raw, xs.length) + 7 * raw.length + 30 +
          if guard (parsed, xs.length) then
            (coreTapeCapRegion C_b e_b).plan.cost parsed +
            6 * cap +
            frontRegion.plan.cost (raw, cap) +
            postRegion.plan.cost (raw, yIn) +
            C * (raw.length + n + 1) +
            (if m = 0 then 0 else
              C * ((L1 + 1) ^ 2 * (T1 + 1) + (L2 + 1) ^ 2 * (T2 + 1) +
                raw.length + cap + n + m + ell + Rpub.log2 + 1))
          else 20 := by
  obtain ⟨Rrun, Crun, hRrun⟩ := runRawPost_region frontRegion cfg postRegion hVM
  -- 1. Clone `raw` and run `frontRegion` on `(raw, xs.length)`
  let s1 := (copyListNatRegion.first (List ℕ)).thenDo
    (verified_moving_action (fun w : (List ℕ × List ℕ) × List ℕ =>
      ((w.1.1, w.2.length), (w.1.2, w.2))))
  let s2 := ((frontRegion.first (List ℕ × List ℕ)).thenDo
    ((wireFst (A := ParsedCore) (B := Store)).first (List ℕ × List ℕ))).thenDo
    (verified_moving_action (fun w : ParsedCore × (List ℕ × List ℕ) =>
      (((w.1, w.2.2.length), w.2) : WrapBranchIn)))
  -- 2. True branch: compute `cap`, slice+clamp `xs` to `xs'`, run `Rrun`
  let rTrue : VerifiedRegion (fun w : WrapBranchIn =>
      let cap := coreTapeCapFn C_b e_b w.1.1
      runRawPostFn front cfg post (w.2.1, sliceBitTape (cap, w.2.2))) :=
    (verified_moving_action (fun w : WrapBranchIn => (w.1.1, w.2)))
      |>.thenDo ((coreTapeCapRegion C_b e_b).first (List ℕ × List ℕ))
      |>.thenDo (verified_moving_action (fun w : ℕ × (List ℕ × List ℕ) =>
        ((w.1, w.2.2), w.2.1)))
      |>.thenDo (sliceBitTapeRegion.first (List ℕ))
      |>.thenDo (verified_moving_action (fun w : List ℕ × List ℕ => (w.2, w.1)))
      |>.thenDo Rrun
      |>.congr (fun _ => rfl)
  -- 3. False branch: emit `(0, 1, [], [])`
  let rFalse : VerifiedRegion (fun _ : WrapBranchIn => ((0, 1, [], []) : Output)) :=
    ((verified_moving_action (fun _ : WrapBranchIn => (0 : ℕ))).thenDo rejectFromNatRegion).congr
      (fun _ => rfl)
  let R : VerifiedRegion (coreWrappedFn front guard C_b e_b cfg post) :=
    ((s1.thenDo s2).thenDo
      (VerifiedRegion.branch (fun w : WrapBranchIn => guard w.1) guardProbe rTrue rFalse)).congr
      (fun _ => rfl)
  refine ⟨R, Crun + 20, fun z => ?_⟩
  dsimp only [R, s1, s2, rTrue, rFalse]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.branch_cost, VerifiedRegion.action_cost, copyListNat_cost, wireFst_cost,
    sliceBitTape_cost]
  set raw := z.1; set xs := z.2
  set parsed := (front (raw, xs.length)).1
  set cap := coreTapeCapFn C_b e_b parsed
  set xs' := sliceBitTape (cap, xs)
  by_cases hg : guard (parsed, xs.length)
  · rw [if_pos hg, if_pos hg]
    have hr := hRrun (raw, xs')
    have hxl : xs'.length = cap := sliceBitTape_length cap xs
    dsimp only at hr
    rw [hxl] at hr
    have hc1 : Crun * (raw.length + (front (raw, cap)).1.n + 1) + 20 ≤
        (Crun + 20) * (raw.length + (front (raw, cap)).1.n + 1) := by
      have h1 : 1 ≤ raw.length + (front (raw, cap)).1.n + 1 := Nat.succ_pos _
      have hdist : (Crun + 20) * (raw.length + (front (raw, cap)).1.n + 1) =
          Crun * (raw.length + (front (raw, cap)).1.n + 1) +
          20 * (raw.length + (front (raw, cap)).1.n + 1) := by ring
      omega
    have hif_le : (if (front (raw, cap)).1.m = 0 then 0 else
        Crun * ((cfg.L1 (Nat.clog 2 (front (raw, cap)).1.Rpub) + 1) ^ 2 *
            (cfg.T1 raw.length cap (Nat.clog 2 (front (raw, cap)).1.Rpub) + 1) +
          (cfg.L2 (Nat.clog 2 (front (raw, cap)).1.Rpub) + 1) ^ 2 *
            (cfg.T2 raw.length cap (Nat.clog 2 (front (raw, cap)).1.Rpub) + 1) +
          raw.length + cap + (front (raw, cap)).1.n + (front (raw, cap)).1.m +
          Nat.clog 2 (front (raw, cap)).1.Rpub + (front (raw, cap)).1.Rpub.log2 + 1)) ≤
        (if (front (raw, cap)).1.m = 0 then 0 else
          (Crun + 20) * ((cfg.L1 (Nat.clog 2 (front (raw, cap)).1.Rpub) + 1) ^ 2 *
              (cfg.T1 raw.length cap (Nat.clog 2 (front (raw, cap)).1.Rpub) + 1) +
            (cfg.L2 (Nat.clog 2 (front (raw, cap)).1.Rpub) + 1) ^ 2 *
              (cfg.T2 raw.length cap (Nat.clog 2 (front (raw, cap)).1.Rpub) + 1) +
            raw.length + cap + (front (raw, cap)).1.n + (front (raw, cap)).1.m +
            Nat.clog 2 (front (raw, cap)).1.Rpub + (front (raw, cap)).1.Rpub.log2 + 1)) := by
      by_cases hm0 : (front (raw, cap)).1.m = 0
      · simp [hm0]
      · simp only [if_neg hm0]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  · rw [if_neg hg, if_neg hg]
    have hrej := rejectFromNat_cost 0
    omega

/-! ## 3. Parameterized wide-VM exact replay lemmas (for any `cap ≤ bits.eval x`) -/

private theorem outCap_pos' (Rpub : ℕ) : 1 ≤ outCap Rpub := by
  unfold outCap; exact Nat.one_le_pow _ _ (by omega)

private theorem two_le_outCap' (Rpub : ℕ) : 2 ≤ outCap Rpub := by
  unfold outCap
  exact le_trans (le_self_pow₀ (by decide : 1 ≤ 2) (by decide : 700 ≠ 0))
    (Nat.pow_le_pow_left (by omega) 700)

private theorem rpub_le_outCap' (Rpub : ℕ) : Rpub ≤ outCap Rpub := by
  unfold outCap
  exact (by omega : Rpub ≤ 2 * Rpub + 2).trans
    (le_self_pow₀ (by omega : 1 ≤ 2 * Rpub + 2) (by decide))

private theorem mat_metricCap (pkt : SeedPacket) :
    (materializeSeeds pkt).metricCap = 2 ^ pkt.2.2.1 := rfl

private theorem mat_of_reps' (ell unit kb wb reps fuel hb r qual ov fe capE hw : ℕ) :
    (materializeSeeds (seedPacketOf ell unit kb wb reps fuel hb r qual ov fe capE hw)).reps =
      reps := rfl

private theorem seedPacket_reps' (a A_setup C_w C_κ C_W₀ D_cap d_cap e_cap ell : ℕ) :
    (materializeSeeds (seedPacket a A_setup C_w C_κ C_W₀ D_cap d_cap e_cap ell)).reps =
      a * ell + 15 * ell + 2 := by
  unfold seedPacket; dsimp only; exact mat_of_reps' _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem seedPacket_capExp' (a A_setup C_w C_κ C_W₀ D_cap d_cap e_cap ell : ℕ) :
    ∃ rest : ℕ, (seedPacket a A_setup C_w C_κ C_W₀ D_cap d_cap e_cap ell).2.2.1 =
      e_cap * (rest + D_cap * (ell + 1) ^ d_cap) := by
  unfold seedPacket seedPacketOf; dsimp only
  refine ⟨2 * hHierWidth ell (Approx.Level.gameExponent (a + 1))
      (fairCallsSmall (Approx.Level.gameExponent (a + 1)) ell) +
    (Driver.cutDegree a + 1) *
      (C_w * (Driver.cutDegree a + 1) * (ell + C_κ * (ell + 2) + C_W₀ * (ell + 1) + 1) +
        (ell + C_κ * (ell + 2) + C_W₀ * (ell + 1) + 1)) +
    C_κ * (ell + 2) + A_setup * (Driver.cutDegree a + 1) * ell + 500, ?_⟩
  ring

private theorem parsed_store_metric_of_bits {α : Type} [PublicInput α] {Store : Type}
    [Layout Store] [Code Store ℕ] [Loader Store] [Layout.MetricBound Store]
    [ClonePlan Store] [RawMetricPlan.Measure Store]
    (P : CoreProvider α Store) (bits : Budget) (C_in1 : ℕ)
    (hC_in1 : ∀ (x : α) (_ : 1 ≤ (P.core x).net.m) (xs : List ℕ),
      xs.length = bits.eval x → (∀ b ∈ xs, b < 2) →
      inputMetric ((P.core x).toParsed (PublicInput.R x), (P.core x).store, xs) ≤
        2 ^ (C_in1 * (Nat.clog 2 (PublicInput.R x) + 1)))
    (x : α) (hm : 1 ≤ (P.core x).net.m) (xs : List ℕ)
    (hlen : xs.length ≤ bits.eval x) (hbits : ∀ b ∈ xs, b < 2) :
    let C_in1' := max C_in1 (bits.factor + 2 * P.C_size + bits.degree + 4) + 10
    inputMetric ((P.core x).toParsed (PublicInput.R x), (P.core x).store, xs) ≤
      2 ^ (C_in1' * (Nat.clog 2 (PublicInput.R x) + 1)) := by
  intro C_in1'
  let ell := Nat.clog 2 (PublicInput.R x)
  have h0 := hC_in1 x hm (List.replicate (bits.eval x) 0) List.length_replicate
    (fun b hb => by rw [List.mem_replicate.mp hb |>.2]; omega)
  have hp_m : inputMetric ((P.core x).toParsed (PublicInput.R x)) ≤ 2 ^ (C_in1 * (ell + 1)) :=
    (inputMetric_fst_le _ _).trans h0
  have hs_m : inputMetric (P.core x).store ≤ 2 ^ (C_in1 * (ell + 1)) :=
    ((inputMetric_fst_le _ _).trans (inputMetric_snd_le _ _)).trans h0
  have hxs_m : inputMetric xs ≤
      2 ^ ((bits.factor + 2 * P.C_size + bits.degree + 4) * (ell + 1)) := by
    refine (inputMetric_listNat_le xs 2 fun b hb => (hbits b hb).le).trans ?_
    have hb : bits.eval x ≤ 2 ^ ((bits.factor + 2 * P.C_size + bits.degree + 2) * (ell + 1)) :=
      bits_pow_le P bits x
    have h1 : 3 ≤ 2 ^ ((bits.factor + 2 * P.C_size + bits.degree + 2) * (ell + 1)) :=
      le_trans (by decide : 3 ≤ 2 ^ 2)
        (Nat.pow_le_pow_right (by decide) (by
          have hpos : 0 < ell + 1 := Nat.succ_pos ell
          have hge2 : 2 ≤ bits.factor + 2 * P.C_size + bits.degree + 2 := by omega
          have := Nat.le_mul_of_pos_right (bits.factor + 2 * P.C_size + bits.degree + 2) hpos
          omega))
    have h2 : 2 ^ ((bits.factor + 2 * P.C_size + bits.degree + 2) * (ell + 1)) +
        2 ^ ((bits.factor + 2 * P.C_size + bits.degree + 2) * (ell + 1)) ≤
        2 ^ ((bits.factor + 2 * P.C_size + bits.degree + 4) * (ell + 1)) := by
      rw [← two_mul, ← pow_succ']
      apply Nat.pow_le_pow_right (by decide)
      have : (bits.factor + 2 * P.C_size + bits.degree + 4) * (ell + 1) =
          (bits.factor + 2 * P.C_size + bits.degree + 2) * (ell + 1) + 2 * (ell + 1) := by ring
      omega
    omega
  set M := max C_in1 (bits.factor + 2 * P.C_size + bits.degree + 4)
  have hM1 : inputMetric ((P.core x).toParsed (PublicInput.R x)) ≤ 2 ^ (M * (ell + 1)) :=
    hp_m.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (le_max_left _ _)))
  have hM2 : inputMetric (P.core x).store ≤ 2 ^ (M * (ell + 1)) :=
    hs_m.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (le_max_left _ _)))
  have hM3 : inputMetric xs ≤ 2 ^ (M * (ell + 1)) :=
    hxs_m.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (le_max_right _ _)))
  have hc1 := inputMetric_prod_le ((P.core x).toParsed (PublicInput.R x)) ((P.core x).store, xs)
  have hc2 := inputMetric_prod_le (P.core x).store xs
  have h3x : 3 * 2 ^ (M * (ell + 1)) ≤ 2 ^ (C_in1' * (ell + 1)) := by
    have h3 : 3 ≤ 2 ^ (10 * (ell + 1)) :=
      le_trans (by decide : 3 ≤ 2 ^ 10) (Nat.pow_le_pow_right (by decide) (by omega))
    calc 3 * 2 ^ (M * (ell + 1))
        ≤ 2 ^ (10 * (ell + 1)) * 2 ^ (M * (ell + 1)) := Nat.mul_le_mul_right _ h3
      _ = 2 ^ ((10 + M) * (ell + 1)) := by rw [← pow_add]; ring_nf
      _ = 2 ^ (C_in1' * (ell + 1)) := by dsimp only [C_in1', M]; ring_nf
  change inputMetric ((P.core x).toParsed (PublicInput.R x), (P.core x).store, xs) ≤
    2 ^ (C_in1' * (ell + 1))
  omega

private theorem stage2_exact_replay_cap {α : Type} [PublicInput α] {Store : Type}
    [Layout Store] [Code Store ℕ] [Loader Store] [Layout.MetricBound Store]
    [ClonePlan Store] [RawMetricPlan.Measure Store]
    (P : CoreProvider α Store)
    (bits : Budget)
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
    (cap : ℕ) (hcap_min : P.minTape x ≤ cap)
    (hcap_sz : PublicInput.size x ≤ cap) (hcap_hi : cap ≤ bits.eval x)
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
    let T2 := cfg.T2 raw.length cap ell
    let y2 := replyToOutput (Exit.exitRun P.evaluator
      (wideCheckPrep ((P.core x).toParsed Rpub, w, (P.core x).store, fl, pr))).2
    let out2 := readStage2 (L2, (Code.encode (Value := ℕ) (w, raw, cap, fl, pr)).length,
      outCap Rpub, simulate (VM.frame T2 0 0 L2 T2 (VM.table (MachineKit.Portable.flat cfg.p2))
        (seed L2 T2 (Code.encode (Value := ℕ) (w, raw, cap, fl, pr)))))
    out2.1 = min (outCap Rpub) y2.1 ∧
    ((∀ v ∈ Code.encode (Value := ℕ) y2, v ≤ outCap Rpub) → out2 = y2) := by
  intro Rpub ell raw w L2 T2 y2 out2
  let ci' := coreWithW₀ P x
  let WR2 := wideStage2Region P.frontRegion R2
  let pkt := cfg.pkt ell
  let C_raw := P.C_front + (2 * max P.C_size 1 + 2) * P.d_front + 2
  let C_bitsM := bits.factor + 2 * P.C_size + bits.degree + 2
  let C_m2 := C_ce + C_raw + C_bitsM + 1500
  let d_m2 := max d_ce 1
  let Q2 := P.C_eval * (2 * C2 * C_sm + 1) ^ P.d_eval + 1
  obtain ⟨hell, hRpow, hR2pow, _, _⟩ := scale_pow_bounds P x
  obtain ⟨_, hS1, hlin_sz, hTb_le, hJ, _⟩ := core_size_bounds P x
  have hmcap : w.metricCap = 2 ^ pkt.2.2.1 := mat_metricCap pkt
  let z2 : WideStage2Raw := (w, raw, cap, fl, pr)
  obtain ⟨y2', stf, k2, W2, maxMem2, maxTape2, hy2', hrun2, hcost2, hW2, hW2_pos,
    hinit2, hroom2, hpost2⟩ := hex2 z2
  have hy2_eq : y2' = y2 := by
    rw [hy2']; unfold wideStage2Fn; dsimp only [z2, raw, y2]
    rw [P.front_eq x cap hcap_min]
  subst hy2_eq
  -- Bound `inputMetric z2 ≤ 2 ^ (C_m2 * (ell + 1) ^ d_m2)`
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
          have : 1 ≤ (ell + 1) ^ d_m2 := Nat.one_le_pow _ _ hv1
          have := Nat.le_mul_of_pos_right C_ce this; omega))
      have h4 : 3 * 2 ^ (C_ce * (ell + 1) ^ d_m2) ≤ 2 ^ ((C_ce + 3) * (ell + 1) ^ d_m2) := by
        have h3p : 3 ≤ 2 ^ (3 * (ell + 1) ^ d_m2) := le_trans (by decide : 3 ≤ 2 ^ 3)
          (Nat.pow_le_pow_right (by decide)
            (by have : 1 ≤ (ell + 1) ^ d_m2 := Nat.one_le_pow _ _ hv1; omega))
        calc 3 * 2 ^ (C_ce * (ell + 1) ^ d_m2)
            ≤ 2 ^ (3 * (ell + 1) ^ d_m2) * 2 ^ (C_ce * (ell + 1) ^ d_m2) :=
              Nat.mul_le_mul_right _ h3p
          _ = 2 ^ ((C_ce + 3) * (ell + 1) ^ d_m2) := by rw [← pow_add]; ring_nf
      have hbw' : w.baseScale ≤ 2 ^ pkt.2.2.1 := hbw
      rw [hmcap]; omega
    have hmraw : inputMetric raw ≤ 2 ^ (C_raw * (ell + 1) ^ d_m2) :=
      (raw_metric_le P x).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hP1))
    have hmcap_n : inputMetric cap ≤ 2 ^ ((C_bitsM + 1) * (ell + 1) ^ d_m2) := by
      refine (inputMetric_nat_le cap).trans ?_
      have hb : cap ≤ 2 ^ (C_bitsM * (ell + 1)) := hcap_hi.trans (bits_pow_le P bits x)
      have h1 : 1 ≤ 2 ^ (C_bitsM * (ell + 1)) := Nat.one_le_two_pow
      have h2 : 2 ^ (C_bitsM * (ell + 1)) + 1 ≤ 2 ^ ((C_bitsM + 1) * (ell + 1)) := by
        have hpow : 2 ^ (C_bitsM * (ell + 1)) + 2 ^ (C_bitsM * (ell + 1)) =
            2 ^ (C_bitsM * (ell + 1) + 1) := by rw [pow_succ]; ring
        have hexp : C_bitsM * (ell + 1) + 1 ≤ (C_bitsM + 1) * (ell + 1) := by
          have : (C_bitsM + 1) * (ell + 1) = C_bitsM * (ell + 1) + (ell + 1) := by ring
          omega
        exact (by omega : 2 ^ (C_bitsM * (ell + 1)) + 1 ≤ 2 ^ (C_bitsM * (ell + 1) + 1)).trans
          (Nat.pow_le_pow_right (by decide) hexp)
      exact (by omega : cap + 1 ≤ 2 ^ (C_bitsM * (ell + 1)) + 1).trans
        (h2.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hP1)))
    have hout_pow : outCap Rpub ≤ 2 ^ (1400 * (ell + 1)) := by
      unfold outCap
      have h2R : 2 * Rpub + 2 ≤ 2 ^ (2 * (ell + 1)) := by
        have h1 : Rpub + 2 ≤ 2 ^ (ell + 1) := hR2pow
        have h2 : 2 * Rpub + 2 ≤ 2 * (Rpub + 2) := by omega
        have h3 : 2 * 2 ^ (ell + 1) = 2 ^ (ell + 2) := by rw [pow_succ']; ring
        exact (h2.trans (Nat.mul_le_mul_left 2 h1)).trans
          (h3.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
      calc (2 * Rpub + 2) ^ 700 ≤ (2 ^ (2 * (ell + 1))) ^ 700 := Nat.pow_le_pow_left h2R 700
        _ = 2 ^ (1400 * (ell + 1)) := by rw [← pow_mul]; ring_nf
    have hparts_m : ∀ (ls : List Parts), ls.length ≤ Rpub →
        (∀ p ∈ ls, p.1 ≤ outCap Rpub ∧ p.2 ≤ outCap Rpub) →
        inputMetric ls ≤ 2 ^ (1420 * (ell + 1) ^ d_m2) := by
      intro ls hls hb
      have h1 := inputMetric_list_le ls (2 * outCap Rpub + 2) fun p hp =>
        inputMetric_parts_le p (outCap Rpub) (hb p hp).1 (hb p hp).2
      have hR_pow' : Rpub ≤ 2 ^ (ell + 1) := by
        have h1 : Rpub + 2 ≤ 2 ^ (ell + 1) := hR2pow; omega
      have hlen_p : ls.length ≤ 2 ^ (ell + 1) := hls.trans hR_pow'
      have h2 : 2 * outCap Rpub + 2 ≤ 2 ^ (1402 * (ell + 1)) := by
        have : 2 ≤ 2 ^ (1400 * (ell + 1)) :=
          le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
        have : 3 * 2 ^ (1400 * (ell + 1)) ≤ 2 ^ (1402 * (ell + 1)) := by
          calc 3 * 2 ^ (1400 * (ell + 1))
              ≤ 2 ^ (2 * (ell + 1)) * 2 ^ (1400 * (ell + 1)) :=
                Nat.mul_le_mul_right _ (le_trans (by decide : 3 ≤ 2 ^ 2)
                  (Nat.pow_le_pow_right (by decide) (by omega)))
            _ = 2 ^ (1402 * (ell + 1)) := by rw [← pow_add]; ring_nf
        omega
      have h3 : ls.length * (2 * outCap Rpub + 2) + ls.length + 1 ≤ 2 ^ (1420 * (ell + 1)) := by
        have hm := Nat.mul_le_mul hlen_p h2
        rw [← pow_add] at hm
        have ha : (ell + 1) + 1402 * (ell + 1) = 1403 * (ell + 1) := by ring
        rw [ha] at hm
        have hsmall : ls.length + 1 ≤ 2 ^ (1403 * (ell + 1)) := by
          have : 2 ^ (ell + 1) + 1 ≤ 2 ^ (1403 * (ell + 1)) := by
            have : 1 ≤ 2 ^ (ell + 1) := Nat.one_le_two_pow
            have : 2 ^ (ell + 1) + 2 ^ (ell + 1) = 2 ^ (ell + 2) := by rw [pow_succ]; ring
            have : ell + 2 ≤ 1403 * (ell + 1) := by omega
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) this
            omega
          omega
        have hdbl : 2 ^ (1403 * (ell + 1)) + 2 ^ (1403 * (ell + 1)) ≤ 2 ^ (1420 * (ell + 1)) := by
          rw [← two_mul, ← pow_succ']
          apply Nat.pow_le_pow_right (by decide)
          omega
        omega
      exact (h1.trans h3).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hP1))
    have hRdims := P.R_dims x
    have hmfl := hparts_m fl (by omega) hfl_b
    have hmpr := hparts_m pr (by omega) hpr_b
    have hc1 := inputMetric_prod_le w (raw, cap, fl, pr)
    have hc2 := inputMetric_prod_le raw (cap, fl, pr)
    have hc3 := inputMetric_prod_le cap (fl, pr)
    have hc4 := inputMetric_prod_le fl pr
    have hM_le : ∀ k, k ≤ C_ce + C_raw + C_bitsM + 1450 →
        2 ^ (k * (ell + 1) ^ d_m2) ≤ 2 ^ ((C_m2 - 10) * (ell + 1) ^ d_m2) := fun k hk =>
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by dsimp only [C_m2]; omega))
    have h5x : 5 * 2 ^ ((C_m2 - 10) * (ell + 1) ^ d_m2) ≤ 2 ^ (C_m2 * (ell + 1) ^ d_m2) := by
      have h5 : 5 ≤ 2 ^ (10 * (ell + 1) ^ d_m2) := le_trans (by decide : 5 ≤ 2 ^ 10)
        (Nat.pow_le_pow_right (by decide)
          (by have : 1 ≤ (ell + 1) ^ d_m2 := Nat.one_le_pow _ _ hv1; omega))
      calc 5 * 2 ^ ((C_m2 - 10) * (ell + 1) ^ d_m2)
          ≤ 2 ^ (10 * (ell + 1) ^ d_m2) * 2 ^ ((C_m2 - 10) * (ell + 1) ^ d_m2) :=
            Nat.mul_le_mul_right _ h5
        _ = 2 ^ ((10 + (C_m2 - 10)) * (ell + 1) ^ d_m2) := by rw [← pow_add]; ring_nf
        _ = 2 ^ (C_m2 * (ell + 1) ^ d_m2) := by
            have : 10 ≤ C_m2 := by dsimp only [C_m2]; omega
            rw [Nat.add_sub_cancel' this]
    have ha1 := hmw.trans (hM_le _ (by omega))
    have ha2 := hmraw.trans (hM_le _ (by omega))
    have ha3 := hmcap_n.trans (hM_le _ (by omega))
    have ha4 := hmfl.trans (hM_le _ (by omega))
    have ha5 := hmpr.trans (hM_le _ (by omega))
    change inputMetric (w, raw, cap, fl, pr) ≤ _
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
    calc (Cg2 + 2 * dg2 + 2) * (C_m2 * (ell + 1) ^ d_m2 + 1)
        ≤ (Cg2 + 2 * dg2 + 2) * ((C_m2 + 1) * (ell + 1) ^ d_m2) := Nat.mul_le_mul_left _ h2
      _ = (Cg2 + 2 * dg2 + 2) * (C_m2 + 1) * (ell + 1) ^ d_m2 := by ring
  -- Bound `k2 + maxMem2 + maxTape2 + (Code.encode y2).length ≤ T2`
  have hT2_le : k2 + maxMem2 + maxTape2 + (Code.encode (Value := ℕ) y2).length ≤ T2 := by
    refine hcost2.trans ?_
    have hwr2 : WR2.plan.cost z2 =
        1 + P.frontRegion.plan.cost (raw, cap) + 1 +
        R2.plan.cost (ci'.toParsed Rpub, w, ci'.store, fl, pr) := by
      dsimp only [WR2]; rw [wideStage2Region_cost]; dsimp only [z2, raw]
      rw [P.front_eq x cap hcap_min]; rfl
    rw [hwr2]
    let U := (raw.length + cap + 1) * (ell + 1) ^ cfg.d_T2
    have hU_sz : PublicInput.size x ≤ raw.length + cap + 1 := by omega
    have hfc_le : P.frontRegion.plan.cost (raw, cap) ≤ 2 * P.C_front * U := by
      refine (P.front_cost x cap).trans ?_
      have hs : PublicInput.size x + 1 ≤ 2 * (raw.length + cap + 1) := by omega
      have hp : (ell + 1) ^ P.d_front ≤ (ell + 1) ^ cfg.d_T2 :=
        Nat.pow_le_pow_right (Nat.succ_pos ell) (by rw [hcfg_T2.1]; exact le_max_left _ _)
      calc P.C_front * (PublicInput.size x + 1) * (ell + 1) ^ P.d_front
          ≤ P.C_front * (2 * (raw.length + cap + 1)) * (ell + 1) ^ cfg.d_T2 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) hp
        _ = 2 * P.C_front * U := by dsimp only [U]; ring
    let T_q2 := P.C_eval * (ci'.Tbase + 1) * ((2 * C2 * C_sm + 1) * (ell + 1)) ^ P.d_eval
    have hTq2 : ∀ W b, W ≤ C2 * w.smallSum → b ≤ C2 * w.smallSum → ci'.queryWork W b ≤ T_q2 := by
      intro W b hW hb
      refine (P.queryWork_le x W b).trans ?_
      apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
      have h1 : W ≤ C2 * C_sm * (ell + 1) :=
        hW.trans ((Nat.mul_le_mul_left C2 hsm).trans_eq (Nat.mul_assoc _ _ _).symm)
      have h2 : b ≤ C2 * C_sm * (ell + 1) :=
        hb.trans ((Nat.mul_le_mul_left C2 hsm).trans_eq (Nat.mul_assoc _ _ _).symm)
      have hdist : (2 * C2 * C_sm + 1) * (ell + 1) =
          C2 * C_sm * (ell + 1) + C2 * C_sm * (ell + 1) + (ell + 1) := by ring
      change b + W + (ell + 1) ≤ _; omega
    have hr2_raw := hR2 ci' hm Rpub (P.R_two x) (P.R_dims x) (P.R_curv x)
      (coreWithW₀_implements P x) a A_setup C_w w hSV fl pr T_q2 hTq2
    have hTq2_b : 1 + T_q2 ≤ (Q2 + 1) * (1 + ci'.Tbase) * (ell + 1) ^ P.d_eval := by
      dsimp only [T_q2, Q2]; rw [mul_pow]
      have h1 : 1 ≤ (1 + ci'.Tbase) * (ell + 1) ^ P.d_eval :=
        Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (Nat.succ_pos ell))
      have h2 : P.C_eval * (ci'.Tbase + 1) * ((2 * C2 * C_sm + 1) ^ P.d_eval * (ell + 1) ^ P.d_eval) =
          (P.C_eval * (2 * C2 * C_sm + 1) ^ P.d_eval) * (1 + ci'.Tbase) * (ell + 1) ^ P.d_eval := by ring
      have h3 : (P.C_eval * (2 * C2 * C_sm + 1) ^ P.d_eval + 1 + 1) * (1 + ci'.Tbase) * (ell + 1) ^ P.d_eval =
          (P.C_eval * (2 * C2 * C_sm + 1) ^ P.d_eval) * (1 + ci'.Tbase) * (ell + 1) ^ P.d_eval +
          2 * ((1 + ci'.Tbase) * (ell + 1) ^ P.d_eval) := by ring
      omega
    have hK_T : ci'.K * (1 + ci'.Tbase) ≤ P.C_size * PublicInput.size x := by
      have hdom := P.size_dom x
      dsimp only at hdom; unfold solverSize at hdom
      have hD : 1 ≤ (ci'.Lnum + ci'.Lden - 1) / ci'.Lden :=
        (Nat.le_div_iff_mul_le ci'.Lden_pos).mpr (by have := ci'.L_one_le; omega)
      have hsq : 1 ≤ Nat.sqrt (ci'.net.U / ci'.net.eps) + 1 := Nat.succ_pos _
      have h1 : ci'.K * (1 + ci'.Tbase) ≤
          (ci'.net.n + ci'.net.m * ci'.arity ^ 2 * (ci'.arity ^ 2 + ci'.Tbase) +
            ci'.K * (1 + ci'.Tbase) + 1) *
          ((ci'.Lnum + ci'.Lden - 1) / ci'.Lden) * (Nat.sqrt (ci'.net.U / ci'.net.eps) + 1) := by
        have ha : ci'.K * (1 + ci'.Tbase) ≤
            ci'.net.n + ci'.net.m * ci'.arity ^ 2 * (ci'.arity ^ 2 + ci'.Tbase) +
            ci'.K * (1 + ci'.Tbase) + 1 := by omega
        exact ha.trans ((Nat.le_mul_of_pos_right _ hD).trans (Nat.le_mul_of_pos_right _ hsq))
      exact h1.trans hdom
    have hr2_le : R2.plan.cost (ci'.toParsed Rpub, w, ci'.store, fl, pr) ≤
        C2 * (4 * (Q2 + 1) * P.C_size + 5) * C_sm ^ e2 * U := by
      refine hr2_raw.trans ?_
      have hKT : ci'.K * (1 + T_q2) ≤ (Q2 + 1) * P.C_size * PublicInput.size x * (ell + 1) ^ P.d_eval := by
        calc ci'.K * (1 + T_q2)
            ≤ ci'.K * ((Q2 + 1) * (1 + ci'.Tbase) * (ell + 1) ^ P.d_eval) :=
              Nat.mul_le_mul_left _ hTq2_b
          _ = (Q2 + 1) * (ci'.K * (1 + ci'.Tbase)) * (ell + 1) ^ P.d_eval := by ring
          _ ≤ (Q2 + 1) * (P.C_size * PublicInput.size x) * (ell + 1) ^ P.d_eval :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK_T)
          _ = (Q2 + 1) * P.C_size * PublicInput.size x * (ell + 1) ^ P.d_eval := by ring
      have hlin3 : ci'.net.n + ci'.net.m + ci'.J + fl.length + pr.length + 1 ≤
          3 * P.C_size * PublicInput.size x * (ell + 1) ^ P.d_eval := by
        have h1 : ci'.net.n + ci'.net.m + ci'.J + fl.length + pr.length + 1 ≤
            3 * (P.C_size * PublicInput.size x) := by
          change (P.core x).net.n + (P.core x).net.m + (P.core x).J + fl.length + pr.length + 1 ≤ _
          omega
        exact h1.trans (by
          rw [← Nat.mul_assoc]
          exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos ell)))
      have hsum_in : ci'.net.n + ci'.net.m + ci'.J + ci'.K * (1 + T_q2) +
          fl.length + pr.length + 1 ≤
          (4 * (Q2 + 1) * P.C_size + 5) * PublicInput.size x * (ell + 1) ^ P.d_eval := by
        have h3Q : 3 * P.C_size * PublicInput.size x * (ell + 1) ^ P.d_eval ≤
            3 * (Q2 + 1) * P.C_size * PublicInput.size x * (ell + 1) ^ P.d_eval := by
          have h3p : 3 * P.C_size ≤ 3 * (Q2 + 1) * P.C_size :=
            calc 3 * P.C_size = 3 * 1 * P.C_size := by ring
              _ ≤ 3 * (Q2 + 1) * P.C_size :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (Nat.succ_pos Q2))
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3p)
        have hdist : (4 * (Q2 + 1) * P.C_size + 5) * PublicInput.size x * (ell + 1) ^ P.d_eval =
            3 * (Q2 + 1) * P.C_size * PublicInput.size x * (ell + 1) ^ P.d_eval +
            (Q2 + 1) * P.C_size * PublicInput.size x * (ell + 1) ^ P.d_eval +
            5 * PublicInput.size x * (ell + 1) ^ P.d_eval := by ring
        omega
      have hsm_p : w.smallSum ^ e2 ≤ C_sm ^ e2 * (ell + 1) ^ e2 := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left hsm e2
      have hd_le : P.d_eval + e2 ≤ cfg.d_T2 := by rw [hcfg_T2.1]; exact le_max_right _ _
      calc C2 * (ci'.net.n + ci'.net.m + ci'.J + ci'.K * (1 + T_q2) + fl.length + pr.length + 1) *
            w.smallSum ^ e2
          ≤ C2 * ((4 * (Q2 + 1) * P.C_size + 5) * PublicInput.size x * (ell + 1) ^ P.d_eval) *
            (C_sm ^ e2 * (ell + 1) ^ e2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hsum_in) hsm_p
        _ = C2 * (4 * (Q2 + 1) * P.C_size + 5) * C_sm ^ e2 *
            (PublicInput.size x * (ell + 1) ^ (P.d_eval + e2)) := by rw [pow_add]; ring
        _ ≤ C2 * (4 * (Q2 + 1) * P.C_size + 5) * C_sm ^ e2 * U :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hU_sz
              (Nat.pow_le_pow_right (Nat.succ_pos ell) hd_le))
    have hz2_len : (Code.encode (Value := ℕ) z2).length ≤ (4 * P.C_size + 25) * U := by
      dsimp only [z2]
      rw [← stage2Payload_eq_encode]
      unfold stage2Payload stage2PayloadLen
      rw [Coordinates.length_tabulate]
      have h1 : 20 + raw.length + 2 * fl.length + 2 * pr.length ≤
          25 * (raw.length + cap + 1) + 4 * (P.C_size * PublicInput.size x) := by omega
      have h2 : 4 * (P.C_size * PublicInput.size x) ≤ 4 * P.C_size * (raw.length + cap + 1) := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hU_sz
      have h3 : (4 * P.C_size + 25) * (raw.length + cap + 1) =
          4 * P.C_size * (raw.length + cap + 1) + 25 * (raw.length + cap + 1) := by ring
      have h4 : 20 + raw.length + 2 * fl.length + 2 * pr.length ≤
          (4 * P.C_size + 25) * (raw.length + cap + 1) := by omega
      exact h4.trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow cfg.d_T2 (ell + 1) (Nat.succ_pos ell)))
        |>.trans_eq (by dsimp only [U]; ring)
    have h4_le : 4 ≤ 25 * U := by
      have : 1 ≤ U := Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow _ _ (Nat.succ_pos ell))
      omega
    have hsum : 1 + P.frontRegion.plan.cost (raw, cap) + 1 +
        R2.plan.cost (ci'.toParsed Rpub, w, ci'.store, fl, pr) +
        (Code.encode (Value := ℕ) z2).length + 1 + 1 ≤
        (2 * P.C_front + C2 * (4 * (Q2 + 1) * P.C_size + 5) * C_sm ^ e2 +
          4 * P.C_size + 50) * U := by
      have hdist : (2 * P.C_front + C2 * (4 * (Q2 + 1) * P.C_size + 5) * C_sm ^ e2 +
          4 * P.C_size + 50) * U =
          2 * P.C_front * U + C2 * (4 * (Q2 + 1) * P.C_size + 5) * C_sm ^ e2 * U +
          (4 * P.C_size + 25) * U + 25 * U := by ring
      omega
    calc K2 * (1 + P.frontRegion.plan.cost (raw, cap) + 1 +
          R2.plan.cost (ci'.toParsed Rpub, w, ci'.store, fl, pr) +
          (Code.encode (Value := ℕ) z2).length + 1 + 1)
        ≤ K2 * ((2 * P.C_front + C2 * (4 * (Q2 + 1) * P.C_size + 5) * C_sm ^ e2 +
          4 * P.C_size + 50) * U) := Nat.mul_le_mul_left K2 hsum
      _ = (K2 * (2 * P.C_front + C2 * (4 * (Q2 + 1) * P.C_size + 5) * C_sm ^ e2 +
          4 * P.C_size + 50)) * U := by ring
      _ ≤ cfg.C_T2 * U := Nat.mul_le_mul_right U (by dsimp only [Q2]; rw [hcfg_T2.2]; omega)
      _ = T2 := by dsimp only [T2, StageCfg.T2, U]; ring
  -- Replay Stage 2 wide VM via `replay_wide_exact`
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
  dsimp only [out2]
  rw [hcfg_p2]
  have htape2 : ∀ j < T2, VM.image T2 stf (16 + j) = stf.tape j := fun j hj =>
    VM.read_tape T2 stf hj
  refine ⟨readStage2_flag_tape hbank2 y2 hroom2_le hval2 htape2 hpost2, fun hcap2 => ?_⟩
  have hfl2 : y2.2.2.1.length ≤ outCap Rpub := hcap2 _ (by rw [code_stage2]; simp [s2Packet])
  have hpr2 : y2.2.2.2.length ≤ outCap Rpub := hcap2 _ (by rw [code_stage2]; simp [s2Packet])
  rw [readStage2_tape hbank2 y2 hroom2_le hval2 htape2 hpost2 hfl2 hpr2,
    clippedStage2_eq y2 (outCap Rpub) hcap2]

private theorem stage1_good_replay_cap {α : Type} [PublicInput α] {Store : Type}
    [Layout Store] [Code Store ℕ] [Loader Store] [Layout.MetricBound Store]
    [ClonePlan Store] [RawMetricPlan.Measure Store]
    (P : CoreProvider α Store)
    (bits : Budget)
    (a A_setup C_w C_sm C_ce d_ce C1 e1 K1 Cg1 dg1 : ℕ)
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
          (∀ (bs : List (Fin 2)), tapeNeed ≤ bs.length → goodTape bs →
            ∀ (T_q : ℕ),
              (∀ W b, W ≤ C1 * w.smallSum → b ≤ C1 * w.smallSum → ci.queryWork W b ≤ T_q) →
              let xs := bs.map Fin.val
              let inp : Stage1Input Store := (ci.toParsed Rpub, w, ci.store, xs)
              C1 * (inputMetric (ci.toParsed Rpub, ci.store, xs) + w.baseScale) ^ e1 ≤ w.metricCap →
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
    (hcfg_reps : ∀ ell, (materializeSeeds (cfg.pkt ell)).reps = a * ell + 15 * ell + 2)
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
      ∀ x : WideStage1Raw,
        ∃ (y : Stage1Output) (final : NatState) (steps width maxMem maxTape : ℕ),
          y = wideStage1Fn P.front (fun inp =>
            let dec := Loop.output P.evaluator (compiledRefine P.evaluator setupBuild) (wideStartup inp)
            if dec.1 = 2 then (1, dec.2.1) else (0, emptyReply)) x ∧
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
    (cap : ℕ) (hcap_min : P.minTape x ≤ cap)
    (hcap_sz : PublicInput.size x ≤ cap) (hcap_hi : cap ≤ bits.eval x)
    (hcap_need : C1 * (a + 18) * C_sm ^ e1 *
      solverSize (P.core x).net.n (P.core x).net.m (P.core x).K (P.core x).arity (P.core x).Tbase
        (((P.core x).Lnum + (P.core x).Lden - 1) / (P.core x).Lden)
        (P.core x).net.U (P.core x).net.eps * (Nat.clog 2 (PublicInput.R x) + 1) ^ (e1 + 1) ≤ cap)
    (hSV : SeedsValid a A_setup C_w (PublicInput.R x) (coreWithW₀ P x).κ (coreWithW₀ P x).W₀
      (materializeSeeds (cfg.pkt (Nat.clog 2 (PublicInput.R x)))))
    (hsm : (materializeSeeds (cfg.pkt (Nat.clog 2 (PublicInput.R x)))).smallSum ≤
      C_sm * (Nat.clog 2 (PublicInput.R x) + 1))
    (hce : (cfg.pkt (Nat.clog 2 (PublicInput.R x))).2.2.1 ≤
      C_ce * (Nat.clog 2 (PublicInput.R x) + 1) ^ d_ce)
    (hbw : (materializeSeeds (cfg.pkt (Nat.clog 2 (PublicInput.R x)))).baseScale ≤
      2 ^ (cfg.pkt (Nat.clog 2 (PublicInput.R x))).2.2.1)
    (hcap_ok : ∀ (xs : List ℕ), xs.length = cap → (∀ b ∈ xs, b < 2) →
      C1 * (inputMetric ((P.core x).toParsed (PublicInput.R x), (P.core x).store, xs) +
        (materializeSeeds (cfg.pkt (Nat.clog 2 (PublicInput.R x)))).baseScale) ^ e1 ≤
        (materializeSeeds (cfg.pkt (Nat.clog 2 (PublicInput.R x)))).metricCap) :
    let Rpub := PublicInput.R x
    let ell := Nat.clog 2 Rpub
    let raw := Code.encode (Value := ℕ) (PublicInput.encode x)
    let pkt := cfg.pkt ell
    let w := materializeSeeds pkt
    ∃ goodTape : List (Fin 2) → Prop,
      ENNReal.ofReal (tapeFraction cap
        (fun bs => ¬ goodTape (bs.map fun b => if b then 1 else 0)) : ℝ) ≤
        ENNReal.ofReal (1 / (Rpub : ℝ) ^ a) ∧
      ∀ (bs : List (Fin 2)), bs.length = cap → goodTape bs →
        let xs := bs.map Fin.val
        let out1 := stage1SimFn cfg ((cfg.L1 ell, cfg.T1 raw.length xs.length ell, outCap Rpub),
          pkt, raw, xs)
        out1.1 = 1 ∧
        out1.2.2.1.length = (P.core x).net.m ∧
        out1.2.2.2.1.length ≤ (P.core x).net.n ∧
        Exit.flag (Exit.exitRun P.evaluator
          (wideCheckPrep ((P.core x).toParsed Rpub, w, (P.core x).store,
            out1.2.2.1, out1.2.2.2.1))).2 = 1 := by
  intro Rpub ell raw pkt w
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
  obtain ⟨_, hS1, _, _, _, _⟩ := core_size_bounds P x
  have hmcap : w.metricCap = 2 ^ pkt.2.2.1 := mat_metricCap pkt
  let g : ArcRowsWords.Input :=
    (ci'.net.n, ci'.net.m, List.ofFn fun e => ((ci'.net.tail e).val, (ci'.net.head e).val))
  obtain ⟨_, _, num, _, hcol, _⟩ := collapse_spec ci'.inst.G hm
  obtain ⟨tapeNeed, goodTape, htape, hfrac, hgood⟩ :=
    hR1 a ci' hm Rpub (P.R_two x) (P.R_dims x) (P.R_curv x) (coreWithW₀_implements P x)
      w hSV num hcol
  have hreps : w.reps + 1 ≤ (a + 18) * (ell + 1) := by
    rw [hcfg_reps ell]
    have : (a + 18) * (ell + 1) = a * ell + 18 * ell + a + 18 := by ring
    omega
  have htape_le : tapeNeed ≤ cap := by
    refine htape.trans ?_
    set I := ci'.inst.joinWith ci'.net.startFlow num
    have hIn : I.n ≤ ci'.net.n := ci'.inst.G.joinedWith_size num hm
    have har1 : 1 ≤ ci'.arity := le_max_left _ _
    have hlin : I.n + I.m * ci'.arity + I.K + 1 ≤
        ci'.net.n + ci'.net.m * ci'.arity ^ 2 * (ci'.arity ^ 2 + ci'.Tbase) +
          ci'.K * (1 + ci'.Tbase) + 1 := by
      have har2 : 1 ≤ ci'.arity ^ 2 := Nat.one_le_pow 2 _ har1
      have hm1 : ci'.arity ≤ ci'.arity ^ 2 * (ci'.arity ^ 2 + ci'.Tbase) :=
        calc ci'.arity ≤ ci'.arity * ci'.arity := Nat.le_mul_of_pos_right _ har1
          _ = ci'.arity ^ 2 := (sq ci'.arity).symm
          _ ≤ ci'.arity ^ 2 * (ci'.arity ^ 2 + ci'.Tbase) :=
            Nat.le_mul_of_pos_right _ (by omega)
      have hm2 : I.m * ci'.arity ≤ ci'.net.m * (ci'.arity ^ 2 * (ci'.arity ^ 2 + ci'.Tbase)) :=
        Nat.mul_le_mul_left ci'.net.m hm1
      have hK1 : I.K ≤ ci'.K * (1 + ci'.Tbase) := Nat.le_mul_of_pos_right _ (by omega)
      rw [Nat.mul_assoc ci'.net.m]; omega
    have hsz : (I.n + I.m * ci'.arity + I.K + 1) * ((ci'.Lnum + ci'.Lden - 1) / ci'.Lden) *
        (Nat.sqrt (ci'.net.U / ci'.net.eps) + 1) ≤
        solverSize ci'.net.n ci'.net.m ci'.K ci'.arity ci'.Tbase
          ((ci'.Lnum + ci'.Lden - 1) / ci'.Lden) ci'.net.U ci'.net.eps :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlin)
    have hsm_p : (w.ell + w.unit + w.kappaBits + w.widthBase + 1) ^ e1 ≤
        C_sm ^ e1 * (ell + 1) ^ e1 := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hsm e1
    calc C1 * (w.reps + 1) * (I.n + I.m * ci'.arity + I.K + 1) *
          ((ci'.Lnum + ci'.Lden - 1) / ci'.Lden) *
          (Nat.sqrt (ci'.net.U / ci'.net.eps) + 1) *
          (w.ell + w.unit + w.kappaBits + w.widthBase + 1) ^ e1
        = C1 * (w.reps + 1) *
          ((I.n + I.m * ci'.arity + I.K + 1) * ((ci'.Lnum + ci'.Lden - 1) / ci'.Lden) *
            (Nat.sqrt (ci'.net.U / ci'.net.eps) + 1)) *
          (w.ell + w.unit + w.kappaBits + w.widthBase + 1) ^ e1 := by ring
      _ ≤ C1 * ((a + 18) * (ell + 1)) *
            (solverSize ci'.net.n ci'.net.m ci'.K ci'.arity ci'.Tbase
              ((ci'.Lnum + ci'.Lden - 1) / ci'.Lden) ci'.net.U ci'.net.eps) *
            (C_sm ^ e1 * (ell + 1) ^ e1) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hreps) hsz) hsm_p
      _ = C1 * (a + 18) * C_sm ^ e1 *
            solverSize (P.core x).net.n (P.core x).net.m (P.core x).K (P.core x).arity
              (P.core x).Tbase (((P.core x).Lnum + (P.core x).Lden - 1) / (P.core x).Lden)
              (P.core x).net.U (P.core x).net.eps * (ell + 1) ^ (e1 + 1) := by
          dsimp only [ci', coreWithW₀, CoreInstance.arity]; rw [pow_succ]; ring
      _ ≤ cap := hcap_need
  refine ⟨goodTape, hfrac cap htape_le, fun bs hbs hgb => ?_⟩
  let xs := bs.map Fin.val
  have hxs_len : xs.length = cap := by simp [xs, hbs]
  have hxs_bits : ∀ b ∈ xs, b < 2 := fun b hb => by
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb; exact c.isLt
  let T_q1 := P.C_eval * (ci'.Tbase + 1) * ((2 * C1 * C_sm + 1) * (ell + 1)) ^ P.d_eval
  have hTq1 : ∀ W b, W ≤ C1 * w.smallSum → b ≤ C1 * w.smallSum → ci'.queryWork W b ≤ T_q1 := by
    intro W b hW hb
    refine (P.queryWork_le x W b).trans ?_
    apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
    have h1 : W ≤ C1 * C_sm * (ell + 1) :=
      hW.trans ((Nat.mul_le_mul_left C1 hsm).trans_eq (Nat.mul_assoc _ _ _).symm)
    have h2 : b ≤ C1 * C_sm * (ell + 1) :=
      hb.trans ((Nat.mul_le_mul_left C1 hsm).trans_eq (Nat.mul_assoc _ _ _).symm)
    have hdist : (2 * C1 * C_sm + 1) * (ell + 1) =
        C1 * C_sm * (ell + 1) + C1 * C_sm * (ell + 1) + (ell + 1) := by ring
    change b + W + (ell + 1) ≤ _; omega
  obtain ⟨hout1_fl, hexit1_fl, ⟨x1, hx1_eq, hstat1, hpar1, hcol1⟩, hR1_cost⟩ :=
    hgood bs (by omega) hgb T_q1 hTq1 (hcap_ok xs hxs_len hxs_bits)
  let z1 : WideStage1Raw := (w, raw, xs)
  obtain ⟨y1, stf, k1, W1, maxMem1, maxTape1, hy1, hrun1, hcost1, hW1, hW1_pos,
    hinit1, hroom1, hpost1⟩ := hex1 z1
  have hy1_eq : y1 = f1 (ci'.toParsed Rpub, w, ci'.store, xs) := by
    rw [hy1]; unfold wideStage1Fn; dsimp only [z1, raw]
    rw [hxs_len, P.front_eq x cap hcap_min]; rfl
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
          have : 1 ≤ (ell + 1) ^ d_m1 := Nat.one_le_pow _ _ hv1
          have := Nat.le_mul_of_pos_right C_ce this; omega))
      have h4 : 3 * 2 ^ (C_ce * (ell + 1) ^ d_m1) ≤ 2 ^ ((C_ce + 3) * (ell + 1) ^ d_m1) := by
        have h3p : 3 ≤ 2 ^ (3 * (ell + 1) ^ d_m1) := le_trans (by decide : 3 ≤ 2 ^ 3)
          (Nat.pow_le_pow_right (by decide)
            (by have : 1 ≤ (ell + 1) ^ d_m1 := Nat.one_le_pow _ _ hv1; omega))
        calc 3 * 2 ^ (C_ce * (ell + 1) ^ d_m1)
            ≤ 2 ^ (3 * (ell + 1) ^ d_m1) * 2 ^ (C_ce * (ell + 1) ^ d_m1) :=
              Nat.mul_le_mul_right _ h3p
          _ = 2 ^ ((C_ce + 3) * (ell + 1) ^ d_m1) := by rw [← pow_add]; ring_nf
      have hbw' : w.baseScale ≤ 2 ^ pkt.2.2.1 := hbw
      rw [hmcap]; omega
    have hmraw : inputMetric raw ≤ 2 ^ (C_raw * (ell + 1) ^ d_m1) :=
      (raw_metric_le P x).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hP1))
    have hmxs : inputMetric xs ≤ 2 ^ ((C_bitsM + 2) * (ell + 1) ^ d_m1) := by
      refine (inputMetric_listNat_le xs 2 fun b hb => (hxs_bits b hb).le).trans ?_
      rw [hxs_len]
      have h1 : cap ≤ 2 ^ (C_bitsM * (ell + 1)) := hcap_hi.trans (bits_pow_le P bits x)
      have h3 : 3 ≤ 2 ^ (C_bitsM * (ell + 1)) := le_trans (by decide : 3 ≤ 2 ^ 2)
        (Nat.pow_le_pow_right (by decide) (by
          have hpos : 0 < ell + 1 := Nat.succ_pos ell
          have : 2 ≤ C_bitsM := by dsimp only [C_bitsM]; omega
          have := Nat.le_mul_of_pos_right C_bitsM hpos; omega))
      have h2 : 2 ^ (C_bitsM * (ell + 1)) + 2 ^ (C_bitsM * (ell + 1)) ≤
          2 ^ ((C_bitsM + 2) * (ell + 1)) := by
        rw [← two_mul, ← pow_succ']
        apply Nat.pow_le_pow_right (by decide)
        have : (C_bitsM + 2) * (ell + 1) = C_bitsM * (ell + 1) + 2 * (ell + 1) := by ring
        omega
      exact (by omega : cap + 2 + 1 ≤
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
      calc 3 * 2 ^ ((C_m1 - 5) * (ell + 1) ^ d_m1)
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
    calc (Cg1 + 2 * dg1 + 2) * (C_m1 * (ell + 1) ^ d_m1 + 1)
        ≤ (Cg1 + 2 * dg1 + 2) * ((C_m1 + 1) * (ell + 1) ^ d_m1) := Nat.mul_le_mul_left _ h2
      _ = (Cg1 + 2 * dg1 + 2) * (C_m1 + 1) * (ell + 1) ^ d_m1 := by ring
  -- Bound `k1 + maxMem1 + maxTape1 + (Code.encode y1).length ≤ T1`
  have hT1_le : k1 + maxMem1 + maxTape1 +
      (Code.encode (Value := ℕ) (f1 (ci'.toParsed Rpub, w, ci'.store, xs))).length ≤ T1 := by
    refine hcost1.trans ?_
    have hwr1 : WR1.plan.cost z1 =
        1 + P.frontRegion.plan.cost (raw, cap) + 1 +
        R1.plan.cost (ci'.toParsed Rpub, w, ci'.store, xs) := by
      dsimp only [WR1]; rw [wideStage1Region_cost]; dsimp only [z1, raw]
      rw [hxs_len, P.front_eq x cap hcap_min]; rfl
    rw [hwr1]
    let U := (raw.length + xs.length + 1) * (ell + 1) ^ cfg.d_T1
    have hU_sz : PublicInput.size x ≤ raw.length + xs.length + 1 := by rw [hxs_len]; omega
    have hfc_le : P.frontRegion.plan.cost (raw, cap) ≤ 2 * P.C_front * U := by
      refine (P.front_cost x cap).trans ?_
      have hs : PublicInput.size x + 1 ≤ 2 * (raw.length + xs.length + 1) := by omega
      have hp : (ell + 1) ^ P.d_front ≤ (ell + 1) ^ cfg.d_T1 :=
        Nat.pow_le_pow_right (Nat.succ_pos ell) (by rw [hcfg_T1.1]; omega)
      calc P.C_front * (PublicInput.size x + 1) * (ell + 1) ^ P.d_front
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
        calc P.C_front * (PublicInput.size x + 1) * (ell + 1) ^ P.d_front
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
      dsimp only [T_q1, Q1]; rw [mul_pow]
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
      dsimp only [T_q1, Q1]; rw [mul_pow]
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
          calc ci'.net.m * ci'.arity ^ 2 * (ci'.arity ^ 2 + T_q1)
              ≤ ci'.net.m * ci'.arity ^ 2 * ((Q1 + 1) * (ci'.arity ^ 2 + ci'.Tbase) * (ell + 1) ^ P.d_eval) :=
                Nat.mul_le_mul_left _ hTq1_a
            _ = (Q1 + 1) * (ci'.net.m * ci'.arity ^ 2 * (ci'.arity ^ 2 + ci'.Tbase)) * (ell + 1) ^ P.d_eval := by ring
        have hb : ci'.K * (1 + T_q1) ≤
            (Q1 + 1) * (ci'.K * (1 + ci'.Tbase)) * (ell + 1) ^ P.d_eval := by
          calc ci'.K * (1 + T_q1) ≤ ci'.K * ((Q1 + 1) * (1 + ci'.Tbase) * (ell + 1) ^ P.d_eval) :=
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
      calc _ ≤ ((Q1 + 1) * (ci'.net.n + ci'.net.m * ci'.arity ^ 2 * (ci'.arity ^ 2 + ci'.Tbase) +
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
        rw [hSV.fuel_eq, hell_eq]; nlinarith only
      have hsm_p : w.smallSum ^ e1 ≤ C_sm ^ e1 * (ell + 1) ^ e1 := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left hsm e1
      let dA := max P.d_front P.d_eval
      have hmid : P.copyStore.plan.cost ci'.store + P.measureStore.plan.cost ci'.store +
          (ci'.net.n + (ci'.inst.joinWith ci'.net.startFlow num).m * ci'.arity ^ 2 *
            (ci'.arity ^ 2 + T_q1) + (ci'.inst.joinWith ci'.net.startFlow num).K * (1 + T_q1) + 1) *
            ((ci'.Lnum + ci'.Lden - 1) / ci'.Lden) * (Nat.sqrt (ci'.net.U / ci'.net.eps) + 1) + 1 ≤
          (4 * P.C_front + (Q1 + 1) * P.C_size + 2) * PublicInput.size x * (ell + 1) ^ dA := by
        have ha := hcp_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos ell)
          (le_max_left P.d_front P.d_eval)))
        have hb := hsol_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos ell)
          (le_max_right P.d_front P.d_eval)))
        have hc : 1 ≤ 2 * PublicInput.size x * (ell + 1) ^ dA := by
          have : 1 ≤ PublicInput.size x * (ell + 1) ^ dA :=
            Nat.mul_pos hS1 (Nat.one_le_pow _ _ (Nat.succ_pos ell))
          rw [Nat.mul_assoc]; omega
        have hdist : (4 * P.C_front + (Q1 + 1) * P.C_size + 2) * PublicInput.size x * (ell + 1) ^ dA =
            4 * P.C_front * PublicInput.size x * (ell + 1) ^ dA +
            (Q1 + 1) * P.C_size * PublicInput.size x * (ell + 1) ^ dA +
            2 * PublicInput.size x * (ell + 1) ^ dA := by ring
        dsimp only [dA] at hc hdist ⊢
        rw [Nat.succ_eq_add_one] at ha hb
        omega
      have hdA_le : dA + e1 + 1 ≤ cfg.d_T1 := by rw [hcfg_T1.1]; exact le_max_left _ _
      have hpart1 : C1 * (w.reps + 1) *
          (P.copyStore.plan.cost ci'.store + P.measureStore.plan.cost ci'.store +
            (ci'.net.n + (ci'.inst.joinWith ci'.net.startFlow num).m * ci'.arity ^ 2 *
              (ci'.arity ^ 2 + T_q1) + (ci'.inst.joinWith ci'.net.startFlow num).K * (1 + T_q1) + 1) *
            ((ci'.Lnum + ci'.Lden - 1) / ci'.Lden) * (Nat.sqrt (ci'.net.U / ci'.net.eps) + 1) + 1) *
          w.smallSum ^ e1 ≤
          (C1 * (a + 18) * (4 * P.C_front + (Q1 + 1) * P.C_size + 2) * C_sm ^ e1) * U := by
        calc _ ≤ C1 * ((a + 18) * (ell + 1)) *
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
        calc C1 * w.fuel * (xs.length + 1)
            ≤ C1 * (4000 * (ell + 1) ^ 2) * (2 * (raw.length + xs.length + 1)) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hfuel) hx1
          _ = (C1 * 4000 * 2) * ((raw.length + xs.length + 1) * (ell + 1) ^ 2) := by ring
          _ ≤ (C1 * 4000 * 2) * U :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos ell) h2))
      exact (Nat.add_le_add hpart1 hpart2).trans_eq (Nat.add_mul _ _ _).symm
    have hz1_len : (Code.encode (Value := ℕ) z1).length ≤ 25 * U := by
      dsimp only [z1]; rw [← stage1Payload_eq_encode]
      unfold stage1Payload stage1PayloadLen; rw [Coordinates.length_tabulate]
      have h1 : 18 + raw.length + xs.length ≤ 25 * (raw.length + xs.length + 1) := by omega
      exact (h1.trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow cfg.d_T1 (ell + 1) (Nat.succ_pos ell)))).trans_eq
        (by dsimp only [U]; ring)
    have h4_le : 4 ≤ 25 * U := by
      have : 1 ≤ U := Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow _ _ (Nat.succ_pos ell))
      omega
    have hsum : 1 + P.frontRegion.plan.cost (raw, cap) + 1 +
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
    calc K1 * (1 + P.frontRegion.plan.cost (raw, cap) + 1 +
          R1.plan.cost (ci'.toParsed Rpub, w, ci'.store, xs) +
          (Code.encode (Value := ℕ) z1).length + 1 + 1)
        ≤ K1 * ((2 * P.C_front + C1 * (a + 18) * (4 * P.C_front + (Q1 + 1) * P.C_size + 2) * C_sm ^ e1 +
          C1 * 4000 * 2 + 50) * U) := Nat.mul_le_mul_left K1 hsum
      _ = (K1 * (2 * P.C_front + C1 * (a + 18) * (4 * P.C_front + (Q1 + 1) * P.C_size + 2) * C_sm ^ e1 +
          C1 * 4000 * 2 + 50)) * U := by ring
      _ ≤ cfg.C_T1 * U := Nat.mul_le_mul_right U (by dsimp only [Q1]; rw [hcfg_T1.2]; omega)
      _ = T1 := by dsimp only [T1, StageCfg.T1, U]; ring
  -- Accepting output bounds & Stage 1 replay
  have hdec2 : (Loop.output P.evaluator (compiledRefine P.evaluator setupBuild)
      (wideStartup (ci'.toParsed Rpub, w, ci'.store, xs))).1 = 2 := by
    by_contra hne; rw [if_neg hne] at hout1_fl; norm_num at hout1_fl
  have hprice0 : Coordinates.read (f1 (ci'.toParsed Rpub, w, ci'.store, xs)).2.2.2.1 0 = (0, 0) := by
    obtain ⟨base, static, params, cfg0, c0, hws, _, _, _, hcol_s, _, _, _, _, _, _, hsn, _⟩ :=
      wideStartup_spec P.evaluator ci' hm Rpub (P.R_two x) (P.R_dims x) (P.R_curv x)
        (coreWithW₀_implements P x) a A_setup C_w w hSV xs num hcol
    have hIn_pos : 0 < (ci'.inst.joinWith ci'.net.startFlow num).n :=
      Fin.pos ((ci'.inst.joinWith ci'.net.startFlow num).G.tail ⟨0, hm⟩)
    have hcol_eq : (wideStartup (ci'.toParsed Rpub, w, ci'.store, xs)).2.2.2.2.1.2.1.2.2.2.2.2.2.2.2.1 =
        List.range (ci'.inst.joinWith ci'.net.startFlow num).n := by rw [hws]; exact hcol_s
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
    rw [if_pos hdec2]; exact hp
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
    rw [code_stage1] at hv; unfold s1Packet at hv
    have hR_le : Rpub ≤ outCap Rpub := rpub_le_outCap' Rpub
    have h2_le : 2 ≤ outCap Rpub := two_le_outCap' Rpub
    have hRdims : ci'.net.n + ci'.net.m + ci'.K + 2 * ci'.net.U ≤ Rpub := P.R_dims x
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with ((((hv1 | hfl) | rfl) | hpr) | rfl)
    · rcases hv1 with rfl | rfl | rfl
      · exact hout1_fl.le.trans (by omega)
      · exact hexit1_fl.le.trans (by omega)
      · rw [hy_eq, hfl_len1]; omega
    · obtain ⟨p, hp, hvp⟩ := List.mem_flatMap.mp hfl
      rw [hy_eq] at hp; have hb := hfl_b1 p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hvp
      rcases hvp with rfl | rfl <;> [exact hb.1; exact hb.2]
    · rw [hy_eq]; omega
    · obtain ⟨p, hp, hvp⟩ := List.mem_flatMap.mp hpr
      rw [hy_eq] at hp; have hb := hpr_b1 p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hvp
      rcases hvp with rfl | rfl <;> [exact hb.1; exact hb.2]
    · rw [hy_eq]; exact hmu1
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
  dsimp only; rw [hsim1]
  have hidem := wideCheckPrep_idempotent P.evaluator ci' hm Rpub (P.R_two x) (P.R_dims x)
    (P.R_curv x) (coreWithW₀_implements P x) a A_setup C_w w hSV x1 hexit1_fl'
    hstat1 hpar1 hcol1
  refine ⟨hout1_fl, ?_, ?_, ?_⟩
  · rw [hy_eq]; exact hfl_len1
  · rw [hy_eq]; exact hpr_len1
  · rw [hy_eq]; exact hidem.1

private theorem inner_bounds_and_accepts_cap {α : Type} [PublicInput α] {Store : Type}
    [Layout Store] [Code Store ℕ] [Loader Store] [Layout.MetricBound Store]
    [ClonePlan Store] [RawMetricPlan.Measure Store]
    (P : CoreProvider α Store) (cfg : StageCfg)
    (a A_setup C_w : ℕ)
    (x : α) (cap : ℕ) (hcap_min : P.minTape x ≤ cap)
    (hSV_all : 1 ≤ (P.core x).net.m →
      SeedsValid a A_setup C_w (PublicInput.R x) (coreWithW₀ P x).κ (coreWithW₀ P x).W₀
        (materializeSeeds (cfg.pkt (Nat.clog 2 (PublicInput.R x)))))
    (hStage2_exact : ∀ (hm : 1 ≤ (P.core x).net.m) (fl pr : List Parts),
      fl.length = (P.core x).net.m → pr.length ≤ (P.core x).net.n →
      (∀ p ∈ fl, p.1 ≤ outCap (PublicInput.R x) ∧ p.2 ≤ outCap (PublicInput.R x)) →
      (∀ p ∈ pr, p.1 ≤ outCap (PublicInput.R x) ∧ p.2 ≤ outCap (PublicInput.R x)) →
      let Rpub := PublicInput.R x
      let ell := Nat.clog 2 Rpub
      let raw := Code.encode (Value := ℕ) (PublicInput.encode x)
      let w := materializeSeeds (cfg.pkt ell)
      let L2 := cfg.L2 ell
      let T2 := cfg.T2 raw.length cap ell
      let y2 := replyToOutput (Exit.exitRun P.evaluator
        (wideCheckPrep ((P.core x).toParsed Rpub, w, (P.core x).store, fl, pr))).2
      let out2 := readStage2 (L2, (Code.encode (Value := ℕ) (w, raw, cap, fl, pr)).length,
        outCap Rpub, simulate (VM.frame T2 0 0 L2 T2 (VM.table (MachineKit.Portable.flat cfg.p2))
          (seed L2 T2 (Code.encode (Value := ℕ) (w, raw, cap, fl, pr)))))
      out2.1 = min (outCap Rpub) y2.1 ∧
      ((∀ v ∈ Code.encode (Value := ℕ) y2, v ≤ outCap Rpub) → out2 = y2))
    (xs : List ℕ) (hxs_len : xs.length = cap) :
    let raw := Code.encode (Value := ℕ) (PublicInput.encode x)
    let yIn := runInnerFn P.front cfg (raw, xs)
    (yIn.1 = 0 ∨ yIn.1 = 1) ∧
    yIn.2.1 ≤ outCap (PublicInput.R x) ∧
    yIn.2.2.1.length ≤ (P.core x).net.m ∧
    yIn.2.2.2.length ≤ (P.core x).net.n ∧
    (∀ p ∈ yIn.2.2.1, p.1 ≤ outCap (PublicInput.R x) ∧ p.2 ≤ outCap (PublicInput.R x)) ∧
    (∀ p ∈ yIn.2.2.2, p.1 ≤ outCap (PublicInput.R x) ∧ p.2 ≤ outCap (PublicInput.R x)) ∧
    (yIn.1 = 1 → AcceptsDual (P.core x).inst (P.core x).net.ε (P.core x).net.δ yIn) := by
  intro raw yIn
  have hfeq : P.front (raw, xs.length) =
      ((P.core x).toParsed (PublicInput.R x), (P.core x).store) := by
    rw [hxs_len]; exact P.front_eq x cap hcap_min
  have h1_oc : 1 ≤ outCap (PublicInput.R x) := outCap_pos' (PublicInput.R x)
  dsimp only [yIn]; unfold runInnerFn; rw [hfeq]; dsimp only
  have hn : ((P.core x).toParsed (PublicInput.R x)).n = (P.core x).net.n := rfl
  have hm : ((P.core x).toParsed (PublicInput.R x)).m = (P.core x).net.m := rfl
  have hR : ((P.core x).toParsed (PublicInput.R x)).Rpub = PublicInput.R x := rfl
  rw [hn, hm, hR]
  by_cases hm0 : (P.core x).net.m = 0
  · rw [if_pos hm0]
    refine ⟨Or.inr rfl, h1_oc, by simp [emptyEdgeOutput], by simp [emptyEdgeOutput],
      fun p hp => by simp [emptyEdgeOutput] at hp,
      fun p hp => by
        simp only [emptyEdgeOutput, List.mem_replicate] at hp
        rw [hp.2]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩,
      fun _ => emptyEdge_accepts (P.core x) hm0⟩
  · rw [if_neg hm0]
    have hm1 : 1 ≤ (P.core x).net.m := Nat.pos_of_ne_zero hm0
    unfold runPosFn; dsimp only [StageCfg.schedule]
    let ell := Nat.clog 2 (PublicInput.R x)
    let pkt := cfg.pkt ell
    let w := materializeSeeds pkt
    generalize hout1_def : stage1SimFn cfg
      ((cfg.L1 ell, cfg.T1 raw.length xs.length ell, outCap (PublicInput.R x)), pkt, raw, xs) = out1
    by_cases hguard : out1.1 = 1 ∧ out1.2.2.1.length = (P.core x).net.m ∧
        out1.2.2.2.1.length ≤ (P.core x).net.n
    · rw [if_pos hguard, stage2Sim_eq]; dsimp only
      have hent : (∀ p ∈ out1.2.2.1, p.1 ≤ outCap (PublicInput.R x) ∧ p.2 ≤ outCap (PublicInput.R x)) ∧
          (∀ p ∈ out1.2.2.2.1, p.1 ≤ outCap (PublicInput.R x) ∧ p.2 ≤ outCap (PublicInput.R x)) := by
        rw [← hout1_def, stage1Sim_eq]; exact readStage1_entries_le _
      have hS2 := hStage2_exact hm1 out1.2.2.1 out1.2.2.2.1 hguard.2.1 hguard.2.2 hent.1 hent.2
      dsimp only at hS2; rw [hxs_len]
      generalize hout2_def : readStage2 (cfg.L2 ell,
        (Code.encode (Value := ℕ) (w, raw, cap, out1.2.2.1, out1.2.2.2.1)).length,
        outCap (PublicInput.R x),
        simulate (VM.frame (cfg.T2 raw.length cap ell) 0 0 (cfg.L2 ell)
          (cfg.T2 raw.length cap ell)
          (VM.table (MachineKit.Portable.flat cfg.p2))
          (seed (cfg.L2 ell) (cfg.T2 raw.length cap ell)
            (Code.encode (Value := ℕ) (w, raw, cap, out1.2.2.1, out1.2.2.2.1))))) = out2
      rw [hout2_def] at hS2
      let y2 := replyToOutput (Exit.exitRun P.evaluator
        (wideCheckPrep ((P.core x).toParsed (PublicInput.R x), w, (P.core x).store,
          out1.2.2.1, out1.2.2.2.1))).2
      unfold normOutput
      by_cases hfl2 : out2.1 = 1
      · rw [if_pos hfl2]
        have hc2 : 2 ≤ outCap (PublicInput.R x) := two_le_outCap' (PublicInput.R x)
        have hy2_fl1 : y2.1 = 1 := by
          have h1 : out2.1 = min (outCap (PublicInput.R x)) y2.1 := hS2.1
          rw [hfl2] at h1; omega
        have hexit2_fl1 : (Exit.exitRun P.evaluator
            (wideCheckPrep ((P.core x).toParsed (PublicInput.R x), w,
              (P.core x).store, out1.2.2.1, out1.2.2.2.1))).2.1 = 1 := by
          by_contra hne
          dsimp only [y2, replyToOutput] at hy2_fl1
          rw [if_neg hne] at hy2_fl1; norm_num at hy2_fl1
        have hSV := hSV_all hm1
        obtain ⟨hfl_len2, hpr_len2, hmu2, hfl_b2, hpr_b2⟩ :=
          stage2_accepting_bounds P.evaluator (coreWithW₀ P x) hm1 (PublicInput.R x)
            (P.R_two x) (P.R_dims x) (P.R_curv x) (coreWithW₀_implements P x)
            a A_setup C_w w hSV out1.2.2.1 out1.2.2.2.1 hexit2_fl1
        have hcap2 : ∀ v ∈ Code.encode (Value := ℕ) y2, v ≤ outCap (PublicInput.R x) := by
          intro v hv
          rw [code_stage2] at hv; unfold s2Packet at hv
          have hR_le : PublicInput.R x ≤ outCap (PublicInput.R x) := rpub_le_outCap' (PublicInput.R x)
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
            · change (Exit.exitRun P.evaluator (wideCheckPrep ((coreWithW₀ P x).toParsed (PublicInput.R x), w,
                (coreWithW₀ P x).store, out1.2.2.1, out1.2.2.2.1))).2.2.1.length ≤ outCap (PublicInput.R x)
              rw [hfl_len2]; change (P.core x).net.m ≤ outCap (PublicInput.R x); omega
          · obtain ⟨p, hp, hvp⟩ := List.mem_flatMap.mp hfl
            have hb := hfl_b2 p hp
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hvp
            rcases hvp with rfl | rfl <;> [exact hb.1; exact hb.2]
          · change (Exit.exitRun P.evaluator (wideCheckPrep ((coreWithW₀ P x).toParsed (PublicInput.R x), w,
              (coreWithW₀ P x).store, out1.2.2.1, out1.2.2.2.1))).2.2.2.1.length ≤ outCap (PublicInput.R x)
            rw [hpr_len2]; change (P.core x).net.n ≤ outCap (PublicInput.R x); omega
          · obtain ⟨p, hp, hvp⟩ := List.mem_flatMap.mp hpr
            have hb := hpr_b2 p hp
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hvp
            rcases hvp with rfl | rfl <;> [exact hb.1; exact hb.2]
        have hout2_eq : out2 = y2 := hS2.2 hcap2
        rw [hout2_eq]
        have hy2_eq : y2 = (1,
            (Exit.exitRun P.evaluator (wideCheckPrep ((P.core x).toParsed (PublicInput.R x), w,
              (P.core x).store, out1.2.2.1, out1.2.2.2.1))).2.2.2.2,
            (Exit.exitRun P.evaluator (wideCheckPrep ((P.core x).toParsed (PublicInput.R x), w,
              (P.core x).store, out1.2.2.1, out1.2.2.2.1))).2.2.1,
            (Exit.exitRun P.evaluator (wideCheckPrep ((P.core x).toParsed (PublicInput.R x), w,
              (P.core x).store, out1.2.2.1, out1.2.2.2.1))).2.2.2.1) := by
          dsimp only [y2, replyToOutput]; rw [if_pos hexit2_fl1]
        refine ⟨Or.inr hy2_fl1, by rw [hy2_eq]; exact hmu2,
          by rw [hy2_eq]; exact hfl_len2.le, by rw [hy2_eq]; exact hpr_len2.le,
          by rw [hy2_eq]; exact hfl_b2, by rw [hy2_eq]; exact hpr_b2, fun _ => ?_⟩
        exact stage2_sound P.evaluator (coreWithW₀ P x) hm1 (PublicInput.R x)
          (P.R_two x) (P.R_dims x) (P.R_curv x) (coreWithW₀_implements P x)
          a A_setup C_w w hSV out1.2.2.1 out1.2.2.2.1 hexit2_fl1
      · rw [if_neg hfl2]
        exact ⟨Or.inl rfl, h1_oc, by simp, by simp, by simp, by simp, fun h => by norm_num at h⟩
    · rw [if_neg hguard]
      exact ⟨Or.inl rfl, h1_oc, by simp, by simp, by simp, by simp, fun h => by norm_num at h⟩

/-! ## 4. Main Generic `VerifiedRegion` Solvers (`coreSolverRegion*`) -/

private def pow700 : ℕ := 2 ^ 700

private theorem two_le_pow700 : 2 ≤ pow700 :=
  le_self_pow₀ (by decide : 1 ≤ 2) (by decide : 700 ≠ 0)

private theorem outCap_le_pow700 (R B : ℕ) (hRB : R + 1 ≤ B) :
    outCap R ≤ pow700 * B ^ 700 := by
  unfold outCap pow700
  calc (2 * R + 2) ^ 700
      ≤ (2 * B) ^ 700 := Nat.pow_le_pow_left (by omega) 700
    _ = 2 ^ 700 * B ^ 700 := mul_pow _ _ _

private def metricConst (C_post d_post : ℕ) : ℕ :=
  C_post * (20 * pow700 + 2) ^ d_post + 100

private theorem zero_output_inputMetric_le :
    inputMetric ((0, 1, [], []) : Output) ≤ 100 := by
  have h1 : inputMetric (0 : ℕ) ≤ 1 := inputMetric_nat_le 0
  have h2 : inputMetric (1 : ℕ) ≤ 2 := inputMetric_nat_le 1
  have h3 : inputMetric ([] : List Parts) ≤ 1 := by
    simpa using inputMetric_list_le ([] : List Parts) 0 (by simp)
  have hc1 := inputMetric_prod_le (0 : ℕ) ((1 : ℕ), ([] : List Parts), ([] : List Parts))
  have hc2 := inputMetric_prod_le (1 : ℕ) (([] : List Parts), ([] : List Parts))
  have hc3 := inputMetric_prod_le ([] : List Parts) ([] : List Parts)
  omega

private theorem encode_raw_inputMetric_le {α : Type} [Code α ℕ] (a : α) :
    inputMetric a ≤ inputMetric (Code.encode (Value := ℕ) a) := by
  set raw : List ℕ := Code.encode (Value := ℕ) a
  have hcode : Code.encode (Value := ℕ) raw = raw.length :: raw := by
    change [raw.length] ++ raw.flatMap (fun n => [n]) = _; simp
  change raw.foldr max raw.length ≤
    (Code.encode (Value := ℕ) raw).foldr max (Code.encode (Value := ℕ) raw).length
  rw [hcode, List.length_cons, List.foldr_cons]
  have hmono : ∀ (l : List ℕ) (x y : ℕ), x ≤ y → l.foldr max x ≤ l.foldr max y := by
    intro l; induction l with
    | nil => intro _ _ h; exact h
    | cons w ws ih => intro x y h; simp only [List.foldr_cons]; exact max_le_max_left w (ih x y h)
  exact (hmono raw raw.length (raw.length + 1) (Nat.le_succ _)).trans (le_max_right _ _)

private theorem coreWrapped_cost_bound {α Store : Type} [PublicInput α]
    [Layout Store] [Code Store ℕ] [Loader Store] [Layout.MetricBound Store]
    [ClonePlan Store] [RawMetricPlan.Measure Store]
    (P : CoreProvider α Store)
    (guard : ParsedCore × ℕ → Prop) [DecidablePred guard]
    (C_b e_b : ℕ) (cfg : StageCfg)
    {post : List ℕ × Output → Output} (postRegion : VerifiedRegion post)
    (C_post d_post C_wrap C_tape d_tape : ℕ)
    (R_wrap : VerifiedRegion (coreWrappedFn P.front guard C_b e_b cfg post))
    (hR_wrap : ∀ z : List ℕ × List ℕ,
      let raw := z.1
      let xs := z.2
      let parsed := (P.front (raw, xs.length)).1
      let cap := coreTapeCapFn C_b e_b parsed
      let xs' := sliceBitTape (cap, xs)
      let parsed' := (P.front (raw, cap)).1
      let n := parsed'.n
      let m := parsed'.m
      let Rpub := parsed'.Rpub
      let ell := Nat.clog 2 Rpub
      let L1 := cfg.L1 ell
      let T1 := cfg.T1 raw.length cap ell
      let L2 := cfg.L2 ell
      let T2 := cfg.T2 raw.length cap ell
      let yIn := runInnerFn P.front cfg (raw, xs')
      R_wrap.plan.cost z ≤
        P.frontRegion.plan.cost (raw, xs.length) + 7 * raw.length + 30 +
        if guard (parsed, xs.length) then
          (coreTapeCapRegion C_b e_b).plan.cost parsed + 6 * cap +
            P.frontRegion.plan.cost (raw, cap) + postRegion.plan.cost (raw, yIn) +
            C_wrap * (raw.length + n + 1) +
            if m = 0 then 0 else
              C_wrap * ((L1 + 1) ^ 2 * (T1 + 1) + (L2 + 1) ^ 2 * (T2 + 1) +
                raw.length + cap + n + m + ell + Rpub.log2 + 1)
        else 20)
    (hguard_sound : ∀ (x : α) (t : ℕ),
      guard ((P.front (Code.encode (Value := ℕ) (PublicInput.encode x), t)).1, t) →
      P.minTape x ≤ t)
    (hpost_cost : ∀ (x : α) (y : Output),
      postRegion.plan.cost (Code.encode (Value := ℕ) (PublicInput.encode x), y) ≤
        C_post * (PublicInput.size x + y.2.2.1.length + y.2.2.2.length + 1) *
          (logScale x) ^ d_post)
    (x : α) (xs : List ℕ)
    (hcb1 : P.minTape x ≤ coreTapeCapFn C_b e_b ((P.core x).toParsed (PublicInput.R x)))
    (hcb3 : coreTapeCapFn C_b e_b ((P.core x).toParsed (PublicInput.R x)) ≤
      C_tape * PublicInput.size x * (logScale x) ^ d_tape)
    (hfl_b : (runInnerFn P.front cfg
      (Code.encode (Value := ℕ) (PublicInput.encode x),
        sliceBitTape (coreTapeCapFn C_b e_b ((P.core x).toParsed (PublicInput.R x)), xs))).2.2.1.length ≤
      (P.core x).net.m)
    (hpr_b : (runInnerFn P.front cfg
      (Code.encode (Value := ℕ) (PublicInput.encode x),
        sliceBitTape (coreTapeCapFn C_b e_b ((P.core x).toParsed (PublicInput.R x)), xs))).2.2.2.length ≤
      (P.core x).net.n) :
    let d_rx := max P.d_front d_tape
    let C_rx := 2 * P.C_front + C_tape + 2
    let d_cost := max (max (max P.d_front d_post) (max d_tape d_rx))
      (max (2 * cfg.d_L1 + cfg.d_T1 + d_rx) (2 * cfg.d_L2 + cfg.d_T2 + d_rx) + 2)
    let C_cost := 20 * P.C_front + 6 * C_tape + 2 * e_b + 200 +
      C_post * (2 * P.C_size + 2) +
      C_wrap * (2 * P.C_front + P.C_size + 2) +
      C_wrap * ((cfg.C_L1 + 1) ^ 2 * (cfg.C_T1 * C_rx + 1) +
        (cfg.C_L2 + 1) ^ 2 * (cfg.C_T2 * C_rx + 1) + C_rx + P.C_size + 10)
    R_wrap.plan.cost (Code.encode (Value := ℕ) (PublicInput.encode x), xs) ≤
      C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
  intro d_rx C_rx d_cost C_cost
  set raw := Code.encode (Value := ℕ) (PublicInput.encode x)
  set p := (P.core x).toParsed (PublicInput.R x)
  set cap := coreTapeCapFn C_b e_b p
  obtain ⟨_, hS1, hlin_sz, _, _, _⟩ := core_size_bounds P x
  set v := logScale x
  have hv1 : 1 ≤ v := by dsimp only [v]; unfold logScale; omega
  set S := PublicInput.size x
  set M := (S + xs.length + 1) * v ^ d_cost
  have hSM : S * v ^ d_cost ≤ M := Nat.mul_le_mul_right _ (by omega)
  have hM1 : 1 ≤ M := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ hv1)
  have hd_front_le : P.d_front ≤ d_cost :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hd_post_le : d_post ≤ d_cost :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hd_tape_le : d_tape ≤ d_cost :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have hd_rx_le : d_rx ≤ d_cost :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  have hd_1_le : 2 * cfg.d_L1 + (d_rx + cfg.d_T1) ≤ d_cost := by
    have h1 : 2 * cfg.d_L1 + (d_rx + cfg.d_T1) = 2 * cfg.d_L1 + cfg.d_T1 + d_rx := by omega
    rw [h1]; exact le_trans (le_trans (le_max_left _ _) (Nat.le_add_right _ 2)) (le_max_right _ _)
  have hd_2_le : 2 * cfg.d_L2 + (d_rx + cfg.d_T2) ≤ d_cost := by
    have h1 : 2 * cfg.d_L2 + (d_rx + cfg.d_T2) = 2 * cfg.d_L2 + cfg.d_T2 + d_rx := by omega
    rw [h1]; exact le_trans (le_trans (le_max_right _ _) (Nat.le_add_right _ 2)) (le_max_right _ _)
  have hd_pos : 1 ≤ d_cost :=
    le_trans (by decide : 1 ≤ 2) (le_trans (Nat.le_add_left 2 _) (le_max_right _ _))
  have hraw_len : raw.length ≤ 2 * P.C_front * S * v ^ P.d_front := by
    refine (P.encode_len x).trans ?_
    have hs : S + 1 ≤ 2 * S := by omega
    calc P.C_front * (S + 1) * v ^ P.d_front
        ≤ P.C_front * (2 * S) * v ^ P.d_front := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
      _ = 2 * P.C_front * S * v ^ P.d_front := by ring
  have hraw_M : raw.length ≤ 2 * P.C_front * M := by
    calc raw.length ≤ 2 * P.C_front * S * v ^ P.d_front := hraw_len
      _ ≤ 2 * P.C_front * S * v ^ d_cost :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hv1 hd_front_le)
      _ = 2 * P.C_front * (S * v ^ d_cost) := by ring
      _ ≤ 2 * P.C_front * M := Nat.mul_le_mul_left _ hSM
  have hfc_any : ∀ t, P.frontRegion.plan.cost (raw, t) ≤ 2 * P.C_front * M := fun t => by
    refine (P.front_cost x t).trans ?_
    have hs : S + 1 ≤ 2 * S := by omega
    calc P.C_front * (S + 1) * v ^ P.d_front
        ≤ P.C_front * (2 * S) * v ^ d_cost :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) (Nat.pow_le_pow_right hv1 hd_front_le)
      _ = 2 * P.C_front * (S * v ^ d_cost) := by ring
      _ ≤ 2 * P.C_front * M := Nat.mul_le_mul_left _ hSM
  have hwrap := hR_wrap (raw, xs)
  dsimp only at hwrap
  rw [Nat.mul_assoc]
  change R_wrap.plan.cost (raw, xs) ≤ C_cost * M
  refine hwrap.trans ?_
  by_cases hg : guard ((P.front (raw, xs.length)).1, xs.length)
  · rw [if_pos hg]
    have hmt : P.minTape x ≤ xs.length := hguard_sound x xs.length hg
    have hfeq : (P.front (raw, xs.length)).1 = p := by rw [P.front_eq x xs.length hmt]
    rw [hfeq]
    have hfeq2 : (P.front (raw, cap)).1 = p := by rw [P.front_eq x cap hcb1]
    rw [hfeq2]
    have hpn : p.n = (P.core x).net.n := rfl
    have hpm : p.m = (P.core x).net.m := rfl
    have hpR : p.Rpub = PublicInput.R x := rfl
    rw [hpn, hpm, hpR]
    have hcap_M : cap ≤ C_tape * M := by
      calc cap ≤ C_tape * S * v ^ d_tape := hcb3
        _ ≤ C_tape * S * v ^ d_cost :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hv1 hd_tape_le)
        _ = C_tape * (S * v ^ d_cost) := by ring
        _ ≤ C_tape * M := Nat.mul_le_mul_left _ hSM
    have hrx_le : raw.length + cap + 1 ≤ C_rx * S * v ^ d_rx := by
      have h1 : raw.length ≤ 2 * P.C_front * S * v ^ d_rx :=
        hraw_len.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hv1 (le_max_left _ _)))
      have h2 : cap ≤ C_tape * S * v ^ d_rx :=
        hcb3.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hv1 (le_max_right _ _)))
      have h3 : 1 ≤ 2 * S * v ^ d_rx := by
        have : 1 ≤ S * v ^ d_rx := Nat.mul_pos hS1 (Nat.one_le_pow _ _ hv1)
        rw [Nat.mul_assoc]; omega
      have hdist : C_rx * S * v ^ d_rx =
          2 * P.C_front * S * v ^ d_rx + C_tape * S * v ^ d_rx + 2 * S * v ^ d_rx := by
        dsimp only [C_rx]; ring
      omega
    have hrx_M : raw.length + cap + 1 ≤ C_rx * M := by
      calc raw.length + cap + 1 ≤ C_rx * S * v ^ d_rx := hrx_le
        _ ≤ C_rx * S * v ^ d_cost := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hv1 hd_rx_le)
        _ = C_rx * (S * v ^ d_cost) := by ring
        _ ≤ C_rx * M := Nat.mul_le_mul_left _ hSM
    have htc_le : (coreTapeCapRegion C_b e_b).plan.cost p ≤ (2 * e_b + 50) * M := by
      have hc := coreTapeCapRegion_cost_le C_b e_b p
      have hRdims := P.R_dims x
      have hR2 := P.R_two x
      have hlogR : p.Rpub.log2 ≤ v := by
        have h1 : PublicInput.R x ≤ 2 ^ Nat.clog 2 (PublicInput.R x) := Nat.le_pow_clog (by decide) _
        have h2 : (PublicInput.R x).log2 ≤ Nat.clog 2 (PublicInput.R x) :=
          Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).mpr
            (h1.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))))
        change (PublicInput.R x).log2 ≤ Nat.clog 2 (PublicInput.R x) + 1; omega
      have hq_le : p.U / p.eps + 1 ≤ PublicInput.R x := by
        have : (P.core x).net.U / (P.core x).net.eps ≤ (P.core x).net.U := Nat.div_le_self _ _
        change (P.core x).net.U / (P.core x).net.eps + 1 ≤ PublicInput.R x; omega
      have hlogq : (p.U / p.eps + 1).log2 ≤ v := by
        have h1 : p.U / p.eps + 1 ≤ 2 ^ Nat.clog 2 (PublicInput.R x) :=
          hq_le.trans (Nat.le_pow_clog (by decide) _)
        have h2 : (p.U / p.eps + 1).log2 ≤ Nat.clog 2 (PublicInput.R x) :=
          Nat.le_of_lt_succ ((Nat.log2_lt (Nat.succ_ne_zero _)).mpr
            (h1.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))))
        dsimp only [v]; unfold logScale; omega
      have hlog2q : (2 * (p.U / p.eps + 1) + 1).log2 ≤ v + 2 := by
        have h1 : 2 * (p.U / p.eps + 1) + 1 ≤ 2 ^ (Nat.clog 2 (PublicInput.R x) + 2) := by
          have hRpow : PublicInput.R x ≤ 2 ^ Nat.clog 2 (PublicInput.R x) := Nat.le_pow_clog (by decide) _
          have : 1 ≤ 2 ^ Nat.clog 2 (PublicInput.R x) := Nat.one_le_two_pow
          rw [pow_succ, pow_succ]; omega
        have h2 : (2 * (p.U / p.eps + 1) + 1).log2 ≤ Nat.clog 2 (PublicInput.R x) + 2 :=
          Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).mpr
            (h1.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))))
        dsimp only [v]; unfold logScale; omega
      have hvM : v ≤ M := by
        calc v = 1 * v ^ 1 := by ring
          _ ≤ (S + xs.length + 1) * v ^ d_cost :=
            Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hv1 hd_pos)
      have hdist : (2 * e_b + 50) * M = 2 * e_b * M + 50 * M := by ring
      have heM : 2 * e_b ≤ 2 * e_b * M := Nat.le_mul_of_pos_right _ hM1
      omega
    have hpc_M : postRegion.plan.cost (raw, runInnerFn P.front cfg (raw, sliceBitTape (cap, xs))) ≤
        C_post * (2 * P.C_size + 2) * M := by
      refine (hpost_cost x _).trans ?_
      have hs : S + (runInnerFn P.front cfg (raw, sliceBitTape (cap, xs))).2.2.1.length +
          (runInnerFn P.front cfg (raw, sliceBitTape (cap, xs))).2.2.2.length + 1 ≤
          (2 * P.C_size + 2) * S := by
        have hdist : (2 * P.C_size + 2) * S = 2 * (P.C_size * S) + 2 * S := by ring
        omega
      calc C_post * _ * v ^ d_post
          ≤ C_post * ((2 * P.C_size + 2) * S) * v ^ d_cost :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) (Nat.pow_le_pow_right hv1 hd_post_le)
        _ = C_post * (2 * P.C_size + 2) * (S * v ^ d_cost) := by ring
        _ ≤ C_post * (2 * P.C_size + 2) * M := Nat.mul_le_mul_left _ hSM
    have hraw_n : C_wrap * (raw.length + (P.core x).net.n + 1) ≤
        C_wrap * (2 * P.C_front + P.C_size + 2) * M := by
      have h2 : (P.core x).net.n + 1 ≤ P.C_size * M :=
        (show (P.core x).net.n + 1 ≤ P.C_size * S by omega).trans
          ((Nat.mul_le_mul_left P.C_size (Nat.le_mul_of_pos_right S (Nat.one_le_pow _ _ hv1))).trans
            (Nat.mul_le_mul_left P.C_size hSM))
      have hdist : C_wrap * (2 * P.C_front + P.C_size + 2) * M =
          C_wrap * (2 * P.C_front * M + P.C_size * M + 2 * M) := by ring
      rw [hdist]; exact Nat.mul_le_mul_left C_wrap (by omega)
    set tPos : ℕ := if (P.core x).net.m = 0 then 0 else
      C_wrap * ((cfg.L1 (Nat.clog 2 (PublicInput.R x)) + 1) ^ 2 *
          (cfg.T1 raw.length cap (Nat.clog 2 (PublicInput.R x)) + 1) +
        (cfg.L2 (Nat.clog 2 (PublicInput.R x)) + 1) ^ 2 *
          (cfg.T2 raw.length cap (Nat.clog 2 (PublicInput.R x)) + 1) +
        raw.length + cap + (P.core x).net.n + (P.core x).net.m +
        Nat.clog 2 (PublicInput.R x) + (PublicInput.R x).log2 + 1)
    have hpos_b : tPos ≤
        C_wrap * ((cfg.C_L1 + 1) ^ 2 * (cfg.C_T1 * C_rx + 1) +
          (cfg.C_L2 + 1) ^ 2 * (cfg.C_T2 * C_rx + 1) + C_rx + P.C_size + 10) * M := by
      dsimp only [tPos]
      split_ifs
      · exact Nat.zero_le _
      · set ell := Nat.clog 2 (PublicInput.R x)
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
        have hT1_le : cfg.T1 raw.length cap ell + 1 ≤
            (cfg.C_T1 * C_rx + 1) * S * v ^ (d_rx + cfg.d_T1) := by
          change cfg.C_T1 * (raw.length + cap + 1) * v ^ cfg.d_T1 + 1 ≤ _
          have h2 : 1 ≤ S * v ^ (d_rx + cfg.d_T1) := Nat.mul_pos hS1 (Nat.one_le_pow _ _ hv1)
          calc cfg.C_T1 * (raw.length + cap + 1) * v ^ cfg.d_T1 + 1
              ≤ cfg.C_T1 * (C_rx * S * v ^ d_rx) * v ^ cfg.d_T1 + S * v ^ (d_rx + cfg.d_T1) :=
                Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hrx_le)) h2
            _ = (cfg.C_T1 * C_rx + 1) * S * v ^ (d_rx + cfg.d_T1) := by rw [pow_add]; ring
        have hT2_le : cfg.T2 raw.length cap ell + 1 ≤
            (cfg.C_T2 * C_rx + 1) * S * v ^ (d_rx + cfg.d_T2) := by
          change cfg.C_T2 * (raw.length + cap + 1) * v ^ cfg.d_T2 + 1 ≤ _
          have h2 : 1 ≤ S * v ^ (d_rx + cfg.d_T2) := Nat.mul_pos hS1 (Nat.one_le_pow _ _ hv1)
          calc cfg.C_T2 * (raw.length + cap + 1) * v ^ cfg.d_T2 + 1
              ≤ cfg.C_T2 * (C_rx * S * v ^ d_rx) * v ^ cfg.d_T2 + S * v ^ (d_rx + cfg.d_T2) :=
                Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hrx_le)) h2
            _ = (cfg.C_T2 * C_rx + 1) * S * v ^ (d_rx + cfg.d_T2) := by rw [pow_add]; ring
        have hP1 : (cfg.L1 ell + 1) ^ 2 * (cfg.T1 raw.length cap ell + 1) ≤
            (cfg.C_L1 + 1) ^ 2 * (cfg.C_T1 * C_rx + 1) * M := by
          calc _ ≤ ((cfg.C_L1 + 1) * v ^ cfg.d_L1) ^ 2 *
                ((cfg.C_T1 * C_rx + 1) * S * v ^ (d_rx + cfg.d_T1)) :=
              Nat.mul_le_mul (Nat.pow_le_pow_left hL1_le 2) hT1_le
            _ = (cfg.C_L1 + 1) ^ 2 * (cfg.C_T1 * C_rx + 1) *
                (S * v ^ (2 * cfg.d_L1 + (d_rx + cfg.d_T1))) := by
              rw [mul_pow, ← pow_mul, pow_add]; ring
            _ ≤ (cfg.C_L1 + 1) ^ 2 * (cfg.C_T1 * C_rx + 1) * (S * v ^ d_cost) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left S (Nat.pow_le_pow_right hv1 hd_1_le))
            _ ≤ (cfg.C_L1 + 1) ^ 2 * (cfg.C_T1 * C_rx + 1) * M := Nat.mul_le_mul_left _ hSM
        have hP2 : (cfg.L2 ell + 1) ^ 2 * (cfg.T2 raw.length cap ell + 1) ≤
            (cfg.C_L2 + 1) ^ 2 * (cfg.C_T2 * C_rx + 1) * M := by
          calc _ ≤ ((cfg.C_L2 + 1) * v ^ cfg.d_L2) ^ 2 *
                ((cfg.C_T2 * C_rx + 1) * S * v ^ (d_rx + cfg.d_T2)) :=
              Nat.mul_le_mul (Nat.pow_le_pow_left hL2_le 2) hT2_le
            _ = (cfg.C_L2 + 1) ^ 2 * (cfg.C_T2 * C_rx + 1) *
                (S * v ^ (2 * cfg.d_L2 + (d_rx + cfg.d_T2))) := by
              rw [mul_pow, ← pow_mul, pow_add]; ring
            _ ≤ (cfg.C_L2 + 1) ^ 2 * (cfg.C_T2 * C_rx + 1) * (S * v ^ d_cost) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left S (Nat.pow_le_pow_right hv1 hd_2_le))
            _ ≤ (cfg.C_L2 + 1) ^ 2 * (cfg.C_T2 * C_rx + 1) * M := Nat.mul_le_mul_left _ hSM
        have hlog2 : (PublicInput.R x).log2 ≤ ell := by
          have hRpow : PublicInput.R x ≤ 2 ^ ell := Nat.le_pow_clog (by decide) _
          have hRpos : PublicInput.R x ≠ 0 := by have := P.R_two x; omega
          exact Nat.le_of_lt_succ ((Nat.log2_lt hRpos).mpr
            (hRpow.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self ell))))
        have hrest : ell + (PublicInput.R x).log2 + 1 ≤ 10 * M := by
          have hvM : v ≤ M := by
            calc v = 1 * v ^ 1 := by ring
              _ ≤ (S + xs.length + 1) * v ^ d_cost :=
                Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hv1 hd_pos)
          have : ell ≤ v := by dsimp only [v, ell]; unfold logScale; omega
          omega
        have hnm : (P.core x).net.n + (P.core x).net.m ≤ P.C_size * M :=
          (show (P.core x).net.n + (P.core x).net.m ≤ P.C_size * S by omega).trans
            ((Nat.mul_le_mul_left P.C_size (Nat.le_mul_of_pos_right S (Nat.one_le_pow _ _ hv1))).trans
              (Nat.mul_le_mul_left P.C_size hSM))
        have hdist : C_wrap * ((cfg.C_L1 + 1) ^ 2 * (cfg.C_T1 * C_rx + 1) +
            (cfg.C_L2 + 1) ^ 2 * (cfg.C_T2 * C_rx + 1) + C_rx + P.C_size + 10) * M =
            C_wrap * ((cfg.C_L1 + 1) ^ 2 * (cfg.C_T1 * C_rx + 1) * M +
              (cfg.C_L2 + 1) ^ 2 * (cfg.C_T2 * C_rx + 1) * M + C_rx * M + P.C_size * M + 10 * M) := by ring
        rw [hdist]
        exact Nat.mul_le_mul_left C_wrap (by omega)
    have hfc1 := hfc_any xs.length
    have hfc2 := hfc_any cap
    set c1 := P.frontRegion.plan.cost (raw, xs.length)
    set c2 := P.frontRegion.plan.cost (raw, cap)
    set cTC := (coreTapeCapRegion C_b e_b).plan.cost p
    set cPost := postRegion.plan.cost (raw, runInnerFn P.front cfg (raw, sliceBitTape (cap, xs)))
    set cRN := C_wrap * (raw.length + (P.core x).net.n + 1)
    have hdist : C_cost * M =
        10 * (2 * P.C_front * M) + 6 * (C_tape * M) + (2 * e_b + 50) * M + 150 * M +
        C_post * (2 * P.C_size + 2) * M +
        C_wrap * (2 * P.C_front + P.C_size + 2) * M +
        C_wrap * ((cfg.C_L1 + 1) ^ 2 * (cfg.C_T1 * C_rx + 1) +
          (cfg.C_L2 + 1) ^ 2 * (cfg.C_T2 * C_rx + 1) + C_rx + P.C_size + 10) * M := by
      dsimp only [C_cost]; ring
    change c1 + 7 * raw.length + 30 + (cTC + 6 * cap + c2 + cPost + cRN + tPos) ≤ C_cost * M
    omega
  · rw [if_neg hg]
    have hfc1 := hfc_any xs.length
    have hdist : 10 * (2 * P.C_front * M) + 200 * M ≤ C_cost * M := by
      have hle : 20 * P.C_front + 200 ≤ C_cost := by dsimp only [C_cost]; omega
      calc 10 * (2 * P.C_front * M) + 200 * M = (20 * P.C_front + 200) * M := by ring
        _ ≤ C_cost * M := Nat.mul_le_mul_right M hle
    set c1 := P.frontRegion.plan.cost (raw, xs.length)
    change c1 + 7 * raw.length + 30 + 20 ≤ C_cost * M
    omega

private theorem coreWrapped_metric_bound {α Store : Type} [PublicInput α]
    [Layout Store] [Code Store ℕ] [Loader Store] [Layout.MetricBound Store]
    [ClonePlan Store] [RawMetricPlan.Measure Store]
    (P : CoreProvider α Store)
    (guard : ParsedCore × ℕ → Prop) [DecidablePred guard]
    (C_b e_b : ℕ) (cfg : StageCfg)
    {post : List ℕ × Output → Output}
    (C_post d_post : ℕ)
    (hguard_sound : ∀ (x : α) (t : ℕ),
      guard ((P.front (Code.encode (Value := ℕ) (PublicInput.encode x), t)).1, t) →
      P.minTape x ≤ t)
    (hpost_metric : ∀ (x : α) (y : Output),
      inputMetric (post (Code.encode (Value := ℕ) (PublicInput.encode x), y)) ≤
        C_post * (inputMetric (PublicInput.encode x) + inputMetric y + 2) ^ d_post)
    (x : α) (xs : List ℕ)
    (hi :
      let raw := Code.encode (Value := ℕ) (PublicInput.encode x)
      let cap := coreTapeCapFn C_b e_b ((P.core x).toParsed (PublicInput.R x))
      let yIn := runInnerFn P.front cfg (raw, sliceBitTape (cap, xs))
      (yIn.1 = 0 ∨ yIn.1 = 1) ∧ yIn.2.1 ≤ outCap (PublicInput.R x) ∧
      yIn.2.2.1.length ≤ (P.core x).net.m ∧ yIn.2.2.2.length ≤ (P.core x).net.n ∧
      (∀ q ∈ yIn.2.2.1, q.1 ≤ outCap (PublicInput.R x) ∧ q.2 ≤ outCap (PublicInput.R x)) ∧
      (∀ q ∈ yIn.2.2.2, q.1 ≤ outCap (PublicInput.R x) ∧ q.2 ≤ outCap (PublicInput.R x))) :
    let raw := Code.encode (Value := ℕ) (PublicInput.encode x)
    inputMetric (coreWrappedFn P.front guard C_b e_b cfg post (raw, xs)) ≤
      metricConst C_post d_post *
        (inputMetric raw + inputMetric xs + PublicInput.R x + 2) ^ max 1 (701 * d_post) := by
  intro raw
  set p := (P.core x).toParsed (PublicInput.R x)
  set cap := coreTapeCapFn C_b e_b p
  set B := inputMetric raw + inputMetric xs + PublicInput.R x + 2
  have hB2 : 2 ≤ B := by dsimp only [B]; omega
  have hB1 : 1 ≤ B := by omega
  have hRB : PublicInput.R x + 1 ≤ B := by dsimp only [B]; omega
  have hR2B : PublicInput.R x + 2 ≤ B := by dsimp only [B]; omega
  have hraw2B : inputMetric raw + 2 ≤ 2 * B := by dsimp only [B]; omega
  dsimp only at hi
  change (let yIn := runInnerFn P.front cfg (raw, sliceBitTape (cap, xs))
    (yIn.1 = 0 ∨ yIn.1 = 1) ∧ yIn.2.1 ≤ outCap (PublicInput.R x) ∧
    yIn.2.2.1.length ≤ (P.core x).net.m ∧ yIn.2.2.2.length ≤ (P.core x).net.n ∧
    (∀ q ∈ yIn.2.2.1, q.1 ≤ outCap (PublicInput.R x) ∧ q.2 ≤ outCap (PublicInput.R x)) ∧
    (∀ q ∈ yIn.2.2.2, q.1 ≤ outCap (PublicInput.R x) ∧ q.2 ≤ outCap (PublicInput.R x))) at hi
  unfold coreWrappedFn; dsimp only
  split_ifs with hg
  · have hmt : P.minTape x ≤ xs.length := hguard_sound x xs.length hg
    have hfeq : (P.front (raw, xs.length)).1 = p := by rw [P.front_eq x xs.length hmt]
    rw [hfeq]; unfold runRawPostFn
    refine (hpost_metric x _).trans ?_
    have hRdims := P.R_dims x
    have hyIn_m : inputMetric (runInnerFn P.front cfg (raw, sliceBitTape (cap, xs))) ≤
        10 * (PublicInput.R x + 2) * (outCap (PublicInput.R x) + 2) :=
      output_inputMetric_le _ (PublicInput.R x) (by rcases hi.1 with h | h <;> omega)
        hi.2.1 (hi.2.2.1.trans (by omega)) (hi.2.2.2.1.trans (by omega))
        hi.2.2.2.2.1 hi.2.2.2.2.2
    have hout_le : outCap (PublicInput.R x) ≤ pow700 * B ^ 700 :=
      outCap_le_pow700 (PublicInput.R x) B hRB
    have hyIn_B : inputMetric (runInnerFn P.front cfg (raw, sliceBitTape (cap, xs))) ≤
        20 * pow700 * B ^ 701 := by
      have hP2 : 2 ≤ pow700 := two_le_pow700
      have hB700 : 1 ≤ B ^ 700 := Nat.one_le_pow 700 B hB1
      have h2le : 2 ≤ pow700 * B ^ 700 := hP2.trans (Nat.le_mul_of_pos_right pow700 hB700)
      have h1 : outCap (PublicInput.R x) + 2 ≤ 2 * pow700 * B ^ 700 := by
        have h2eq : 2 * pow700 * B ^ 700 = pow700 * B ^ 700 + pow700 * B ^ 700 := by
          rw [two_mul, add_mul]
        exact (Nat.add_le_add hout_le h2le).trans_eq h2eq.symm
      have hmul_eq : 10 * B * (2 * pow700 * B ^ 700) = 20 * pow700 * B ^ 701 := by
        have hgen : ∀ (P Q : ℕ), 10 * B * (2 * P * Q) = 20 * P * (Q * B) := fun P Q => by ring
        rw [pow_succ B 700]; exact hgen pow700 (B ^ 700)
      exact (hyIn_m.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 10 hR2B) h1)).trans_eq hmul_eq
    have henc_raw : inputMetric (PublicInput.encode x) ≤ inputMetric raw :=
      encode_raw_inputMetric_le (PublicInput.encode x)
    have hB_pow : B ≤ B ^ 701 := le_self_pow₀ hB1 (by decide)
    have hsum : inputMetric (PublicInput.encode x) +
        inputMetric (runInnerFn P.front cfg (raw, sliceBitTape (cap, xs))) + 2 ≤
        (20 * pow700 + 2) * B ^ 701 := by
      have h1 : inputMetric (PublicInput.encode x) + 2 ≤ 2 * B ^ 701 :=
        (Nat.add_le_add_right henc_raw 2).trans (hraw2B.trans (Nat.mul_le_mul_left 2 hB_pow))
      rw [Nat.add_right_comm, Nat.add_comm (inputMetric (PublicInput.encode x) + 2), Nat.add_mul]
      exact Nat.add_le_add hyIn_B h1
    calc C_post * (inputMetric (PublicInput.encode x) +
            inputMetric (runInnerFn P.front cfg (raw, sliceBitTape (cap, xs))) + 2) ^ d_post
        ≤ C_post * ((20 * pow700 + 2) * B ^ 701) ^ d_post :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsum _)
      _ = (C_post * (20 * pow700 + 2) ^ d_post) * B ^ (701 * d_post) := by
          rw [mul_pow, ← pow_mul, ← Nat.mul_assoc]
      _ ≤ metricConst C_post d_post * B ^ max 1 (701 * d_post) :=
          Nat.mul_le_mul (by unfold metricConst; exact Nat.le_add_right _ 100)
            (Nat.pow_le_pow_right hB1 (le_max_right _ _))
  · calc inputMetric ((0, 1, [], []) : Output) ≤ 100 := zero_output_inputMetric_le
      _ ≤ metricConst C_post d_post := by unfold metricConst; exact Nat.le_add_left 100 _
      _ ≤ metricConst C_post d_post * B ^ max 1 (701 * d_post) :=
          Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hB1)

private theorem coreWrapped_risk_pos {α Store : Type} [PublicInput α]
    [Layout Store] [Code Store ℕ] [Loader Store] [Layout.MetricBound Store]
    [ClonePlan Store] [RawMetricPlan.Measure Store]
    (P : CoreProvider α Store)
    (guard : ParsedCore × ℕ → Prop) [DecidablePred guard]
    (C_b e_b : ℕ) (cfg : StageCfg)
    {post : List ℕ × Output → Output}
    (hpost_flag : ∀ raw y, (post (raw, y)).1 = y.1)
    (a : ℕ) (x : α) (hm : 1 ≤ (P.core x).net.m)
    (N : ℕ)
    (hcb1 : P.minTape x ≤ coreTapeCapFn C_b e_b ((P.core x).toParsed (PublicInput.R x)))
    (hcap_le_N : coreTapeCapFn C_b e_b ((P.core x).toParsed (PublicInput.R x)) ≤ N)
    (hmt_le_N : P.minTape x ≤ N)
    (hg_N : guard ((P.front (Code.encode (Value := ℕ) (PublicInput.encode x), N)).1, N))
    (hStage2 : ∀ (fl pr : List Parts),
      fl.length = (P.core x).net.m → pr.length ≤ (P.core x).net.n →
      (∀ q ∈ fl, q.1 ≤ outCap (PublicInput.R x) ∧ q.2 ≤ outCap (PublicInput.R x)) →
      (∀ q ∈ pr, q.1 ≤ outCap (PublicInput.R x) ∧ q.2 ≤ outCap (PublicInput.R x)) →
      let raw := Code.encode (Value := ℕ) (PublicInput.encode x)
      let cap := coreTapeCapFn C_b e_b ((P.core x).toParsed (PublicInput.R x))
      let p := (P.core x).toParsed (PublicInput.R x)
      let ell := Nat.clog 2 (PublicInput.R x)
      let w := materializeSeeds (cfg.pkt ell)
      let raw2 := Code.encode (Value := ℕ) (w, raw, cap, fl, pr)
      let r2 := readStage2 (cfg.L2 ell, raw2.length, outCap (PublicInput.R x),
        simulate (VM.frame (cfg.T2 raw.length cap ell) 0 0 (cfg.L2 ell)
          (cfg.T2 raw.length cap ell) (VM.table (MachineKit.Portable.flat cfg.p2))
          (seed (cfg.L2 ell) (cfg.T2 raw.length cap ell) raw2)))
      let y2 := replyToOutput (Exit.exitRun P.evaluator
        (wideCheckPrep (p, w, (P.core x).store, fl, pr))).2
      r2.1 = min (outCap (PublicInput.R x)) y2.1)
    (goodTape : List (Fin 2) → Prop)
    (hfrac : ENNReal.ofReal
      (tapeFraction (coreTapeCapFn C_b e_b ((P.core x).toParsed (PublicInput.R x)))
        (fun bs => ¬ goodTape (bs.map fun b => if b then 1 else 0)) : ℝ) ≤
      ENNReal.ofReal (1 / (PublicInput.R x : ℝ) ^ a))
    (hgood : ∀ bs0 : List (Fin 2),
      bs0.length = coreTapeCapFn C_b e_b ((P.core x).toParsed (PublicInput.R x)) →
      goodTape bs0 →
      let raw := Code.encode (Value := ℕ) (PublicInput.encode x)
      let xs := bs0.map Fin.val
      let ell := Nat.clog 2 (PublicInput.R x)
      let out1 := stage1SimFn cfg ((cfg.L1 ell, cfg.T1 raw.length xs.length ell, outCap (PublicInput.R x)),
        cfg.pkt ell, raw, xs)
      out1.1 = 1 ∧ out1.2.2.1.length = (P.core x).net.m ∧ out1.2.2.2.1.length ≤ (P.core x).net.n ∧
      Exit.flag (Exit.exitRun P.evaluator
        (wideCheckPrep ((P.core x).toParsed (PublicInput.R x),
          materializeSeeds (cfg.pkt ell), (P.core x).store, out1.2.2.1, out1.2.2.2.1))).2 = 1) :
    let raw := Code.encode (Value := ℕ) (PublicInput.encode x)
    ∃ bad : List Bool → Prop,
      (tapeFraction N bad : ℝ) ≤ 1 / (PublicInput.R x : ℝ) ^ a ∧
      ∀ bs : List Bool, bs.length = N → ¬ bad bs →
        (coreWrappedFn P.front guard C_b e_b cfg post
          (raw, bs.map fun b => if b then 1 else 0)).1 = 1 := by
  intro raw
  set p := (P.core x).toParsed (PublicInput.R x)
  set cap := coreTapeCapFn C_b e_b p
  let bad0 : List Bool → Prop := fun bs => ¬ goodTape (bs.map fun b => if b then 1 else 0)
  refine ⟨fun bs => bad0 (bs.take cap), ?_, fun bs hbs hnb => ?_⟩
  · rw [tapeFraction_take_eq cap N hcap_le_N bad0]
    have hpos : (0 : ℝ) ≤ 1 / (PublicInput.R x : ℝ) ^ a := by positivity
    exact (ENNReal.ofReal_le_ofReal_iff hpos).mp hfrac
  · unfold coreWrappedFn; dsimp only
    have hlen_map : (bs.map fun b => if b then 1 else 0).length = N := by simp [hbs]
    rw [hlen_map, if_pos hg_N, P.front_eq x N hmt_le_N]
    dsimp only
    rw [sliceBitTape_of_bools cap bs (by omega)]
    unfold runRawPostFn; rw [hpost_flag]
    let bs0 : List (Fin 2) := (bs.take cap).map fun b => if b then 1 else 0
    have hbs0_len : bs0.length = cap := by simp [bs0, hbs, hcap_le_N]
    have hxs_eq : bs0.map Fin.val = (bs.take cap).map fun b => if b then 1 else 0 := by
      dsimp only [bs0]; rw [List.map_map]
      congr 1; funext b; cases b <;> rfl
    have hgb : goodTape bs0 := by
      dsimp only [bad0] at hnb; by_contra hc; exact hnb hc
    obtain ⟨hout1_fl, hfl1, hpr1, hexit2_fl⟩ := hgood bs0 hbs0_len hgb
    rw [← hxs_eq]
    unfold runInnerFn
    have hbl : (bs0.map Fin.val).length = cap := by simp [hbs0_len]
    rw [hbl] at hout1_fl hfl1 hpr1 hexit2_fl
    rw [hbl, P.front_eq x cap hcb1]
    dsimp only
    have hn' : p.n = (P.core x).net.n := rfl
    have hm' : p.m = (P.core x).net.m := rfl
    have hR' : p.Rpub = PublicInput.R x := rfl
    rw [hn', hm', hR', if_neg (by omega)]
    unfold runPosFn; dsimp only [StageCfg.schedule]
    rw [hbl]
    generalize hout1_def : stage1SimFn cfg ((cfg.L1 (Nat.clog 2 (PublicInput.R x)),
        cfg.T1 raw.length cap (Nat.clog 2 (PublicInput.R x)),
        outCap (PublicInput.R x)), cfg.pkt (Nat.clog 2 (PublicInput.R x)), raw,
        bs0.map Fin.val) = out1
    rw [hout1_def] at hout1_fl hfl1 hpr1 hexit2_fl
    rw [if_pos ⟨hout1_fl, hfl1, hpr1⟩, stage2Sim_eq]; dsimp only
    have hent : (∀ q ∈ out1.2.2.1, q.1 ≤ outCap (PublicInput.R x) ∧ q.2 ≤ outCap (PublicInput.R x)) ∧
        (∀ q ∈ out1.2.2.2.1, q.1 ≤ outCap (PublicInput.R x) ∧ q.2 ≤ outCap (PublicInput.R x)) := by
      rw [← hout1_def, stage1Sim_eq]; exact readStage1_entries_le _
    have hS2 := hStage2 out1.2.2.1 out1.2.2.2.1 hfl1 hpr1 hent.1 hent.2
    dsimp only at hS2
    have hy2_fl1 : (replyToOutput (Exit.exitRun P.evaluator
        (wideCheckPrep (p, materializeSeeds (cfg.pkt (Nat.clog 2 (PublicInput.R x))),
          (P.core x).store, out1.2.2.1, out1.2.2.2.1))).2).1 = 1 := by
      unfold Exit.flag at hexit2_fl; unfold replyToOutput; rw [if_pos hexit2_fl]
    have hc2 : 2 ≤ outCap (PublicInput.R x) := two_le_outCap' (PublicInput.R x)
    have hout2_fl1 : (readStage2 (cfg.L2 (Nat.clog 2 (PublicInput.R x)),
        (Code.encode (Value := ℕ) (materializeSeeds (cfg.pkt (Nat.clog 2 (PublicInput.R x))),
          raw, cap, out1.2.2.1, out1.2.2.2.1)).length,
        outCap (PublicInput.R x),
        simulate (VM.frame (cfg.T2 raw.length cap (Nat.clog 2 (PublicInput.R x))) 0 0
          (cfg.L2 (Nat.clog 2 (PublicInput.R x)))
          (cfg.T2 raw.length cap (Nat.clog 2 (PublicInput.R x)))
          (VM.table (MachineKit.Portable.flat cfg.p2))
          (seed (cfg.L2 (Nat.clog 2 (PublicInput.R x)))
            (cfg.T2 raw.length cap (Nat.clog 2 (PublicInput.R x)))
            (Code.encode (Value := ℕ) (materializeSeeds (cfg.pkt (Nat.clog 2 (PublicInput.R x))),
              raw, cap, out1.2.2.1, out1.2.2.2.1)))))).1 = 1 := by
      rw [hS2, hy2_fl1]; exact Nat.min_eq_right (Nat.le_trans (by decide : 1 ≤ 2) hc2)
    unfold normOutput; rw [if_pos hout2_fl1]; exact hout2_fl1

/-- Generic compiled small-word `VerifiedRegion` solver for any `CoreProvider α Store` with a
post-processor `postRegion` and a computable `minTape` guard `guard`. -/
theorem coreSolverRegionPostGuarded {α Store : Type} [PublicInput α]
    [Layout Store] [Code Store ℕ] [Loader Store] [Layout.MetricBound Store]
    [ClonePlan Store] [RawMetricPlan.Measure Store]
    (P : CoreProvider α Store)
    (C_sz : ℕ)
    (hsz_est : ∀ x : α,
      let ci := P.core x
      PublicInput.size x ≤ C_sz * (solverSize ci.net.n ci.net.m ci.K ci.arity ci.Tbase
        ((ci.Lnum + ci.Lden - 1) / ci.Lden) ci.net.U ci.net.eps + 1))
    (guard : ParsedCore × ℕ → Prop) [DecidablePred guard]
    (guardProbe : CheckedProbe (fun w : WrapBranchIn => guard w.1))
    (hguard_sound : ∀ (x : α) (t : ℕ),
      guard ((P.front (Code.encode (Value := ℕ) (PublicInput.encode x), t)).1, t) →
      P.minTape x ≤ t)
    (hguard_ok : ∀ (x : α) (t : ℕ),
      P.minTape x ≤ t → guard ((P.core x).toParsed (PublicInput.R x), t))
    {post : List ℕ × Output → Output}
    (postRegion : VerifiedRegion post)
    (C_post d_post : ℕ)
    (hpost_flag : ∀ raw y, (post (raw, y)).1 = y.1)
    (hpost_cost : ∀ (x : α) (y : Output),
      postRegion.plan.cost (Code.encode (Value := ℕ) (PublicInput.encode x), y) ≤
        C_post * (PublicInput.size x + y.2.2.1.length + y.2.2.2.length + 1) *
          (logScale x) ^ d_post)
    (hpost_metric : ∀ (x : α) (y : Output),
      inputMetric (post (Code.encode (Value := ℕ) (PublicInput.encode x), y)) ≤
        C_post * (inputMetric (PublicInput.encode x) + inputMetric y + 2) ^ d_post)
    {accepts : α → Output → Prop}
    (hacc : ∀ x y, AcceptsDual (P.core x).inst (P.core x).net.ε (P.core x).net.δ y →
      accepts x (post (Code.encode (Value := ℕ) (PublicInput.encode x), y)))
    (a : ℕ) :
    ∃ (run : List ℕ × List ℕ → Output)
      (R_reg : VerifiedRegion run)
      (C_tape d_tape C_cost d_cost C_met d_met : ℕ),
      ∀ (x : α),
        let raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
        let tapeNeed := C_tape * PublicInput.size x * (logScale x) ^ d_tape
        (∀ xs : List ℕ, (run (raw, xs)).1 = 1 → accepts x (run (raw, xs))) ∧
        (∀ xs : List ℕ, (run (raw, xs)).1 = 0 ∨ (run (raw, xs)).1 = 1) ∧
        (∀ xs : List ℕ,
          R_reg.plan.cost (raw, xs) ≤
            C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost) ∧
        (∀ xs : List ℕ,
          inputMetric (run (raw, xs)) ≤
            C_met * (inputMetric raw + inputMetric xs + PublicInput.R x + 2) ^ d_met) ∧
        (∀ N : ℕ, tapeNeed ≤ N →
          ∃ bad : List Bool → Prop,
            (tapeFraction N bad : ℝ) ≤ 1 / (PublicInput.R x : ℝ) ^ a ∧
            ∀ bs : List Bool, bs.length = N → ¬ bad bs →
              (run (raw, bs.map fun b => if b then 1 else 0)).1 = 1) := by
  -- Step 1: Unpack inner Stage 1 & Stage 2 regions and seed envelopes
  obtain ⟨setupBuild, R1, A_setup, C_w, C1, e1, hR1⟩ :=
    stage1_region P.evaluator P.copyStore P.measureStore
  obtain ⟨R2, C2, e2, hR2⟩ := stage2_region P.evaluator
  obtain ⟨D_base, d_base, C_sm, hSeed⟩ := seedPacket_valid a A_setup C_w P.C_κ P.C_W₀
  -- Step 2: Choose computable tape-cap constants `(C_b, e_b)` and upper budget `bits`
  let C_b : ℕ := (P.C_size + 1) * (C_sz + 1) + C1 * (a + 18) * C_sm ^ e1 + 10
  let e_b : ℕ := e1 + 1
  let C_tape : ℕ := (2 * P.C_size + 1) * C_b + 1
  let d_tape : ℕ := e_b
  let bits : Budget := ⟨C_tape, d_tape⟩
  -- Step 3: Choose `D_cap, d_cap, e_cap` for Stage 1 `metricCap`
  obtain ⟨C_in1_0, hC_in1_0⟩ := parsed_store_bits_metric_le P bits
  let C_in1 := max C_in1_0 (bits.factor + 2 * P.C_size + bits.degree + 4) + 10
  have hC_in1 : ∀ (x : α) (_ : 1 ≤ (P.core x).net.m) (xs : List ℕ),
      xs.length ≤ bits.eval x → (∀ b ∈ xs, b < 2) →
      inputMetric ((P.core x).toParsed (PublicInput.R x), (P.core x).store, xs) ≤
        2 ^ (C_in1 * (Nat.clog 2 (PublicInput.R x) + 1)) :=
    fun x hm xs hlen hbits => parsed_store_metric_of_bits P bits C_in1_0 hC_in1_0 x hm xs hlen hbits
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
  -- Step 5: Fixed schedule `cfg`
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
  -- Step 6: Build guarded small-word `VerifiedRegion`
  obtain ⟨R_wrap, C_wrap, hR_wrap⟩ :=
    coreWrapped_region P.frontRegion guard guardProbe C_b e_b cfg postRegion wideVM_unconditional_cost
  -- Step 7: Reusable `cap` bounds for every `x : α`
  have hcap_bounds : ∀ x : α,
      let ci := P.core x
      let p := ci.toParsed (PublicInput.R x)
      let cap := coreTapeCapFn C_b e_b p
      P.minTape x ≤ cap ∧
      PublicInput.size x ≤ cap ∧
      cap ≤ C_tape * PublicInput.size x * (logScale x) ^ d_tape ∧
      C1 * (a + 18) * C_sm ^ e1 *
        solverSize ci.net.n ci.net.m ci.K ci.arity ci.Tbase
          ((ci.Lnum + ci.Lden - 1) / ci.Lden) ci.net.U ci.net.eps *
          (Nat.clog 2 (PublicInput.R x) + 1) ^ (e1 + 1) ≤ cap := by
    intro x ci p cap
    obtain ⟨hC1, hS1, _, _, _, _⟩ := core_size_bounds P x
    have hv1 : 1 ≤ logScale x := by unfold logScale; omega
    have hpow1 : 1 ≤ (logScale x) ^ e_b := Nat.one_le_pow _ _ hv1
    have hsq_ge := sqrtApprox_ge (ci.net.U / ci.net.eps)
    have hsq_le := sqrtApprox_le (ci.net.U / ci.net.eps)
    set sol := solverSize ci.net.n ci.net.m ci.K ci.arity ci.Tbase
      ((ci.Lnum + ci.Lden - 1) / ci.Lden) ci.net.U ci.net.eps
    set sz := (p.n + p.m * p.arity ^ 2 * (p.arity ^ 2 + p.baseWork) + p.K * (1 + p.baseWork) + 1) *
      ((p.Lnum + p.Lden - 1) / p.Lden) * sqrtApprox (p.U / p.eps)
    have hsol_le_sz : sol ≤ sz := by
      dsimp only [sol, sz, solverSize]
      exact Nat.mul_le_mul_left _ hsq_ge
    have hsz_le_2sol : sz ≤ 2 * sol := by
      dsimp only [sol, sz, solverSize, p, CoreInstance.toParsed, ParsedCore.n, ParsedCore.m,
        ParsedCore.arity, ParsedCore.baseWork, ParsedCore.K, ParsedCore.Lnum, ParsedCore.Lden,
        ParsedCore.U, ParsedCore.eps]
      calc _ ≤ _ * (2 * (Nat.sqrt (ci.net.U / ci.net.eps) + 1)) := Nat.mul_le_mul_left _ hsq_le
        _ = 2 * (_ * (Nat.sqrt (ci.net.U / ci.net.eps) + 1)) := by ring
    have hsol_dom : sol ≤ P.C_size * PublicInput.size x := P.size_dom x
    have hsz_dom : sz + 1 ≤ (2 * P.C_size + 1) * PublicInput.size x := by
      have : (2 * P.C_size + 1) * PublicInput.size x =
          2 * (P.C_size * PublicInput.size x) + PublicInput.size x := by ring
      omega
    have hcap_eq : cap = C_b * (sz + 1) * (logScale x) ^ e_b := rfl
    have hsz_x : PublicInput.size x ≤ C_sz * (sol + 1) := hsz_est x
    have hCb_ge_sz : C_sz ≤ C_b := by
      dsimp only [C_b]
      have h1 : C_sz ≤ (P.C_size + 1) * (C_sz + 1) :=
        calc C_sz ≤ 1 * (C_sz + 1) := by omega
          _ ≤ (P.C_size + 1) * (C_sz + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    have hCb_ge_mt : P.C_size * C_sz ≤ C_b := by
      dsimp only [C_b]
      have h1 : P.C_size * C_sz ≤ (P.C_size + 1) * (C_sz + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    have hCb_ge_need : C1 * (a + 18) * C_sm ^ e1 ≤ C_b := by dsimp only [C_b]; omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc P.minTape x ≤ P.C_size * PublicInput.size x := P.minTape_le x
        _ ≤ P.C_size * (C_sz * (sol + 1)) := Nat.mul_le_mul_left _ hsz_x
        _ = (P.C_size * C_sz) * (sol + 1) := by ring
        _ ≤ C_b * (sz + 1) := Nat.mul_le_mul hCb_ge_mt (by omega)
        _ ≤ C_b * (sz + 1) * (logScale x) ^ e_b := Nat.le_mul_of_pos_right _ hpow1
    · calc PublicInput.size x ≤ C_sz * (sol + 1) := hsz_x
        _ ≤ C_b * (sz + 1) := Nat.mul_le_mul hCb_ge_sz (by omega)
        _ ≤ C_b * (sz + 1) * (logScale x) ^ e_b := Nat.le_mul_of_pos_right _ hpow1
    · rw [hcap_eq]
      calc C_b * (sz + 1) * (logScale x) ^ e_b
          ≤ C_b * ((2 * P.C_size + 1) * PublicInput.size x) * (logScale x) ^ d_tape :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C_b hsz_dom)
        _ = ((2 * P.C_size + 1) * C_b) * PublicInput.size x * (logScale x) ^ d_tape := by ring
        _ ≤ C_tape * PublicInput.size x * (logScale x) ^ d_tape :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp only [C_tape]; omega))
    · rw [hcap_eq]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hCb_ge_need (by omega))
  -- Step 8: Pos-setup bounds for `m ≥ 1`
  have hPosSetup : ∀ (x : α) (hm : 1 ≤ (P.core x).net.m),
      let ci' := coreWithW₀ P x
      let Rpub := PublicInput.R x
      let ell := Nat.clog 2 Rpub
      let pkt := cfg.pkt ell
      let w := materializeSeeds pkt
      SeedsValid a A_setup C_w Rpub ci'.κ ci'.W₀ w ∧
      w.smallSum ≤ C_sm * (ell + 1) ∧
      pkt.2.2.1 ≤ C_ce * (ell + 1) ^ d_ce ∧
      w.baseScale ≤ 2 ^ pkt.2.2.1 ∧
      (∀ (xs : List ℕ), xs.length ≤ bits.eval x → (∀ b ∈ xs, b < 2) →
        C1 * (inputMetric (ci'.toParsed Rpub, ci'.store, xs) + w.baseScale) ^ e1 ≤ w.metricCap) := by
    intro x hm ci' Rpub ell pkt w
    obtain ⟨_, _, _, _, hκ⟩ := scale_pow_bounds P x
    obtain ⟨hSV, hsm, hce, _, hbase_div⟩ := hSeed D_cap d_cap e_cap Rpub (P.R_two x) ci'.κ hκ
    have he1 : 1 ≤ e_cap := by dsimp only [e_cap]; omega
    have hbd : w.baseScale ≤ 2 ^ (pkt.2.2.1 / e_cap) :=
      hbase_div he1 (le_max_left _ _) (le_max_left _ _)
    have hbw : w.baseScale ≤ 2 ^ pkt.2.2.1 :=
      hbd.trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _))
    have hmcap : w.metricCap = 2 ^ pkt.2.2.1 := mat_metricCap pkt
    refine ⟨hSV, hsm, hce, hbw, fun xs hlen hbits => ?_⟩
    have hMin := hC_in1 x hm xs hlen hbits
    obtain ⟨rest, hcap_eq⟩ := seedPacket_capExp' a A_setup C_w P.C_κ P.C_W₀ D_cap d_cap e_cap ell
    have hdiv_ge : C_in1 * (ell + 1) + C1 + e1 + 20 ≤ pkt.2.2.1 / e_cap := by
      change C_in1 * (ell + 1) + C1 + e1 + 20 ≤
        (seedPacket a A_setup C_w P.C_κ P.C_W₀ D_cap d_cap e_cap ell).2.2.1 / e_cap
      rw [hcap_eq, Nat.mul_div_cancel_left _ he1]
      have hd1 : ell + 1 ≤ (ell + 1) ^ d_cap := le_self_pow₀ (Nat.succ_pos _) (by dsimp only [d_cap]; omega)
      have hD : (C_in1 + C1 + e1 + 20) * (ell + 1) ≤ D_cap * (ell + 1) ^ d_cap :=
        Nat.mul_le_mul (le_max_right _ _) hd1
      have hdist : (C_in1 + C1 + e1 + 20) * (ell + 1) =
          C_in1 * (ell + 1) + (C1 + e1 + 20) * (ell + 1) := by ring
      have h1 : C1 + e1 + 20 ≤ (C1 + e1 + 20) * (ell + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos ell)
      omega
    set E := pkt.2.2.1 / e_cap
    have hE_eq : E = pkt.2.2.1 / e_cap := rfl
    have hell_eq : ell = Nat.clog 2 (PublicInput.R x) := rfl
    have hMin_le : inputMetric (ci'.toParsed Rpub, ci'.store, xs) ≤ 2 ^ E :=
      hMin.trans (Nat.pow_le_pow_right (by decide) (by rw [hE_eq, ← hell_eq]; omega))
    have hsum : inputMetric (ci'.toParsed Rpub, ci'.store, xs) + w.baseScale ≤ 2 ^ (E + 1) := by
      rw [pow_succ]; omega
    have hC1pow : C1 ≤ 2 ^ C1 := Nat.lt_two_pow_self.le
    have hmul_div : e_cap * E = pkt.2.2.1 := by
      dsimp only [E, pkt, StageCfg.pkt]; rw [hcap_eq, Nat.mul_div_cancel_left _ he1]
    rw [hmcap]
    have hfin : C1 * (inputMetric (ci'.toParsed Rpub, ci'.store, xs) + w.baseScale) ^ e1 ≤
        2 ^ pkt.2.2.1 := by
      calc C1 * (inputMetric (ci'.toParsed Rpub, ci'.store, xs) + w.baseScale) ^ e1
          ≤ 2 ^ C1 * (2 ^ (E + 1)) ^ e1 := Nat.mul_le_mul hC1pow (Nat.pow_le_pow_left hsum e1)
        _ = 2 ^ (C1 + (E + 1) * e1) := by rw [← pow_mul, ← pow_add]
        _ ≤ 2 ^ pkt.2.2.1 := by
            apply Nat.pow_le_pow_right (by decide); rw [← hmul_div]
            have hdist : e_cap * E = e1 * E + 2 * E := by dsimp only [e_cap]; ring
            have hdist2 : (E + 1) * e1 = e1 * E + e1 := by ring
            omega
    exact hfin
  have hC_ce500 : 500 ≤ C_ce := by
    have he1 : 1 ≤ e_cap := by dsimp only [e_cap]; omega
    have h500 : 500 ≤ 3 * D_base + D_cap + 500 := Nat.le_add_left 500 _
    dsimp only [C_ce]
    exact h500.trans (Nat.le_mul_of_pos_left _ he1)
  -- Step 9: Cost and output-metric exponents
  let d_rx := max P.d_front d_tape
  let C_rx := 2 * P.C_front + C_tape + 2
  let d_cost := max (max (max P.d_front d_post) (max d_tape d_rx))
    (max (2 * d_L1 + d_T1 + d_rx) (2 * d_L2 + d_T2 + d_rx) + 2)
  let C_cost := 20 * P.C_front + 6 * C_tape + 2 * e_b + 200 +
    C_post * (2 * P.C_size + 2) +
    C_wrap * (2 * P.C_front + P.C_size + 2) +
    C_wrap * ((C_L1 + 1) ^ 2 * (C_T1 * C_rx + 1) + (C_L2 + 1) ^ 2 * (C_T2 * C_rx + 1) +
      C_rx + P.C_size + 10)
  let d_met := max 1 (701 * d_post)
  let C_met := metricConst C_post d_post
  refine ⟨coreWrappedFn P.front guard C_b e_b cfg post, R_wrap,
    C_tape, d_tape, C_cost, d_cost, C_met, d_met, fun x => ?_⟩
  intro raw tapeNeed
  have hcb := hcap_bounds x
  dsimp only at hcb
  set p := (P.core x).toParsed (PublicInput.R x)
  set cap := coreTapeCapFn C_b e_b p
  have hStage2 := fun (hm : 1 ≤ (P.core x).net.m) (fl pr : List Parts)
      hfl hpr hfl_b hpr_b =>
    stage2_exact_replay_cap P bits a A_setup C_w C_sm C_ce d_ce C2 e2 K2 Cg2 dg2 R2 hR2
      cfg hC_ce500 ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl
      (fun z => by
        obtain ⟨y, stf, k, W, mM, mT, hy, hr, hc, hW, hWp, _, _, hi, hrm, _, hp⟩ := hex2_raw z
        exact ⟨y, stf, k, W, mM, mT, hy, hr, hc, hW, hWp, hi, hrm, fun j hj => (hp j hj).2.1⟩)
      x hm cap hcb.1 hcb.2.1 hcb.2.2.1
      (hPosSetup x hm).1 (hPosSetup x hm).2.1 (hPosSetup x hm).2.2.1 (hPosSetup x hm).2.2.2.1
      fl pr hfl hpr hfl_b hpr_b
  have hInner := fun (xs : List ℕ) =>
    inner_bounds_and_accepts_cap P cfg a A_setup C_w x cap hcb.1
      (fun hm => (hPosSetup x hm).1) hStage2 (sliceBitTape (cap, xs)) (sliceBitTape_length cap xs)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Unconditional soundness for EVERY `xs : List ℕ`
    intro xs hfl
    unfold coreWrappedFn at hfl ⊢
    dsimp only at hfl ⊢
    by_cases hg : guard ((P.front (raw, xs.length)).1, xs.length)
    · rw [if_pos hg] at hfl ⊢
      have hmt : P.minTape x ≤ xs.length := hguard_sound x xs.length hg
      have hfeq : (P.front (raw, xs.length)).1 = p := by
        rw [P.front_eq x xs.length hmt]
      rw [hfeq] at hfl ⊢
      have hfl' : (runInnerFn P.front cfg (raw, sliceBitTape (cap, xs))).1 = 1 := by
        unfold runRawPostFn at hfl; rwa [hpost_flag] at hfl
      exact hacc x _ ((hInner xs).2.2.2.2.2.2 hfl')
    · rw [if_neg hg] at hfl; norm_num at hfl
  · -- 2. Binary flag for EVERY `xs : List ℕ`
    intro xs
    unfold coreWrappedFn; dsimp only
    split_ifs with hg
    · have hmt : P.minTape x ≤ xs.length := hguard_sound x xs.length hg
      have hfeq : (P.front (raw, xs.length)).1 = p := by
        rw [P.front_eq x xs.length hmt]
      rw [hfeq]; unfold runRawPostFn; rw [hpost_flag]
      exact (hInner xs).1
    · left; rfl
  · -- 3. Near-linear cost for EVERY `xs : List ℕ`
    intro xs
    exact coreWrapped_cost_bound P guard C_b e_b cfg postRegion C_post d_post C_wrap
      C_tape d_tape R_wrap hR_wrap hguard_sound hpost_cost x xs hcb.1 hcb.2.2.1
      (hInner xs).2.2.1 (hInner xs).2.2.2.1
  · -- 4. Polynomial output `inputMetric` for EVERY `xs : List ℕ`
    intro xs
    have hi := hInner xs
    exact coreWrapped_metric_bound P guard C_b e_b cfg C_post d_post hguard_sound hpost_metric x xs
      ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1⟩
  · -- 5. Risk: `∀ N ≥ tapeNeed`, failure probability `≤ 1 / R^a`
    intro N hN
    have hcap_le_N : cap ≤ N := hcb.2.2.1.trans hN
    have hmt_le_N : P.minTape x ≤ N := hcb.1.trans hcap_le_N
    have hg_N : guard ((P.front (raw, N)).1, N) := by
      rw [P.front_eq x N hmt_le_N]
      exact hguard_ok x N hmt_le_N
    by_cases hm : 1 ≤ (P.core x).net.m
    · obtain ⟨goodTape, hfrac, hgood⟩ := stage1_good_replay_cap P bits a A_setup C_w C_sm C_ce d_ce
        C1 e1 K1 Cg1 dg1 setupBuild R1 hR1 cfg hC_ce500
        (seedPacket_reps' a A_setup C_w P.C_κ P.C_W₀ D_cap d_cap e_cap)
        ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl
        (fun z => by
          obtain ⟨y, stf, k, W, mM, mT, hy, hr, hc, hW, hWp, _, _, hi, hrm, _, hp⟩ := hex1_raw z
          exact ⟨y, stf, k, W, mM, mT, hy, hr, hc, hW, hWp, hi, hrm, fun j hj => (hp j hj).2.1⟩)
        x hm cap hcb.1 hcb.2.1 hcb.2.2.1 hcb.2.2.2
        (hPosSetup x hm).1 (hPosSetup x hm).2.1 (hPosSetup x hm).2.2.1 (hPosSetup x hm).2.2.2.1
        (fun xs hlen hbits => (hPosSetup x hm).2.2.2.2 xs (hlen.le.trans hcb.2.2.1) hbits)
      exact coreWrapped_risk_pos P guard C_b e_b cfg hpost_flag a x hm N hcb.1 hcap_le_N hmt_le_N
        hg_N (fun fl pr h1 h2 h3 h4 => (hStage2 hm fl pr h1 h2 h3 h4).1) goodTape hfrac hgood
    · have hm0 : (P.core x).net.m = 0 := by omega
      refine ⟨fun _ => False, ?_, fun bs hbs _ => ?_⟩
      · have htf : tapeFraction N (fun _ => False) = 0 := by unfold tapeFraction; simp
        rw [htf]; simp only [Rat.cast_zero]; positivity
      · unfold coreWrappedFn; dsimp only
        have hlen_map : (bs.map fun b => if b then 1 else 0).length = N := by simp [hbs]
        rw [hlen_map, if_pos hg_N, P.front_eq x N hmt_le_N]
        dsimp only; unfold runRawPostFn; rw [hpost_flag]
        unfold runInnerFn; rw [sliceBitTape_length, P.front_eq x cap hcb.1]
        dsimp only
        have hpm : p.m = (P.core x).net.m := rfl
        rw [hpm, if_pos hm0]; rfl


/-- Generic compiled small-word `VerifiedRegion` solver (no post-processor) for any
`CoreProvider α Store` with a computable `minTape` guard `guard`. -/
theorem coreSolverRegionGuarded {α Store : Type} [PublicInput α]
    [Layout Store] [Code Store ℕ] [Loader Store] [Layout.MetricBound Store]
    [ClonePlan Store] [RawMetricPlan.Measure Store]
    (P : CoreProvider α Store)
    (C_sz : ℕ)
    (hsz_est : ∀ x : α,
      let ci := P.core x
      PublicInput.size x ≤ C_sz * (solverSize ci.net.n ci.net.m ci.K ci.arity ci.Tbase
        ((ci.Lnum + ci.Lden - 1) / ci.Lden) ci.net.U ci.net.eps + 1))
    (guard : ParsedCore × ℕ → Prop) [DecidablePred guard]
    (guardProbe : CheckedProbe (fun w : WrapBranchIn => guard w.1))
    (hguard_sound : ∀ (x : α) (t : ℕ),
      guard ((P.front (Code.encode (Value := ℕ) (PublicInput.encode x), t)).1, t) →
      P.minTape x ≤ t)
    (hguard_ok : ∀ (x : α) (t : ℕ),
      P.minTape x ≤ t → guard ((P.core x).toParsed (PublicInput.R x), t))
    (a : ℕ) :
    ∃ (run : List ℕ × List ℕ → Output)
      (R_reg : VerifiedRegion run)
      (C_tape d_tape C_cost d_cost C_met d_met : ℕ),
      ∀ (x : α),
        let raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
        let tapeNeed := C_tape * PublicInput.size x * (logScale x) ^ d_tape
        (∀ xs : List ℕ, (run (raw, xs)).1 = 1 →
          AcceptsDual (P.core x).inst (P.core x).net.ε (P.core x).net.δ (run (raw, xs))) ∧
        (∀ xs : List ℕ, (run (raw, xs)).1 = 0 ∨ (run (raw, xs)).1 = 1) ∧
        (∀ xs : List ℕ,
          R_reg.plan.cost (raw, xs) ≤
            C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost) ∧
        (∀ xs : List ℕ,
          inputMetric (run (raw, xs)) ≤
            C_met * (inputMetric raw + inputMetric xs + PublicInput.R x + 2) ^ d_met) ∧
        (∀ N : ℕ, tapeNeed ≤ N →
          ∃ bad : List Bool → Prop,
            (tapeFraction N bad : ℝ) ≤ 1 / (PublicInput.R x : ℝ) ^ a ∧
            ∀ bs : List Bool, bs.length = N → ¬ bad bs →
              (run (raw, bs.map fun b => if b then 1 else 0)).1 = 1) :=
  coreSolverRegionPostGuarded P C_sz hsz_est guard guardProbe hguard_sound hguard_ok
    (post := fun z : List ℕ × Output => z.2)
    (verified_moving_action (fun z : List ℕ × Output => z.2))
    1 1 (fun _ _ => rfl)
    (fun x y => by
      change 1 ≤ 1 * (PublicInput.size x + y.2.2.1.length + y.2.2.2.length + 1) * (logScale x) ^ 1
      have h1 : 1 ≤ logScale x := by unfold logScale; omega
      have h2 : 1 ≤ PublicInput.size x + y.2.2.1.length + y.2.2.2.length + 1 := Nat.succ_pos _
      simpa only [one_mul, pow_one] using Nat.succ_le_of_lt (Nat.mul_pos h2 h1))
    (fun x y => by simp only [pow_one, one_mul]; omega)
    (fun _ _ h => h) a

private def trueGuard (_ : ParsedCore × ℕ) : Prop := True
private instance : DecidablePred trueGuard := fun _ => isTrue trivial
private noncomputable def trueGuardProbe : CheckedProbe (fun w : WrapBranchIn => trueGuard w.1) :=
  compile_checked_probe(fun w : WrapBranchIn => trueGuard w.1)

/-- Generic compiled small-word `VerifiedRegion` solver for any `CoreProvider α Store`
with `P.minTape = 0` and `PublicInput.size x ≤ C_sz * (solverSize + 1)`. -/
theorem coreSolverRegion {α Store : Type} [PublicInput α]
    [Layout Store] [Code Store ℕ] [Loader Store] [Layout.MetricBound Store]
    [ClonePlan Store] [RawMetricPlan.Measure Store]
    (P : CoreProvider α Store)
    (hmin : ∀ x : α, P.minTape x = 0)
    (C_sz : ℕ)
    (hsz_est : ∀ x : α,
      let ci := P.core x
      PublicInput.size x ≤ C_sz * (solverSize ci.net.n ci.net.m ci.K ci.arity ci.Tbase
        ((ci.Lnum + ci.Lden - 1) / ci.Lden) ci.net.U ci.net.eps + 1))
    (a : ℕ) :
    ∃ (run : List ℕ × List ℕ → Output)
      (R_reg : VerifiedRegion run)
      (C_tape d_tape C_cost d_cost C_met d_met : ℕ),
      ∀ (x : α),
        let raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
        let tapeNeed := C_tape * PublicInput.size x * (logScale x) ^ d_tape
        (∀ xs : List ℕ, (run (raw, xs)).1 = 1 →
          AcceptsDual (P.core x).inst (P.core x).net.ε (P.core x).net.δ (run (raw, xs))) ∧
        (∀ xs : List ℕ, (run (raw, xs)).1 = 0 ∨ (run (raw, xs)).1 = 1) ∧
        (∀ xs : List ℕ,
          R_reg.plan.cost (raw, xs) ≤
            C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost) ∧
        (∀ xs : List ℕ,
          inputMetric (run (raw, xs)) ≤
            C_met * (inputMetric raw + inputMetric xs + PublicInput.R x + 2) ^ d_met) ∧
        (∀ N : ℕ, tapeNeed ≤ N →
          ∃ bad : List Bool → Prop,
            (tapeFraction N bad : ℝ) ≤ 1 / (PublicInput.R x : ℝ) ^ a ∧
            ∀ bs : List Bool, bs.length = N → ¬ bad bs →
              (run (raw, bs.map fun b => if b then 1 else 0)).1 = 1) :=
  coreSolverRegionGuarded P C_sz hsz_est trueGuard trueGuardProbe
    (fun x _ _ => by rw [hmin x]; exact Nat.zero_le _)
    (fun _ _ _ => trivial) a

/-! ## 5. Concrete Zero-Hypothesis `VerifiedRegion` Solvers -/

private theorem min_add_min_left (c a b : ℕ) : min c (min c a + min c b) = min c (a + b) := by
  omega

private theorem min_max_min (c a b : ℕ) : max (min c a) (min c b) = min c (max a b) := by
  omega

/-- Capped degree tracking of `CircFront.gateStep` for arbitrary `cap ≥ 1`. -/
private theorem gateStep_dag_capped {J K U : ℕ} (B : Fin K)
    (env : CircFront.GateEnv) (pos off sz out cap : ℕ)
    (hcap1 : 1 ≤ cap)
    (hK : B.val < env.1.2.2.2.1)
    (hcap_eq : env.1.2.1 = cap)
    (hdirB : Coordinates.read env.2.2 B.val = (off, sz, out)) :
    ∀ {n : ℕ} (dag : Circuit.DAG J n) (hsz : n ≤ sz)
      (hstream : ∀ (i : ℕ) (hi : i < n) (k : ℕ), k < 3 →
        Coordinates.read env.1.1 (pos + 3 + 4 * i + (k + 1)) =
          Coordinates.read ((gateRows U dag)[i]'(by rw [gateRows_length]; exact hi)) k)
      (maxDeg0 : ℕ) (rows0 : List Rational.RatRow) (degs0 : List ℕ)
      (hdegs_len : off + sz ≤ degs0.length),
      let res := (List.range n).foldl (CircFront.gateStep env)
        ((B.val, 0, pos, maxDeg0), rows0, degs0)
      res.1.1 = B.val ∧
      res.1.2.1 = n ∧
      res.1.2.2.1 = pos ∧
      res.1.2.2.2 =
        (if hout : out < n then max maxDeg0 (min cap (dag.degrees[out]'hout)) else maxDeg0) ∧
      res.2.2.length = degs0.length ∧
      (∀ t, t < off ∨ off + n ≤ t → Coordinates.read res.2.2 t = Coordinates.read degs0 t) ∧
      (∀ i (hi : i < n), Coordinates.read res.2.2 (off + i) = min cap (dag.degrees[i]'hi)) := by
  intro n dag
  induction dag with
  | empty =>
    intro _ _ maxDeg0 rows0 degs0 _
    exact ⟨rfl, rfl, rfl, by simp, rfl, fun _ _ => rfl, fun _ hi => by omega⟩
  | @snoc n dag g ih =>
    intro hsz hstream maxDeg0 rows0 degs0 hdegs_len
    have hstream_prev : ∀ (i : ℕ) (hi : i < n) (k : ℕ), k < 3 →
        Coordinates.read env.1.1 (pos + 3 + 4 * i + (k + 1)) =
          Coordinates.read ((gateRows U dag)[i]'(by rw [gateRows_length]; exact hi)) k := by
      intro i hi k hk
      rw [hstream i (Nat.lt_succ_of_lt hi) k hk]
      simp only [gateRows]
      rw [List.getElem_append_left (by rw [gateRows_length]; exact hi)]
    obtain ⟨hB, hi_eq, hpos, hmd, hdl, hdo_out, hdegs_prev⟩ :=
      ih (Nat.le_of_succ_le hsz) hstream_prev maxDeg0 rows0 degs0 hdegs_len
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := (List.range n).foldl (CircFront.gateStep env) ((B.val, 0, pos, maxDeg0), rows0, degs0)
    have hlt_sz : n < sz := hsz
    have hstream_last : ∀ k < 3, Coordinates.read env.1.1 (pos + 3 + 4 * n + (k + 1)) =
        Coordinates.read (gateRow U g) k := by
      intro k hk
      rw [hstream n (Nat.lt_succ_self n) k hk]
      have hlen : (gateRows U dag).length = n := gateRows_length U dag
      simp [gateRows, List.getElem_append_right hlen.le, hlen]
    have h0 := hstream_last 0 (by omega)
    have h1 := hstream_last 1 (by omega)
    have h2 := hstream_last 2 (by omega)
    unfold CircFront.gateStep; dsimp only
    rw [hB, if_pos hK, hdirB, hi_eq, if_pos hlt_sz, hpos, h0, h1, h2, hcap_eq]
    have hdg_eq : (if Coordinates.read (gateRow U g) 0 = 0 ∨
          Coordinates.read (gateRow U g) 0 = 1 then 1
        else if Coordinates.read (gateRow U g) 0 = 2 then
          max (Coordinates.read st.2.2 (off + Coordinates.read (gateRow U g) 1))
            (Coordinates.read st.2.2 (off + Coordinates.read (gateRow U g) 2))
        else min cap (Coordinates.read st.2.2 (off + Coordinates.read (gateRow U g) 1) +
          Coordinates.read st.2.2 (off + Coordinates.read (gateRow U g) 2))) =
        min cap (g.degree dag.degrees) := by
      cases g with
      | input j =>
        simp [gateRow, Coordinates.read, Circuit.Gate.degree, hcap1]
      | constant a ha =>
        simp [gateRow, Coordinates.read, Circuit.Gate.degree, hcap1]
      | add i j =>
        have hr0 : Coordinates.read (gateRow U (.add i j : Circuit.Gate J n)) 0 = 2 := rfl
        have hr1 : Coordinates.read (gateRow U (.add i j : Circuit.Gate J n)) 1 = i.val := rfl
        have hr2 : Coordinates.read (gateRow U (.add i j : Circuit.Gate J n)) 2 = j.val := rfl
        rw [hr0, hr1, hr2]; simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, or_self, ↓reduceIte]
        rw [hdegs_prev i.val i.isLt, hdegs_prev j.val j.isLt, min_max_min]
        rfl
      | mul i j =>
        have hr0 : Coordinates.read (gateRow U (.mul i j : Circuit.Gate J n)) 0 = 3 := rfl
        have hr1 : Coordinates.read (gateRow U (.mul i j : Circuit.Gate J n)) 1 = i.val := rfl
        have hr2 : Coordinates.read (gateRow U (.mul i j : Circuit.Gate J n)) 2 = j.val := rfl
        rw [hr0, hr1, hr2]
        simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, or_self, ↓reduceIte,
          show (3 : ℕ) ≠ 2 by decide]
        rw [hdegs_prev i.val i.isLt, hdegs_prev j.val j.isLt, min_add_min_left]
        rfl
      | div i j =>
        have hr0 : Coordinates.read (gateRow U (.div i j : Circuit.Gate J n)) 0 = 4 := rfl
        have hr1 : Coordinates.read (gateRow U (.div i j : Circuit.Gate J n)) 1 = i.val := rfl
        have hr2 : Coordinates.read (gateRow U (.div i j : Circuit.Gate J n)) 2 = j.val := rfl
        rw [hr0, hr1, hr2]
        simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, or_self, ↓reduceIte,
          show (4 : ℕ) ≠ 2 by decide]
        rw [hdegs_prev i.val i.isLt, hdegs_prev j.val j.isLt, min_add_min_left]
        rfl
    have hoff_lt_d : off + n < st.2.2.length := by rw [hdl]; omega
    refine ⟨rfl, rfl, rfl, ?_, by simp [hdl], ?_, ?_⟩
    · dsimp only
      by_cases hout : out = n
      · subst hout
        rw [if_pos rfl, dif_pos (Nat.lt_succ_self _), hdg_eq, hmd, dif_neg (Nat.lt_irrefl _)]
        simp [Circuit.DAG.degrees]
      · rw [if_neg (Ne.symm hout)]
        by_cases hout_lt : out < n
        · rw [dif_pos (Nat.lt_succ_of_lt hout_lt), hmd, dif_pos hout_lt]
          simp [Circuit.DAG.degrees, hout_lt]
        · rw [dif_neg (by omega), hmd, dif_neg hout_lt]
    · intro t ht
      have hne : off + n ≠ t := by omega
      rw [← hdo_out t (by omega)]
      by_cases htl : t < st.2.2.length
      · unfold Coordinates.read
        rw [List.getElem?_eq_getElem (by simp [htl]), List.getElem_set_ne hne,
          List.getElem?_eq_getElem htl]
      · unfold Coordinates.read
        rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · have hne : off + n ≠ off + i := by omega
        have hi_lt : off + i < st.2.2.length := by rw [hdl]; omega
        unfold Coordinates.read
        rw [List.getElem?_eq_getElem (by simp [hi_lt]), List.getElem_set_ne hne]
        have hp := hdegs_prev i hlt
        unfold Coordinates.read at hp
        rw [List.getElem?_eq_getElem hi_lt] at hp
        simpa [Circuit.DAG.degrees, hlt] using hp
      · unfold Coordinates.read
        rw [List.getElem?_eq_getElem (by simp [hoff_lt_d]), List.getElem_set_self]
        simpa [Circuit.DAG.degrees, Coordinates.read] using hdg_eq

private theorem gateRow_len (U : ℕ) {J n : ℕ} (g : Circuit.Gate J n) :
    (gateRow U g).length = 3 := by
  cases g <;> rfl

private theorem gateRows_row_len (U : ℕ) {J : ℕ} {n : ℕ} (d : Circuit.DAG J n) :
    ∀ r ∈ gateRows U d, r.length = 3 := by
  induction d with
  | empty => intro r hr; simp [gateRows] at hr
  | snoc d g ih =>
    intro r hr
    simp only [gateRows, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact ih r hr
    · exact gateRow_len U g

/-- Exact capped-degree characterization of `CircFront.frontOut` for ANY `tapeLen : ℕ`. -/
theorem circFront_Lnum_eq (x : CircInput) (tapeLen : ℕ) :
    (CircFront.frontOut (Code.encode (Value := ℕ) (PublicInput.encode x), tapeLen)).1.Lnum =
      2 * min (tapeLen + 1) x.1.degree := by
  let d := x.1
  let z := CircFront.parseHdr (Code.encode (Value := ℕ) d.sections, tapeLen)
  have hz : z = ((Code.encode (Value := ℕ) d.sections, tapeLen),
      ((d.n, d.m, d.J, d.K), (d.U, d.eps, d.delta), tapeLen)) :=
    CircFront.parseHdr_exact d tapeLen
  have hdir_all := CircFront.dirFold_exact d tapeLen
  let dirRes := (List.range (CircFront.hdrK z.2)).foldl (CircFront.dirStep z)
    ((CircFront.circuitPos0 z.2, 0, 0), (List.range (CircFront.hdrK z.2)).map (CircFront.zeroDirEntry (CircFront.hdrK z.2)))
  have hK_z : CircFront.hdrK z.2 = d.K := by rw [hz]; rfl
  have htot : dirRes.1.2.1 = CircFront.blockOffset d d.K := by
    dsimp only [dirRes]; rw [hK_z]; exact hdir_all.2.1
  have hdir_at : ∀ B : Fin d.K, Coordinates.read dirRes.2 B.val =
      (CircFront.blockOffset d B.val, (d.cost B).circuit.size, (d.cost B).circuit.out.val) := by
    intro B; dsimp only [dirRes]; rw [hK_z]; exact hdir_all.2.2.2.2 B
  let blocks := (List.range (CircFront.hdrJ z.2)).map (CircFront.blockEntry z)
  let ranks := ((List.range (CircFront.hdrJ z.2)).foldl (CircFront.rankStep (CircFront.hdrJ z.2, blocks))
    (1, (List.range (CircFront.hdrK z.2)).map (CircFront.zeroNatEntry (CircFront.hdrK z.2)),
      (List.range (CircFront.hdrJ z.2)).map (CircFront.zeroNatEntry (CircFront.hdrJ z.2)))).2.2
  let tot := dirRes.1.2.1
  let rows0 := (List.range tot).map (CircFront.zeroRowEntry tot)
  let degs0 := (List.range tot).map (CircFront.zeroNatEntry tot)
  let env : CircFront.GateEnv :=
    ((z.1.1, CircFront.hdrTape z.2 + 1, CircFront.hdrU z.2, CircFront.hdrK z.2,
      tot + CircFront.hdrK z.2), ranks, dirRes.2)
  have hfold_b : ∀ b ≤ d.K,
      let st := (List.range (CircFront.blockOffset d b + b)).foldl (CircFront.gateStep env)
        ((0, 0, CircFront.circuitPos0 z.2, 1), rows0, degs0)
      st.1.1 = b ∧ st.1.2.1 = 0 ∧ st.1.2.2.1 = CircFront.blockPos d b ∧
      st.1.2.2.2 = min (tapeLen + 1) (max 1 ((Finset.univ.filter fun B : Fin d.K => B.val < b).sup
        (fun B => (d.cost B).circuit.formalDegree))) ∧
      st.2.2.length = CircFront.blockOffset d d.K := by
    intro b
    induction b with
    | zero =>
      intro _
      rw [CircFront.blockOffset_zero, Nat.add_zero, List.range_zero, List.foldl_nil]
      refine ⟨rfl, rfl, ?_, by simp, by simp [degs0, tot, htot]⟩
      rw [hz]; unfold CircFront.circuitPos0 CircFront.blockPos CircFront.blockOffset
        CircFront.hdrM CircFront.hdrN CircFront.hdrJ; simp
    | succ b ih =>
      intro hb
      obtain ⟨hB, hi0, hpos, hmd, hdl⟩ := ih (Nat.le_of_succ_le hb)
      set B0 : Fin d.K := ⟨b, hb⟩
      set sz := (d.cost B0).circuit.size
      set off := CircFront.blockOffset d b
      have hstep_split : CircFront.blockOffset d (b + 1) + (b + 1) =
          (CircFront.blockOffset d b + b) + sz + 1 := by
        rw [CircFront.blockOffset_succ d hb]; dsimp only [sz, B0]; omega
      rw [hstep_split, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.range_add, List.foldl_append]
      set st0 := (List.range (CircFront.blockOffset d b + b)).foldl (CircFront.gateStep env)
        ((0, 0, CircFront.circuitPos0 z.2, 1), rows0, degs0)
      have hfold_shift : ∀ (L : List ℕ) (init : CircFront.GateSt),
          (L.map (fun t => CircFront.blockOffset d b + b + t)).foldl (CircFront.gateStep env) init =
          L.foldl (CircFront.gateStep env) init := by
        intro L; induction L with
        | nil => intro _; rfl
        | cons a L ihL => intro init; exact ihL (CircFront.gateStep env init a)
      rw [hfold_shift]
      have hst0_eq : st0 = ((B0.val, 0, CircFront.blockPos d b, st0.1.2.2.2), st0.2.1, st0.2.2) := by
        rcases st0 with ⟨⟨s1, s2, s3, s4⟩, s5, s6⟩
        dsimp only at hB hi0 hpos ⊢; subst hB hi0 hpos; rfl
      have hK_lt : B0.val < env.1.2.2.2.1 := by change b < CircFront.hdrK z.2; rw [hz]; exact hb
      have hcap_eq : env.1.2.1 = tapeLen + 1 := by change CircFront.hdrTape z.2 + 1 = _; rw [hz]; rfl
      have hoff_sz : off + sz ≤ CircFront.blockOffset d d.K := by
        rw [← CircFront.blockOffset_succ d hb]
        have hmono : ∀ m1 m2, m1 ≤ m2 → CircFront.blockOffset d m1 ≤ CircFront.blockOffset d m2 := by
          intro m1 m2 hm; unfold CircFront.blockOffset
          have : List.range m2 = List.range m1 ++ (List.range (m2 - m1)).map (fun t => m1 + t) := by
            rw [← List.range_add, Nat.add_sub_of_le hm]
          rw [this, List.map_append, List.sum_append]; omega
        exact hmono (b + 1) d.K hb
      have hstream_B0 : ∀ (i : ℕ) (hi : i < sz) (k : ℕ), k < 3 →
          Coordinates.read env.1.1 (CircFront.blockPos d b + 3 + 4 * i + (k + 1)) =
            Coordinates.read ((gateRows d.U (d.cost B0).circuit.dag)[i]'(by
              rw [gateRows_length]; exact hi)) k := by
        intro i hi k hk
        have henv1 : env.1.1 = Code.encode (Value := ℕ) d.sections := by change z.1.1 = _; rw [hz]
        rw [henv1]
        have hoff_lt : 3 + 4 * i + (k + 1) < (CircFront.circTableEnc d B0).length := by
          rw [CircFront.circTableEnc_len]; dsimp only [sz] at hi; omega
        have hread := CircFront.read_circTable d B0 (3 + 4 * i + (k + 1)) hoff_lt
        have hidx : CircFront.blockPos d B0.val + (3 + 4 * i + (k + 1)) =
            CircFront.blockPos d b + 3 + 4 * i + (k + 1) := by dsimp only [B0]; omega
        rw [← hidx, hread]; unfold CircFront.circTableEnc
        have h3 : Coordinates.read ((1 + (d.cost B0).circuit.size) :: 1 :: (d.cost B0).circuit.out.val ::
            (gateRows d.U (d.cost B0).circuit.dag).flatMap (fun r => r.length :: r))
            (3 + 4 * i + (k + 1)) =
          Coordinates.read ((gateRows d.U (d.cost B0).circuit.dag).flatMap (fun r => r.length :: r))
            (4 * i + (k + 1)) := by
          have hsub : 3 + 4 * i + (k + 1) = (4 * i + (k + 1)) + 3 := by omega
          rw [hsub]; rfl
        rw [h3]
        have hfl := CircFront.read_flatMap_const (gateRows d.U (d.cost B0).circuit.dag)
          (fun r => r.length :: r) 4
          (fun r hr => by simp [gateRows_row_len d.U _ r hr])
          (by rw [gateRows_length]; exact hi) (show k + 1 < 4 by omega)
        simpa [Coordinates.read] using hfl
      rw [hst0_eq]
      obtain ⟨hB1, hi1, hpos1, hmd1, hdl1, _, _⟩ :=
        gateStep_dag_capped (U := d.U) B0 env (CircFront.blockPos d b) off sz
          (d.cost B0).circuit.out.val (tapeLen + 1) (Nat.succ_pos _) hK_lt hcap_eq (hdir_at B0)
          (d.cost B0).circuit.dag le_rfl hstream_B0 st0.1.2.2.2 st0.2.1 st0.2.2
          (by rw [hdl]; exact hoff_sz)
      set st1 := (List.range sz).foldl (CircFront.gateStep env)
        ((B0.val, 0, CircFront.blockPos d b, st0.1.2.2.2), st0.2.1, st0.2.2)
      have hstep_end : CircFront.gateStep env st1 (CircFront.blockOffset d b + b + sz) =
          ((b + 1, 0, CircFront.blockPos d (b + 1), st1.1.2.2.2), st1.2.1, st1.2.2) := by
        unfold CircFront.gateStep; dsimp only
        rw [hB1, if_pos hK_lt, hdir_at B0, hi1, if_neg (Nat.lt_irrefl _), hpos1]
        have hp_next : CircFront.blockPos d b + 3 + 4 * sz = CircFront.blockPos d (b + 1) := by
          unfold CircFront.blockPos; rw [CircFront.blockOffset_succ d hb]; dsimp only [sz, B0]; omega
        rw [hp_next]
      rw [hstep_end]
      refine ⟨rfl, rfl, rfl, ?_, by rw [hdl1, hdl]⟩
      rw [hmd1, dif_pos (d.cost B0).circuit.out.isLt, hmd, min_max_min]
      have hset : (Finset.univ.filter fun B : Fin d.K => B.val < b + 1) =
          insert B0 (Finset.univ.filter fun B : Fin d.K => B.val < b) := by
        ext B; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hlt
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
          · exact Or.inr h
          · exact Or.inl (Fin.ext h)
        · rintro (rfl | h) <;> [exact Nat.lt_succ_self b; exact Nat.lt_succ_of_lt h]
      rw [hset, Finset.sup_insert]
      change min (tapeLen + 1) (max (max 1 _) (d.cost B0).circuit.formalDegree) = _
      congr 1; omega
  have hfin := hfold_b d.K le_rfl
  have hfilt : (Finset.univ.filter fun B : Fin d.K => B.val < d.K) = Finset.univ := by
    ext B; simp
  rw [hfilt] at hfin
  change 2 * ((List.range (tot + CircFront.hdrK z.2)).foldl (CircFront.gateStep env)
    ((0, 0, CircFront.circuitPos0 z.2, 1), rows0, degs0)).1.2.2.2 = _
  rw [show tot + CircFront.hdrK z.2 = CircFront.blockOffset d d.K + d.K by
    dsimp only [tot]; rw [htot, hK_z]]
  rw [hfin.2.2.2.1]
  rfl

theorem circFront_Lnum_le_iff (x : CircInput) (tapeLen : ℕ) :
    (CircFront.frontOut (Code.encode (Value := ℕ) (PublicInput.encode x), tapeLen)).1.Lnum ≤
      2 * tapeLen ↔ x.1.degree ≤ tapeLen := by
  rw [circFront_Lnum_eq x tapeLen]
  omega

private def circGuard (w : ParsedCore × ℕ) : Prop := w.1.Lnum ≤ 2 * w.2
private instance : DecidablePred circGuard :=
  fun w => inferInstanceAs (Decidable (w.1.Lnum ≤ 2 * w.2))
private noncomputable def circGuardProbe : CheckedProbe (fun w : WrapBranchIn => circGuard w.1) :=
  compile_checked_probe(fun w : WrapBranchIn => circGuard w.1)

/-- Standalone compiled small-word `VerifiedRegion` solver for `CircInput`, returning
`AcceptsDual` (primal flows + certifying dual vertex potentials `y.price`) with unconditional
soundness for every `xs : List ℕ` and failure probability `≤ 1 / R^a`. -/
theorem circSolverRegion (a : ℕ) :
    ∃ (run : List ℕ × List ℕ → Output)
      (R_reg : VerifiedRegion run)
      (C_tape d_tape C_cost d_cost C_met d_met : ℕ),
      ∀ (x : CircInput),
        let raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
        let tapeNeed := C_tape * PublicInput.size x * (logScale x) ^ d_tape
        (∀ xs : List ℕ, (run (raw, xs)).1 = 1 →
          AcceptsDual (x.1.problem x.2.toShape) x.1.ε x.1.δ (run (raw, xs))) ∧
        (∀ xs : List ℕ, (run (raw, xs)).1 = 0 ∨ (run (raw, xs)).1 = 1) ∧
        (∀ xs : List ℕ,
          R_reg.plan.cost (raw, xs) ≤
            C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost) ∧
        (∀ xs : List ℕ,
          inputMetric (run (raw, xs)) ≤
            C_met * (inputMetric raw + inputMetric xs + PublicInput.R x + 2) ^ d_met) ∧
        (∀ N : ℕ, tapeNeed ≤ N →
          ∃ bad : List Bool → Prop,
            (tapeFraction N bad : ℝ) ≤ 1 / (PublicInput.R x : ℝ) ^ a ∧
            ∀ bs : List Bool, bs.length = N → ¬ bad bs →
              (run (raw, bs.map fun b => if b then 1 else 0)).1 = 1) := by
  obtain ⟨E, E_A, _, hE⟩ := circuit_implements_tight
  let P : CoreProvider CircInput CircuitStore := CircFront.mkCircProvider E E_A hE
  have hsz_est : ∀ x : CircInput,
      let ci := P.core x
      PublicInput.size x ≤ 1 * (solverSize ci.net.n ci.net.m ci.K ci.arity ci.Tbase
        ((ci.Lnum + ci.Lden - 1) / ci.Lden) ci.net.U ci.net.eps + 1) := fun x => by
    have hD : x.1.degree ≤ ((P.core x).Lnum + (P.core x).Lden - 1) / (P.core x).Lden := by
      change x.1.degree ≤ (2 * x.1.degree + 1 - 1) / 1; omega
    have h1 : PublicInput.size x ≤ solverSize (P.core x).net.n (P.core x).net.m (P.core x).K
        (P.core x).arity (P.core x).Tbase
        (((P.core x).Lnum + (P.core x).Lden - 1) / (P.core x).Lden)
        (P.core x).net.U (P.core x).net.eps := by
      change solverSize x.1.n x.1.m x.1.K (blockArity x.1.block)
          (x.1.size + blockArity x.1.block + 1) x.1.degree x.1.U x.1.eps ≤ _
      unfold solverSize
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD)
    omega
  exact coreSolverRegionGuarded P 1 hsz_est circGuard circGuardProbe
    (fun x t hg => (circFront_Lnum_le_iff x t).mp hg)
    (fun x t ht => by
      change x.1.degree ≤ t at ht
      change 2 * x.1.degree ≤ 2 * t; omega)
    a

/-- Standalone compiled small-word `VerifiedRegion` solver for `SqOverLinInput`, returning
`SqOverLinInput.acceptsDual` (primal flows + certifying dual vertex potentials `y.price`) with
unconditional soundness for every `xs : List ℕ` and failure probability `≤ 1 / R^a`. -/
theorem sqOverLinDualSolverRegion (a : ℕ) :
    ∃ (run : List ℕ × List ℕ → Output)
      (R_reg : VerifiedRegion run)
      (C_tape d_tape C_cost d_cost C_met d_met : ℕ),
      ∀ (x : SqOverLinInput),
        let raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
        let tapeNeed := C_tape * PublicInput.size x * (logScale x) ^ d_tape
        (∀ xs : List ℕ, (run (raw, xs)).1 = 1 → SqOverLinInput.acceptsDual x (run (raw, xs))) ∧
        (∀ xs : List ℕ, (run (raw, xs)).1 = 0 ∨ (run (raw, xs)).1 = 1) ∧
        (∀ xs : List ℕ,
          R_reg.plan.cost (raw, xs) ≤
            C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost) ∧
        (∀ xs : List ℕ,
          inputMetric (run (raw, xs)) ≤
            C_met * (inputMetric raw + inputMetric xs + PublicInput.R x + 2) ^ d_met) ∧
        (∀ N : ℕ, tapeNeed ≤ N →
          ∃ bad : List Bool → Prop,
            (tapeFraction N bad : ℝ) ≤ 1 / (PublicInput.R x : ℝ) ^ a ∧
            ∀ bs : List Bool, bs.length = N → ¬ bad bs →
              (run (raw, bs.map fun b => if b then 1 else 0)).1 = 1) := by
  obtain ⟨A, P0, hP0⟩ := sqProvider_exists
  -- Replace `front`/`minTape` with explicit `sqFront`/`0` (preserving `core`).
  let C_front := max P0.C_front 400
  let d_front := max P0.d_front 2
  have hlog1 : ∀ x : SqOverLinInput, 1 ≤ logScale x := fun _ => by unfold logScale; omega
  let P : CoreProvider SqOverLinInput CircuitStore :=
    { P0 with
      front := sqFront
      frontRegion := sqFrontRegion
      C_front := C_front
      d_front := d_front
      minTape := fun _ => 0
      minTape_le := fun _ => Nat.zero_le _
      front_eq := fun x t _ => by rw [hP0]; exact sqFront_eq A x t
      front_cost := fun x t => by
        let extra : List (List (List ℕ)) :=
          [[[x.1.J, x.1.K]],
           List.ofFn fun e => [(x.1.group e).val, x.1.coeff e],
           List.ofFn fun j => [(x.1.block j).val],
           List.ofFn fun B => [(x.1.numGroup B).val, (x.1.denGroup B).val, x.1.offset B]]
        have hhdr := netHeader_getD x.1.toNetData extra
        have hex := sqSections_extra_getD x.1
        have hc := sqFrontRegion_cost (Code.encode (Value := ℕ) (PublicInput.encode x), t)
        dsimp only [netEnd] at hex hc
        change (Code.encode (Value := ℕ) (PublicInput.encode x)).getD 3 0 = x.1.n ∧
          (Code.encode (Value := ℕ) (PublicInput.encode x)).getD 4 0 = x.1.m ∧ _ at hhdr
        change (Code.encode (Value := ℕ) (PublicInput.encode x)).getD
            (10 + 9 * x.1.m + 3 * x.1.n + 2) 0 = x.1.J ∧
          (Code.encode (Value := ℕ) (PublicInput.encode x)).getD
            (10 + 9 * x.1.m + 3 * x.1.n + 3) 0 = x.1.K ∧ _ at hex
        rw [hhdr.1, hhdr.2.1, hex.1, hex.2.1] at hc
        have hJm : x.1.J ≤ x.1.m := by
          simpa using Fintype.card_le_of_surjective x.1.group x.2.onto
        have hk1 : 1 ≤ blockArity x.1.block := le_max_left 1 _
        have hsz : x.1.n + x.1.m + x.1.J + x.1.K + 1 ≤ 2 * PublicInput.size x := by
          change _ ≤ 2 * solverSize x.1.n x.1.m x.1.K (blockArity x.1.block)
            (blockArity x.1.block + 8) 3 x.1.U x.1.eps
          unfold solverSize
          have h1 : 1 ≤ (blockArity x.1.block) ^ 2 * ((blockArity x.1.block) ^ 2 +
              (blockArity x.1.block + 8)) := by nlinarith
          have h2 : x.1.m ≤ x.1.m * ((blockArity x.1.block) ^ 2 *
              ((blockArity x.1.block) ^ 2 + (blockArity x.1.block + 8))) :=
            Nat.le_mul_of_pos_right _ h1
          have h3 : x.1.K ≤ x.1.K * (1 + (blockArity x.1.block + 8)) :=
            Nat.le_mul_of_pos_right _ (by omega)
          have h4 : 1 ≤ Nat.sqrt (x.1.U / x.1.eps) + 1 := Nat.succ_pos _
          have h5 : x.1.n + x.1.m + x.1.K + 1 ≤
              x.1.n + x.1.m * (blockArity x.1.block) ^ 2 *
                ((blockArity x.1.block) ^ 2 + (blockArity x.1.block + 8)) +
                x.1.K * (1 + (blockArity x.1.block + 8)) + 1 := by rw [Nat.mul_assoc]; omega
          nlinarith
        have hCf : 200 ≤ C_front := by dsimp only [C_front]; omega
        calc sqFrontRegion.plan.cost _
            ≤ 100 * (x.1.n + x.1.m + x.1.J + x.1.K + 1) := hc
          _ ≤ 100 * (2 * PublicInput.size x) := Nat.mul_le_mul_left 100 hsz
          _ = 200 * PublicInput.size x := by ring
          _ ≤ C_front * (PublicInput.size x + 1) := Nat.mul_le_mul hCf (by omega)
          _ ≤ C_front * (PublicInput.size x + 1) * (logScale x) ^ d_front :=
              Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (hlog1 x))
      copyStore_cost := fun x =>
        (P0.copyStore_cost x).trans (Nat.mul_le_mul
          (Nat.mul_le_mul_right _ (le_max_left _ _))
          (Nat.pow_le_pow_right (hlog1 x) (le_max_left _ _)))
      measureStore_cost := fun x =>
        (P0.measureStore_cost x).trans (Nat.mul_le_mul
          (Nat.mul_le_mul_right _ (le_max_left _ _))
          (Nat.pow_le_pow_right (hlog1 x) (le_max_left _ _)))
      store_metric := fun x =>
        (P0.store_metric x).trans (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
      encode_len := fun x =>
        (P0.encode_len x).trans (Nat.mul_le_mul
          (Nat.mul_le_mul_right _ (le_max_left _ _))
          (Nat.pow_le_pow_right (hlog1 x) (le_max_left _ _)))
      encode_metric := fun x =>
        (P0.encode_metric x).trans (Nat.mul_le_mul
          (le_max_left _ _) (Nat.pow_le_pow_right (by omega) (le_max_left _ _))) }
  have hsz_est : ∀ x : SqOverLinInput,
      let ci := P.core x
      PublicInput.size x ≤ 1 * (solverSize ci.net.n ci.net.m ci.K ci.arity ci.Tbase
        ((ci.Lnum + ci.Lden - 1) / ci.Lden) ci.net.U ci.net.eps + 1) := fun x => by
    have hc : P.core x = sqCoreInstance A x := congrFun hP0 x
    rw [hc]
    have h1 : PublicInput.size x ≤ solverSize (sqCoreInstance A x).net.n (sqCoreInstance A x).net.m
        (sqCoreInstance A x).K (sqCoreInstance A x).arity (sqCoreInstance A x).Tbase
        (((sqCoreInstance A x).Lnum + (sqCoreInstance A x).Lden - 1) / (sqCoreInstance A x).Lden)
        (sqCoreInstance A x).net.U (sqCoreInstance A x).net.eps := by
      dsimp only [sqCoreInstance, CoreInstance.arity]
      change solverSize x.1.n x.1.m x.1.K (blockArity x.1.block)
          (blockArity x.1.block + 8) 3 x.1.U x.1.eps ≤
        solverSize x.1.n x.1.m x.1.K (blockArity x.1.block)
          (blockArity x.1.block + 8) ((6 + 1 - 1) / 1) x.1.U x.1.eps
      unfold solverSize
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by decide))
    omega
  obtain ⟨run, R_reg, C_tape, d_tape, C_cost, d_cost, C_met, d_met, hspec⟩ :=
    coreSolverRegion P (fun _ => rfl) 1 hsz_est a
  refine ⟨run, R_reg, C_tape, d_tape, C_cost, d_cost, C_met, d_met, fun x => ?_⟩
  obtain ⟨hsound, hbin, hcost, hmet, hrisk⟩ := hspec x
  refine ⟨fun xs h1 => ?_, hbin, hcost, hmet, hrisk⟩
  have had := hsound xs h1
  have hc : P.core x = sqCoreInstance A x := congrFun hP0 x
  rw [hc] at had
  exact sqOverLin_acceptsDual_of_core A x _ had

/-- Standalone compiled small-word `VerifiedRegion` solver for `MinCostInput`, returning
`MinCostInput.acceptsDual` (primal flows + certifying dual vertex potentials `y.price`) with
unconditional soundness for every `xs : List ℕ` and failure probability `≤ 1 / R^a`. -/
theorem minCostDualSolverRegion (a : ℕ) :
    ∃ (run : List ℕ × List ℕ → Output)
      (R_reg : VerifiedRegion run)
      (C_tape d_tape C_cost d_cost C_met d_met : ℕ),
      ∀ (x : MinCostInput),
        let raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
        let tapeNeed := C_tape * PublicInput.size x * (logScale x) ^ d_tape
        (∀ xs : List ℕ, (run (raw, xs)).1 = 1 → MinCostInput.acceptsDual x (run (raw, xs))) ∧
        (∀ xs : List ℕ, (run (raw, xs)).1 = 0 ∨ (run (raw, xs)).1 = 1) ∧
        (∀ xs : List ℕ,
          R_reg.plan.cost (raw, xs) ≤
            C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost) ∧
        (∀ xs : List ℕ,
          inputMetric (run (raw, xs)) ≤
            C_met * (inputMetric raw + inputMetric xs + PublicInput.R x + 2) ^ d_met) ∧
        (∀ N : ℕ, tapeNeed ≤ N →
          ∃ bad : List Bool → Prop,
            (tapeFraction N bad : ℝ) ≤ 1 / (PublicInput.R x : ℝ) ^ a ∧
            ∀ bs : List Bool, bs.length = N → ¬ bad bs →
              (run (raw, bs.map fun b => if b then 1 else 0)).1 = 1) := by
  obtain ⟨A, P0, hP0⟩ := minCostProvider_exists
  let C_front := max P0.C_front 100
  let d_front := max P0.d_front 2
  have hlog1 : ∀ x : MinCostInput, 1 ≤ logScale x := fun _ => by unfold logScale; omega
  let P : CoreProvider MinCostInput CircuitStore :=
    { P0 with
      front := minCostFront
      frontRegion := minCostFrontRegion
      C_front := C_front
      d_front := d_front
      minTape := fun _ => 0
      minTape_le := fun _ => Nat.zero_le _
      front_eq := fun x t _ => by rw [hP0 x]; exact minCostFront_eq A x t
      front_cost := fun x t => by
        let extra : List (List (List ℕ)) :=
          [List.ofFn fun e : Fin x.1.m => NetData.signed (x.1.cost e)]
        have hhdr := netHeader_getD x.1.toNetData extra
        have hc := minCostFrontRegion_cost (Code.encode (Value := ℕ) (PublicInput.encode x), t)
        dsimp only at hc
        change (Code.encode (Value := ℕ) (PublicInput.encode x)).getD 3 0 = x.1.n ∧
          (Code.encode (Value := ℕ) (PublicInput.encode x)).getD 4 0 = x.1.m ∧ _ at hhdr
        rw [hhdr.1, hhdr.2.1] at hc
        have hsz : x.1.n + x.1.m + 1 ≤ PublicInput.size x := by
          change _ ≤ solverSize x.1.n x.1.m x.1.m 1 1 1 x.1.U x.1.eps
          unfold solverSize
          have h1 : x.1.m * 1 ^ 2 * (1 ^ 2 + 1) = 2 * x.1.m := by ring
          have hsq : 1 ≤ 1 * (Nat.sqrt (x.1.U / x.1.eps) + 1) := by omega
          rw [h1, Nat.mul_assoc]
          have := Nat.le_mul_of_pos_right (x.1.n + 2 * x.1.m + x.1.m * (1 + 1) + 1) hsq
          omega
        have hCf : 42 ≤ C_front := by dsimp only [C_front]; omega
        calc minCostFrontRegion.plan.cost _
            ≤ 42 * (x.1.n + x.1.m + 1) := by omega
          _ ≤ C_front * (PublicInput.size x + 1) := Nat.mul_le_mul hCf (by omega)
          _ ≤ C_front * (PublicInput.size x + 1) * (logScale x) ^ d_front :=
              Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (hlog1 x))
      copyStore_cost := fun x =>
        (P0.copyStore_cost x).trans (Nat.mul_le_mul
          (Nat.mul_le_mul_right _ (le_max_left _ _))
          (Nat.pow_le_pow_right (hlog1 x) (le_max_left _ _)))
      measureStore_cost := fun x =>
        (P0.measureStore_cost x).trans (Nat.mul_le_mul
          (Nat.mul_le_mul_right _ (le_max_left _ _))
          (Nat.pow_le_pow_right (hlog1 x) (le_max_left _ _)))
      store_metric := fun x =>
        (P0.store_metric x).trans (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
      encode_len := fun x =>
        (P0.encode_len x).trans (Nat.mul_le_mul
          (Nat.mul_le_mul_right _ (le_max_left _ _))
          (Nat.pow_le_pow_right (hlog1 x) (le_max_left _ _)))
      encode_metric := fun x =>
        (P0.encode_metric x).trans (Nat.mul_le_mul
          (le_max_left _ _) (Nat.pow_le_pow_right (by omega) (le_max_left _ _))) }
  have hsz_est : ∀ x : MinCostInput,
      let ci := P.core x
      PublicInput.size x ≤ 1 * (solverSize ci.net.n ci.net.m ci.K ci.arity ci.Tbase
        ((ci.Lnum + ci.Lden - 1) / ci.Lden) ci.net.U ci.net.eps + 1) := fun x => by
    have hc : P.core x = edgeCoreInstance 1 le_rfl (by decide) A (minCostToEdge x) := hP0 x
    rw [hc]
    have h1 : PublicInput.size x ≤
        solverSize (edgeCoreInstance 1 le_rfl (by decide) A (minCostToEdge x)).net.n
          (edgeCoreInstance 1 le_rfl (by decide) A (minCostToEdge x)).net.m
          (edgeCoreInstance 1 le_rfl (by decide) A (minCostToEdge x)).K
          (edgeCoreInstance 1 le_rfl (by decide) A (minCostToEdge x)).arity
          (edgeCoreInstance 1 le_rfl (by decide) A (minCostToEdge x)).Tbase
          (((edgeCoreInstance 1 le_rfl (by decide) A (minCostToEdge x)).Lnum +
            (edgeCoreInstance 1 le_rfl (by decide) A (minCostToEdge x)).Lden - 1) /
            (edgeCoreInstance 1 le_rfl (by decide) A (minCostToEdge x)).Lden)
          (edgeCoreInstance 1 le_rfl (by decide) A (minCostToEdge x)).net.U
          (edgeCoreInstance 1 le_rfl (by decide) A (minCostToEdge x)).net.eps := by
      dsimp only [edgeCoreInstance, CoreInstance.arity, minCostToEdge, minCostToEdgeData]
      change solverSize x.1.n x.1.m x.1.m 1 1 1 x.1.U x.1.eps ≤
        solverSize x.1.n x.1.m x.1.m (blockArity (id : Fin x.1.m → Fin x.1.m))
          (1 + 4) ((1 + 1 - 1) / 1) x.1.U x.1.eps
      unfold solverSize
      have ha : 1 ≤ blockArity (id : Fin x.1.m → Fin x.1.m) := le_max_left 1 _
      have ha2 : 1 ≤ (blockArity (id : Fin x.1.m → Fin x.1.m)) ^ 2 := Nat.one_le_pow 2 _ ha
      have hm1 : x.1.m * 1 ^ 2 * (1 ^ 2 + 1) ≤
          x.1.m * (blockArity (id : Fin x.1.m → Fin x.1.m)) ^ 2 *
            ((blockArity (id : Fin x.1.m → Fin x.1.m)) ^ 2 + (1 + 4)) := by
        apply Nat.mul_le_mul
        · exact Nat.mul_le_mul_left _ ha2
        · omega
      have hm2 : x.1.m * (1 + 1) ≤ x.1.m * (1 + (1 + 4)) := Nat.mul_le_mul_left _ (by decide)
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    omega
  exact coreSolverRegionPostGuarded P 1 hsz_est trueGuard trueGuardProbe
    (fun _ _ _ => Nat.zero_le _) (fun _ _ _ => trivial)
    minCostPostRegion 30 1 minCostPost_flag
    (fun x y => by
      rw [minCostPostRegion_cost]
      have hlog : 1 ≤ (logScale x) ^ 1 := by rw [pow_one]; unfold logScale; omega
      have h1 : 6 * y.2.2.1.length + 6 ≤
          30 * (PublicInput.size x + y.2.2.1.length + y.2.2.2.length + 1) := by omega
      exact h1.trans (Nat.le_mul_of_pos_right _ hlog))
    (fun x y => by
      rw [minCostPost_inputMetric_eq]; simp only [pow_one]; omega)
    (fun x y hy => by
      have hc : P.core x = edgeCoreInstance 1 le_rfl (by decide) A (minCostToEdge x) := hP0 x
      rw [hc] at hy
      exact minCostPost_acceptsDual le_rfl (by decide) A x y hy)
    a

end BlockFlow.Word.Program
