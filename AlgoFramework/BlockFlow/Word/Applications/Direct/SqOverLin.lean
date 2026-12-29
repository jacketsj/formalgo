import BlockFlow.Word.Applications.Direct.StreamCodec
import BlockFlow.Applications.Circuit.Curvature

/-!
# WP7a: `T-sq-over-lin` via `CoreProvider SqOverLinInput CircuitStore`

Instantiates `CoreProvider SqOverLinInput CircuitStore`:
- 6-gate rational circuit per block `B` computing `z_{num}^2 / (z_{den} + offset B / U)`
  in ascending block-member order (`WordSpec.member`), with `Q = 6`, `sMax = 6`,
  `W₀ = 2 * clog 2 U + 1`, and `SafeAtZero` from `1 ≤ offset B`;
- Elementary perspective convexity on `Nonneg J`, curvature `L = 6` (`2 * formalDegree`) via
  `Circuit.curvature` (which fits `R = 2 * max N 3 ≥ 6` and `size_dom` with `C_size = 2`);
- `O(n + m + J + K + 1)` front `VerifiedRegion` using `blockScanRegion` to compute ascending
  local ranks and `blockArity`;
- Derives `tSquareOverLinear : TSquareOverLinear a` from `tCore` + `acceptsCompare_of_acceptsDual`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Applications.Direct

open Engine Engine.Library Engine.FixedGrid Engine.SignedRatio
open MachineKit.Control MachineKit.Control.Layout
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.Applications BlockFlow.Applications.Circuit
open BlockFlow.Applications.Circuit.Precision
open BlockFlow.Word BlockFlow.Word.Eval BlockFlow.Word.Program

/-! ## 1. Perspective convexity and 6-gate circuit for `z_num^2 / (z_den + off / U)` -/

theorem perspective_sq_convex {J : ℕ} (i j : Fin J) (c : ℝ) (hc : 0 < c) :
    ConvexOn ℝ (BlockFlow.Nonneg J) (fun z : Fin J → ℝ => (z i) ^ 2 / (z j + c)) := by
  refine ⟨Ipm.Center.convex_nonneg J, fun x hx y hy a b ha hb hab => ?_⟩
  have hb1 : 0 < x j + c := by have := hx j; linarith
  have hb2 : 0 < y j + c := by have := hy j; linarith
  have hba : 0 < a * (x j + c) + b * (y j + c) := by
    have h1 : 0 ≤ a * x j := mul_nonneg ha (hx j)
    have h2 : 0 ≤ b * y j := mul_nonneg hb (hy j)
    have h3 : a * c + b * c = c := by nlinarith
    linarith
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [show a * x j + b * y j + c = a * (x j + c) + b * (y j + c) by nlinarith]
  have hdiff :
      a * ((x i) ^ 2 / (x j + c)) + b * ((y i) ^ 2 / (y j + c)) -
        (a * x i + b * y i) ^ 2 / (a * (x j + c) + b * (y j + c)) =
      a * b * (x i * (y j + c) - y i * (x j + c)) ^ 2 /
        ((x j + c) * (y j + c) * (a * (x j + c) + b * (y j + c))) := by
    field_simp [hb1.ne', hb2.ne', hba.ne']
    ring
  have hnn : 0 ≤ a * b * (x i * (y j + c) - y i * (x j + c)) ^ 2 /
      ((x j + c) * (y j + c) * (a * (x j + c) + b * (y j + c))) := by
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    · exact mul_nonneg (mul_nonneg hb1.le hb2.le) hba.le
  linarith

private noncomputable def sqOverLinDAG {k : ℕ} (rNum rDen : Fin k) (U off : ℕ) :
    Circuit.DAG k 6 :=
  (((((Circuit.DAG.empty.snoc (.input rNum)).snoc
    (.input rDen)).snoc
    (.constant ((off : ℝ) / U) (by positivity))).snoc
    (.mul ⟨0, by decide⟩ ⟨0, by decide⟩)).snoc
    (.add ⟨1, by decide⟩ ⟨2, by decide⟩)).snoc
    (.div ⟨3, by decide⟩ ⟨4, by decide⟩)

/-- 6-gate rational circuit computing `z rNum ^ 2 / (z rDen + off / U)`. -/
noncomputable def sqOverLinCircuit {k : ℕ} (rNum rDen : Fin k) (U off : ℕ) : Circuit k :=
  ⟨6, sqOverLinDAG rNum rDen U off, ⟨5, by decide⟩⟩

theorem sqOverLinCircuit_cost {k : ℕ} (rNum rDen : Fin k) (U off : ℕ) (z : Fin k → ℝ) :
    (sqOverLinCircuit rNum rDen U off).cost z =
      (z rNum) ^ 2 / (z rDen + (off : ℝ) / U) := by
  unfold sqOverLinCircuit Circuit.cost sqOverLinDAG
  simp [Circuit.DAG.values, Circuit.Gate.eval, sq]

theorem sqOverLinCircuit_safe {k : ℕ} (rNum rDen : Fin k) (U off : ℕ)
    (hU : 0 < U) (hoff : 1 ≤ off) :
    (sqOverLinCircuit rNum rDen U off).SafeAtZero := by
  unfold sqOverLinCircuit Circuit.SafeAtZero sqOverLinDAG
  refine ⟨⟨⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, ?_⟩
  change (0 : ℝ) + (off : ℝ) / U ≠ 0
  rw [zero_add]
  exact ne_of_gt (div_pos (by exact_mod_cast hoff) (by exact_mod_cast hU))

theorem sqOverLinCircuit_formalDegree {k : ℕ} (rNum rDen : Fin k) (U off : ℕ) :
    (sqOverLinCircuit rNum rDen U off).formalDegree = 3 := rfl

theorem sqOverLinCircuit_degrees {k : ℕ} (rNum rDen : Fin k) (U off : ℕ) (i : Fin 6) :
    (sqOverLinCircuit rNum rDen U off).dag.degrees[i.val] ≤ 6 := by
  fin_cases i <;>
    simp [sqOverLinCircuit, sqOverLinDAG, Circuit.DAG.degrees, Circuit.Gate.degree]

/-- Explicit 6-row `RatRow` list for one `SqOverLin` block circuit. -/
def sqOverLinRatRows (rNum rDen U off : ℕ) : List Rational.RatRow :=
  [(0, rNum, 0, ((0, 0), 0)),
   (0, rDen, 0, ((0, 0), 0)),
   (1, 0, 0, ((off, 0), U)),
   (3, 0, 0, ((0, 0), 0)),
   (2, 1, 2, ((0, 0), 0)),
   (4, 3, 4, ((0, 0), 0))]

theorem sqOverLinRatRows_rep {k : ℕ} (rNum rDen : Fin k) (U off : ℕ) (hoff : off ≤ U ^ 2) :
    Rational.RowsRep (2 * Nat.clog 2 U + 1)
      (sqOverLinCircuit rNum rDen U off).dag
      (sqOverLinRatRows rNum.val rDen.val U off) := by
  have hfit0 : SignedRatio.Fits ((0, 0), 0) (2 * Nat.clog 2 U + 1) := ratio_fits_zero _
  have hfitc : SignedRatio.Fits ((off, 0), U) (2 * Nat.clog 2 U + 1) := ratio_fits_grid off U hoff
  have h1 := Rational.RowsRep.snoc Rational.RowsRep.nil
    (g := Circuit.Gate.input rNum) (r := (0, rNum.val, 0, ((0, 0), 0))) ⟨hfit0, rfl, rfl, rfl⟩
  have h2 := Rational.RowsRep.snoc h1
    (g := Circuit.Gate.input rDen) (r := (0, rDen.val, 0, ((0, 0), 0))) ⟨hfit0, rfl, rfl, rfl⟩
  have h3 := Rational.RowsRep.snoc h2
    (g := Circuit.Gate.constant ((off : ℝ) / U) (by positivity))
    (r := (1, 0, 0, ((off, 0), U))) ⟨hfitc, rfl, rfl, rfl, ratio_model_grid off U⟩
  have h4 := Rational.RowsRep.snoc h3
    (g := Circuit.Gate.mul ⟨0, by decide⟩ ⟨0, by decide⟩)
    (r := (3, 0, 0, ((0, 0), 0))) ⟨hfit0, rfl, rfl, rfl⟩
  have h5 := Rational.RowsRep.snoc h4
    (g := Circuit.Gate.add ⟨1, by decide⟩ ⟨2, by decide⟩)
    (r := (2, 1, 2, ((0, 0), 0))) ⟨hfit0, rfl, rfl, rfl⟩
  exact Rational.RowsRep.snoc h5
    (g := Circuit.Gate.div ⟨3, by decide⟩ ⟨4, by decide⟩)
    (r := (4, 3, 4, ((0, 0), 0))) ⟨hfit0, rfl, rfl, rfl⟩

/-! ## 2. `CircuitBlocks`, `CircuitStore`, and `CoreInstance` for `SqOverLinInput` -/

/-- Local rank of `d.numGroup B` inside block `B`. -/
def sqNumRank (x : SqOverLinInput) (B : Fin x.1.K) : Fin (members x.1.block B).card :=
  Fin.cast (by rw [x.2.num_block B]) (localRank x.1.block (x.1.numGroup B))

/-- Local rank of `d.denGroup B` inside block `B`. -/
def sqDenRank (x : SqOverLinInput) (B : Fin x.1.K) : Fin (members x.1.block B).card :=
  Fin.cast (by rw [x.2.den_block B]) (localRank x.1.block (x.1.denGroup B))

theorem member_sqNumRank (x : SqOverLinInput) (B : Fin x.1.K) :
    member x.1.block B (sqNumRank x B) = x.1.numGroup B := by
  have hcast : ∀ {B1 B2 : Fin x.1.K} (hB : B1 = B2) (t : Fin (members x.1.block B1).card),
      member x.1.block B2 (Fin.cast (by rw [hB]) t) = member x.1.block B1 t := by
    rintro B1 _ rfl t; rfl
  exact (hcast (x.2.num_block B) _).trans (member_localRank x.1.block (x.1.numGroup B))

theorem member_sqDenRank (x : SqOverLinInput) (B : Fin x.1.K) :
    member x.1.block B (sqDenRank x B) = x.1.denGroup B := by
  have hcast : ∀ {B1 B2 : Fin x.1.K} (hB : B1 = B2) (t : Fin (members x.1.block B1).card),
      member x.1.block B2 (Fin.cast (by rw [hB]) t) = member x.1.block B1 t := by
    rintro B1 _ rfl t; rfl
  exact (hcast (x.2.den_block B) _).trans (member_localRank x.1.block (x.1.denGroup B))

noncomputable def sqCircuitBlocks (x : SqOverLinInput) : CircuitBlocks where
  K := x.1.K
  width := fun B => (members x.1.block B).card
  circuit := fun B => sqOverLinCircuit (sqNumRank x B) (sqDenRank x B) x.1.U (x.1.offset B)
  safe := fun B => sqOverLinCircuit_safe _ _ x.1.U (x.1.offset B)
    (le_trans x.2.net.eps_pos x.2.net.eps_le) (x.2.offset_pos B)
  Q := 6
  one_le := by decide
  size_le := fun _ => le_rfl
  degree_le := fun B i => sqOverLinCircuit_degrees _ _ _ _ i

def sqStore (x : SqOverLinInput) : CircuitStore :=
  (6,
   List.ofFn fun B : Fin x.1.K => (B.val * 6, 6, 5),
   (List.ofFn fun B : Fin x.1.K =>
     sqOverLinRatRows (sqNumRank x B).val (sqDenRank x B).val x.1.U (x.1.offset B)).flatten)

theorem sqStore_encodes (x : SqOverLinInput) :
    (sqStore x).Encodes (sqCircuitBlocks x) (2 * Nat.clog 2 x.1.U + 1) := by
  refine ⟨rfl, by simp [sqStore, sqCircuitBlocks], fun B => ?_⟩
  refine ⟨B.val * 6, ?_, ?_⟩
  · simp [sqStore, sqCircuitBlocks, sqOverLinCircuit, List.getD_eq_getElem?_getD]
  · have hdrop_take : ∀ {k : ℕ} (f : Fin k → List Rational.RatRow)
        (hf : ∀ i, (f i).length = 6) (i : Fin k),
        ((List.ofFn f).flatten.drop (i.val * 6)).take 6 = f i := by
      intro k f hf i
      induction k with
      | zero => exact Fin.elim0 i
      | succ k ih =>
        rw [List.ofFn_succ, List.flatten_cons]
        cases i using Fin.cases with
        | zero =>
          simp only [Fin.val_zero, Nat.zero_mul, List.drop_zero]
          rw [List.take_left' (hf 0)]
        | succ i' =>
          simp only [Fin.val_succ, Nat.add_mul, Nat.one_mul]
          have hle : (f 0).length ≤ i'.val * 6 + 6 := by rw [hf 0]; omega
          rw [List.drop_append, List.drop_eq_nil_of_le hle, List.nil_append, hf 0,
            show i'.val * 6 + 6 - 6 = i'.val * 6 by omega]
          exact ih (fun j => f j.succ) (fun j => hf j.succ) i'
    have hslice := hdrop_take
      (fun i : Fin x.1.K =>
        sqOverLinRatRows (sqNumRank x i).val (sqDenRank x i).val x.1.U (x.1.offset i))
      (fun _ => rfl) B
    change Rational.RowsRep _ (sqOverLinCircuit (sqNumRank x B) (sqDenRank x B) x.1.U
      (x.1.offset B)).dag
      (((List.ofFn fun i : Fin x.1.K =>
        sqOverLinRatRows (sqNumRank x i).val (sqDenRank x i).val x.1.U (x.1.offset i)).flatten.drop
          (B.val * 6)).take 6)
    rw [hslice]
    exact sqOverLinRatRows_rep (sqNumRank x B) (sqDenRank x B) x.1.U (x.1.offset B)
      (x.2.offset_le B)

noncomputable def sqCoreInstance (A : ℕ) (x : SqOverLinInput) : CoreInstance CircuitStore :=
  let d := x.1
  let hv := x.2
  have hU_pos : 0 < d.U := hv.net.eps_pos.trans hv.net.eps_le
  let costFn : Fin d.K → (Fin d.J → ℝ) → ℝ :=
    fun B u => (u (d.numGroup B)) ^ 2 / (u (d.denGroup B) + (d.offset B : ℝ) / d.U)
  have hlocal : ∀ B u v, (∀ j, d.block j = B → u j = v j) → costFn B u = costFn B v :=
    fun B u v h => by
      dsimp only [costFn]
      rw [h (d.numGroup B) (hv.num_block B), h (d.denGroup B) (hv.den_block B)]
  have hoff_pos : ∀ B, (0 : ℝ) < (d.offset B : ℝ) / d.U := fun B =>
    div_pos (by exact_mod_cast hv.offset_pos B) hv.net.U_pos
  have hnonneg : ∀ B u, u ∈ BlockFlow.Nonneg d.J → 0 ≤ costFn B u := fun B u hu => by
    dsimp only [costFn]
    exact div_nonneg (sq_nonneg _) (by have := hu (d.denGroup B); have := hoff_pos B; linarith)
  have hconvex : ∀ B, ConvexOn ℝ (BlockFlow.Nonneg d.J) (costFn B) := fun B =>
    perspective_sq_convex (d.numGroup B) (d.denGroup B) ((d.offset B : ℝ) / d.U) (hoff_pos B)
  have hcont : ∀ B, ContinuousOn (costFn B) (BlockFlow.Nonneg d.J) := fun B => by
    have hnum : ContinuousOn (fun u : Fin d.J → ℝ => (u (d.numGroup B)) ^ 2)
        (BlockFlow.Nonneg d.J) := ((continuous_apply (d.numGroup B)).pow 2).continuousOn
    have hden : ContinuousOn (fun u : Fin d.J → ℝ => u (d.denGroup B) + (d.offset B : ℝ) / d.U)
        (BlockFlow.Nonneg d.J) :=
      ((continuous_apply (d.denGroup B)).add continuous_const).continuousOn
    exact hnum.div hden fun u hu => by
      have := hu (d.denGroup B); have := hoff_pos B; linarith
  { net := d.toNetData
    valid := hv.net
    J := d.J
    K := d.K
    group := d.group
    onto := hv.onto
    coeff := d.coeff
    coeff_pos := hv.coeff_pos
    coeff_le := hv.coeff_le
    block := d.block
    cost := costFn
    cost_local := hlocal
    cost_nonneg := hnonneg
    cost_convex := hconvex
    cost_continuous := hcont
    Lnum := 6
    Lden := 1
    Lden_pos := Nat.one_pos
    Lden_le := by have hU1 : 1 ≤ d.U := hv.net.eps_pos.trans hv.net.eps_le; nlinarith
    L_one_le := by decide
    smooth := by
      refine ⟨by norm_num, fun B => ?_⟩
      simp only [Nat.cast_one, div_one]
      let cGlob : Circuit d.J := sqOverLinCircuit (d.numGroup B) (d.denGroup B) d.U (d.offset B)
      have hcostEq : costFn B = cGlob.cost := funext fun u =>
        (sqOverLinCircuit_cost (d.numGroup B) (d.denGroup B) d.U (d.offset B) u).symm
      change Gen.Curvature.CurvatureBound (6 : ℝ) (costFn B)
      rw [hcostEq]
      have hcurv := cGlob.curvature
        (sqOverLinCircuit_safe (d.numGroup B) (d.denGroup B) d.U (d.offset B) hU_pos
          (hv.offset_pos B))
        (by rw [← hcostEq]; exact hconvex B)
      have hdeg : (2 * (cGlob.formalDegree : ℝ)) = 6 := by
        change 2 * ((3 : ℕ) : ℝ) = 6; norm_num
      rwa [hdeg] at hcurv
    start_cost := hv.start_cost
    family := (sqCircuitBlocks x).family
    view :=
      { count := rfl
        member := fun B t => member d.block B t
        injective := fun B => ((members d.block B).orderEmbOfFin rfl).injective
        covers := fun B j => by
          constructor
          · intro hj
            have hm : j ∈ members d.block B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
            let t := ((members d.block B).orderIsoOfFin rfl).symm ⟨j, hm⟩
            exact ⟨t, congrArg Subtype.val
              (((members d.block B).orderIsoOfFin rfl).apply_symm_apply ⟨j, hm⟩)⟩
          · rintro ⟨t, rfl⟩
            exact (Finset.mem_filter.mp
              (Finset.orderEmbOfFin_mem (members d.block B) rfl t)).2
        cost := fun B z => by
          dsimp only [sqCircuitBlocks, CircuitBlocks.family, costFn, NetData.problem]
          change (z (d.numGroup B)) ^ 2 / (z (d.denGroup B) + (d.offset B : ℝ) / d.U) = _
          rw [sqOverLinCircuit_cost, member_sqNumRank x B, member_sqDenRank x B] }
    view_asc := fun _ => rfl
    store := sqStore x
    κ := 512 * ((6 : ℕ) : ℝ) ^ 4
    W₀ := 2 * Nat.clog 2 d.U + 1
    Tbase := blockArity d.block + 8
    queryWork := circuitWorkTight A 6 (blockArity d.block) 6
    queryExp := circuitExponent 6 }

theorem sqCoreInstance_objective (A : ℕ) (x : SqOverLinInput) (f : Fin x.1.m → ℝ) :
    (sqCoreInstance A x).inst.objective f = x.1.energy f := rfl

/-! ## 3. Stream indexing and compiled front codec for `SqOverLinInput` -/

theorem sqSections_extra_getD (d : SqOverLinData) :
    let s := Formalgo.Code.encode (Value := ℕ) d.sections
    let base := netEnd d.n d.m
    let gcBase := base + 5
    let blkBase := gcBase + 3 * d.m
    let bBase := blkBase + 1 + 2 * d.J
    s.getD (base + 2) 0 = d.J ∧
    s.getD (base + 3) 0 = d.K ∧
    (∀ e : Fin d.m, s.getD (gcBase + 3 * e.val + 1) 0 = (d.group e).val ∧
      s.getD (gcBase + 3 * e.val + 2) 0 = d.coeff e) ∧
    (∀ j : Fin d.J, s.getD (blkBase + 2 + 2 * j.val) 0 = (d.block j).val) ∧
    (∀ B : Fin d.K, s.getD (bBase + 2 + 4 * B.val) 0 = (d.numGroup B).val ∧
      s.getD (bBase + 3 + 4 * B.val) 0 = (d.denGroup B).val ∧
      s.getD (bBase + 4 + 4 * B.val) 0 = d.offset B) := by
  intro s base gcBase blkBase bBase
  let extra : List (List (List ℕ)) :=
    [[[d.J, d.K]],
     List.ofFn fun e => [(d.group e).val, d.coeff e],
     List.ofFn fun j => [(d.block j).val],
     List.ofFn fun B => [(d.numGroup B).val, (d.denGroup B).val, d.offset B]]
  let fGC := (List.ofFn fun e => [(d.group e).val, d.coeff e]).flatMap (fun r => r.length :: r)
  let fBlk := (List.ofFn fun j => [(d.block j).val]).flatMap (fun r => r.length :: r)
  let fB := (List.ofFn fun B => [(d.numGroup B).val, (d.denGroup B).val, d.offset B]).flatMap
    (fun r => r.length :: r)
  have hlenGC : fGC.length = d.m * 3 :=
    flatMap_ofFn_uniform_length _ (fun _ => rfl)
  have hlenBlk : fBlk.length = d.J * 2 :=
    flatMap_ofFn_uniform_length _ (fun _ => rfl)
  have hlenB : fB.length = d.K * 4 :=
    flatMap_ofFn_uniform_length _ (fun _ => rfl)
  have hex : extra.flatMap encodeSec =
      1 :: 2 :: d.J :: d.K :: d.m :: (fGC ++ (d.J :: (fBlk ++ (d.K :: fB)))) := by
    simp [extra, encodeSec, fGC, fBlk, fB]
  have hget (k : ℕ) : s.getD (base + k) 0 = (extra.flatMap encodeSec).getD k 0 :=
    netSections_extra_getD d.toNetData extra k
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hget 2, hex]; rfl
  · rw [hget 3, hex]; rfl
  · intro e
    have hgc (r : ℕ) (hr : r < 2) :
        s.getD (gcBase + 3 * e.val + 1 + r) 0 = [(d.group e).val, d.coeff e].getD r 0 := by
      have hk : gcBase + 3 * e.val + 1 + r = base + ((e.val * 3 + 1 + r) + 5) := by
        dsimp only [gcBase]; omega
      rw [hk, hget, hex]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
      have hlt : e.val * 3 + 1 + r < fGC.length := by
        rw [hlenGC]; have := e.isLt
        have : e.val * 3 + 3 ≤ d.m * 3 := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right 3 (by omega)
        omega
      rw [List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
      exact flatMap_ofFn_uniform_getD (fun i => [(d.group i).val, d.coeff i])
        (fun _ => rfl) e r hr
    exact ⟨by simpa using hgc 0 (by decide), by simpa using hgc 1 (by decide)⟩
  · intro j
    have hk : blkBase + 2 + 2 * j.val = base + ((d.m * 3 + ((j.val * 2 + 1 + 0) + 1)) + 5) := by
      dsimp only [blkBase, gcBase]; omega
    rw [hk, hget, hex]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
    rw [List.getElem?_append_right (by omega), hlenGC, Nat.add_sub_cancel_left,
      List.getElem?_cons_succ]
    have hlt : j.val * 2 + 1 + 0 < fBlk.length := by
      rw [hlenBlk]; have := j.isLt
      have : j.val * 2 + 2 ≤ d.J * 2 := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right 2 (by omega)
      omega
    rw [List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
    simpa using flatMap_ofFn_uniform_getD (w := 1) (fun i => [(d.block i).val])
      (fun _ => rfl) j 0 (by decide)
  · intro B
    have hbr (r : ℕ) (hr : r < 3) :
        s.getD (bBase + 2 + 4 * B.val + r) 0 =
          [(d.numGroup B).val, (d.denGroup B).val, d.offset B].getD r 0 := by
      have hk : bBase + 2 + 4 * B.val + r =
          base + ((d.m * 3 + ((d.J * 2 + ((B.val * 4 + 1 + r) + 1)) + 1)) + 5) := by
        dsimp only [bBase, blkBase, gcBase]; omega
      rw [hk, hget, hex]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
      rw [List.getElem?_append_right (by omega), hlenGC, Nat.add_sub_cancel_left,
        List.getElem?_cons_succ, List.getElem?_append_right (by omega), hlenBlk,
        Nat.add_sub_cancel_left, List.getElem?_cons_succ, ← List.getD_eq_getElem?_getD]
      exact flatMap_ofFn_uniform_getD (w := 3)
        (fun i => [(d.numGroup i).val, (d.denGroup i).val, d.offset i]) (fun _ => rfl) B r hr
    exact ⟨by simpa using hbr 0 (by decide),
      by rw [show bBase + 3 + 4 * B.val = bBase + 2 + 4 * B.val + 1 by omega]
         simpa using hbr 1 (by decide),
      by rw [show bBase + 4 + 4 * B.val = bBase + 2 + 4 * B.val + 2 by omega]
         simpa using hbr 2 (by decide)⟩

/-- Extract `blocks : List ℕ` (length `J`) starting at `blkBase` in `stream`. -/
def blkEntry (x : List ℕ × ℕ × ℕ) (j : ℕ) : ℕ :=
  x.1.getD (x.2.2 + 2 + 2 * j) 0

def blkList (x : List ℕ × ℕ × ℕ) : List ℕ :=
  (List.range x.2.1).map (blkEntry x)

private def blkKeepFn (z : (List ℕ × ℕ × ℕ) × ℕ) : ((List ℕ × ℕ × ℕ) × ℕ) × ℕ :=
  (z, blkEntry z.1 z.2)
private noncomputable def blkKeepRegion :
    VerifiedRegion (fun z : (List ℕ × ℕ × ℕ) × ℕ => (z, blkEntry z.1 z.2)) :=
  (verified_action(blkKeepFn)).congr (fun _ => rfl)
private noncomputable def blkKeepTree : InvariantProgram blkKeepRegion.plan.kernel := .infer _
private noncomputable def blkKeepBound :
    OutputBound (fun z : (List ℕ × ℕ × ℕ) × ℕ => (z, blkEntry z.1 z.2)) :=
  Classical.choice
    (blkKeepRegion.code.outputBound (ht := blkKeepRegion.growth) blkKeepRegion.plan.correct)
private noncomputable def blkListPlan :
    Algorithm (fun x : List ℕ × ℕ × ℕ => (x, blkList x)) :=
  OwnedTabulate.plan blkEntry blkKeepRegion.plan (fun x => x.2.1)
private instance : Growth blkListPlan.cost := by
  letI := blkKeepRegion.growth
  change Growth (fun x : List ℕ × ℕ × ℕ =>
    x.2.1 + 1 + OwnedTabulate.traverseWork blkEntry blkKeepRegion.plan (fun x => x.2.1) x)
  unfold OwnedTabulate.traverseWork; infer_instance
private noncomputable def blkListTree : InvariantProgram blkListPlan.kernel :=
  OwnedTabulate.tree blkEntry blkKeepRegion.plan (fun x => x.2.1)
    blkKeepRegion.code blkKeepTree blkKeepBound
noncomputable def blkListRegion :
    VerifiedRegion (fun x : List ℕ × ℕ × ℕ => (x, blkList x)) :=
  VerifiedRegion.ofPlan blkListPlan (compile_invariant_region(blkListTree))

theorem blkListRegion_cost (x : List ℕ × ℕ × ℕ) : blkListRegion.plan.cost x = 6 * x.2.1 + 4 :=
  ownedTabulate_action_cost (fun x : List ℕ × ℕ × ℕ => x.2.1) blkEntry blkKeepRegion.plan
    (fun _ => rfl) x

private def sqDirEntry (_ : ℕ) (B : ℕ) : ℕ × ℕ × ℕ := (B * 6, 6, 5)
private def sqDirKeepFn (z : ℕ × ℕ) : (ℕ × ℕ) × (ℕ × ℕ × ℕ) := (z, sqDirEntry z.1 z.2)
private noncomputable def sqDirKeepRegion :
    VerifiedRegion (fun z : ℕ × ℕ => (z, sqDirEntry z.1 z.2)) :=
  (verified_action(sqDirKeepFn)).congr (fun _ => rfl)
private noncomputable def sqDirKeepTree : InvariantProgram sqDirKeepRegion.plan.kernel := .infer _
private noncomputable def sqDirKeepBound :
    OutputBound (fun z : ℕ × ℕ => (z, sqDirEntry z.1 z.2)) :=
  Classical.choice
    (sqDirKeepRegion.code.outputBound (ht := sqDirKeepRegion.growth) sqDirKeepRegion.plan.correct)
private noncomputable def sqDirPlan :
    Algorithm (fun K : ℕ => (K, (List.range K).map (sqDirEntry K))) :=
  OwnedTabulate.plan sqDirEntry sqDirKeepRegion.plan (fun K => K)
private instance : Growth sqDirPlan.cost := by
  letI := sqDirKeepRegion.growth
  change Growth (fun K : ℕ =>
    K + 1 + OwnedTabulate.traverseWork sqDirEntry sqDirKeepRegion.plan (fun K => K) K)
  unfold OwnedTabulate.traverseWork; infer_instance
private noncomputable def sqDirTree : InvariantProgram sqDirPlan.kernel :=
  OwnedTabulate.tree sqDirEntry sqDirKeepRegion.plan (fun K => K)
    sqDirKeepRegion.code sqDirKeepTree sqDirKeepBound
private noncomputable def sqDirRegion :
    VerifiedRegion (fun K : ℕ => (K, (List.range K).map (sqDirEntry K))) :=
  VerifiedRegion.ofPlan sqDirPlan (compile_invariant_region(sqDirTree))

/-- Entry `idx` of the flattened `6 * K` `RatRow` table for `SqOverLinInput`.
Input: `(stream, ranks, K, U, bBase)`. -/
def sqRowEntry (x : List ℕ × List ℕ × ℕ × ℕ × ℕ) (idx : ℕ) : Rational.RatRow :=
  let s := x.1
  let rnks := x.2.1
  let U := x.2.2.2.1
  let bBase := x.2.2.2.2
  let B := idx / 6
  let r := idx - B * 6
  let ng := s.getD (bBase + 2 + 4 * B) 0
  let dg := s.getD (bBase + 3 + 4 * B) 0
  let off := s.getD (bBase + 4 + 4 * B) 0
  if r = 0 then (0, rnks.getD ng 0, 0, ((0, 0), 0))
  else if r = 1 then (0, rnks.getD dg 0, 0, ((0, 0), 0))
  else if r = 2 then (1, 0, 0, ((off, 0), U))
  else if r = 3 then (3, 0, 0, ((0, 0), 0))
  else if r = 4 then (2, 1, 2, ((0, 0), 0))
  else (4, 3, 4, ((0, 0), 0))

private def sqRowKeepFn (z : (List ℕ × List ℕ × ℕ × ℕ × ℕ) × ℕ) :
    ((List ℕ × List ℕ × ℕ × ℕ × ℕ) × ℕ) × Rational.RatRow :=
  (z, sqRowEntry z.1 z.2)
private noncomputable def sqRowKeepRegion :
    VerifiedRegion (fun z : (List ℕ × List ℕ × ℕ × ℕ × ℕ) × ℕ => (z, sqRowEntry z.1 z.2)) :=
  (verified_action(sqRowKeepFn)).congr (fun _ => rfl)
private noncomputable def sqRowKeepTree : InvariantProgram sqRowKeepRegion.plan.kernel := .infer _
private noncomputable def sqRowKeepBound :
    OutputBound (fun z : (List ℕ × List ℕ × ℕ × ℕ × ℕ) × ℕ => (z, sqRowEntry z.1 z.2)) :=
  Classical.choice
    (sqRowKeepRegion.code.outputBound (ht := sqRowKeepRegion.growth) sqRowKeepRegion.plan.correct)
private noncomputable def sqRowTablePlan :
    Algorithm (fun x : List ℕ × List ℕ × ℕ × ℕ × ℕ =>
      (x, (List.range (6 * x.2.2.1)).map (sqRowEntry x))) :=
  OwnedTabulate.plan sqRowEntry sqRowKeepRegion.plan (fun x => 6 * x.2.2.1)
private instance : Growth sqRowTablePlan.cost := by
  letI := sqRowKeepRegion.growth
  change Growth (fun x : List ℕ × List ℕ × ℕ × ℕ × ℕ =>
    6 * x.2.2.1 + 1 +
      OwnedTabulate.traverseWork sqRowEntry sqRowKeepRegion.plan (fun x => 6 * x.2.2.1) x)
  unfold OwnedTabulate.traverseWork; infer_instance
private noncomputable def sqRowTableTree : InvariantProgram sqRowTablePlan.kernel :=
  OwnedTabulate.tree sqRowEntry sqRowKeepRegion.plan (fun x => 6 * x.2.2.1)
    sqRowKeepRegion.code sqRowKeepTree sqRowKeepBound
private noncomputable def sqRowTableRegion :
    VerifiedRegion (fun x : List ℕ × List ℕ × ℕ × ℕ × ℕ =>
      (x, (List.range (6 * x.2.2.1)).map (sqRowEntry x))) :=
  VerifiedRegion.ofPlan sqRowTablePlan (compile_invariant_region(sqRowTableTree))

/-- Front codec for `SqOverLinInput`. -/
def sqFront (inp : List ℕ × ℕ) : ParsedCore × CircuitStore :=
  let s := inp.1
  let n := s.getD 3 0
  let m := s.getD 4 0
  let U := s.getD 5 0
  let eps := s.getD 6 0
  let delta := s.getD 7 0
  let base := 10 + 9 * m + 3 * n
  let J := s.getD (base + 2) 0
  let K := s.getD (base + 3) 0
  let gcBase := base + 5
  let blkBase := gcBase + 3 * m
  let bBase := blkBase + 1 + 2 * J
  let N := 2 + n + m + K + U
  let Rpub := 2 * (if N < 3 then 3 else N)
  let edges := edgeListGC (s, m, gcBase)
  let demands := demandList (s, n, m)
  let blocks := blkList (s, J, blkBase)
  let scan := blockScan (K, blocks)
  let arity := scan.2.2.2
  let rows := (List.range (6 * K)).map (sqRowEntry (s, scan.2.2.1, K, U, bBase))
  let dir := (List.range K).map (sqDirEntry K)
  ((((n, m, J, K), (U, eps, delta)), (6, 1), (Rpub, arity, arity + 8), edges, demands, scan.1),
   (6, dir, rows))

private abbrev SqHdr := (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ)

private def sqFrontOpen (inp : List ℕ × ℕ) : (List ℕ × ℕ × ℕ) × SqHdr :=
  let s := inp.1
  let n := s.getD 3 0
  let m := s.getD 4 0
  let U := s.getD 5 0
  let eps := s.getD 6 0
  let delta := s.getD 7 0
  let base := 10 + 9 * m + 3 * n
  let J := s.getD (base + 2) 0
  let K := s.getD (base + 3) 0
  let gcBase := base + 5
  let blkBase := gcBase + 3 * m
  let bBase := blkBase + 1 + 2 * J
  ((s, m, gcBase), ((n, m, J, K), (U, eps, delta), (blkBase, bBase)))

private def sqFrontToDem (z : ((List ℕ × ℕ × ℕ) × List ParsedEdge) × SqHdr) :
    (List ℕ × ℕ × ℕ) × (List ParsedEdge × SqHdr) :=
  ((z.1.1.1, z.2.1.1, z.2.1.2.1), (z.1.2, z.2))

private def sqFrontToBlk (z : ((List ℕ × ℕ × ℕ) × List Parts) × (List ParsedEdge × SqHdr)) :
    (List ℕ × ℕ × ℕ) × (List Parts × List ParsedEdge × SqHdr) :=
  ((z.1.1.1, z.2.2.1.2.2.1, z.2.2.2.2.1), (z.1.2, z.2))

private def sqFrontToScan
    (z : ((List ℕ × ℕ × ℕ) × List ℕ) × (List Parts × List ParsedEdge × SqHdr)) :
    (ℕ × List ℕ) × (List ℕ × List Parts × List ParsedEdge × SqHdr) :=
  ((z.2.2.2.1.2.2.2, z.1.2), (z.1.1.1, z.2))

private def sqFrontToRows
    (z : (List ℕ × List ℕ × List ℕ × ℕ) × (List ℕ × List Parts × List ParsedEdge × SqHdr)) :
    (List ℕ × List ℕ × ℕ × ℕ × ℕ) ×
      (List ℕ × ℕ × List Parts × List ParsedEdge × SqHdr) :=
  let h := z.2.2.2.2
  let K := h.1.2.2.2
  let U := h.2.1.1
  let bBase := h.2.2.2
  ((z.2.1, z.1.2.2.1, K, U, bBase),
   (z.1.1, z.1.2.2.2, z.2.2.1, z.2.2.2.1, h))

private def sqFrontToDir
    (z : ((List ℕ × List ℕ × ℕ × ℕ × ℕ) × List Rational.RatRow) ×
      (List ℕ × ℕ × List Parts × List ParsedEdge × SqHdr)) :
    ℕ × (List Rational.RatRow × List ℕ × ℕ × List Parts × List ParsedEdge × SqHdr) :=
  (z.2.2.2.2.2.1.2.2.2, (z.1.2, z.2))

private def sqFrontClose
    (z : (ℕ × List (ℕ × ℕ × ℕ)) ×
      (List Rational.RatRow × List ℕ × ℕ × List Parts × List ParsedEdge × SqHdr)) :
    ParsedCore × CircuitStore :=
  let h := z.2.2.2.2.2.2
  let n := h.1.1
  let m := h.1.2.1
  let J := h.1.2.2.1
  let K := h.1.2.2.2
  let U := h.2.1.1
  let eps := h.2.1.2.1
  let delta := h.2.1.2.2
  let N := 2 + n + m + K + U
  let Rpub := 2 * (if N < 3 then 3 else N)
  let arity := z.2.2.2.1
  ((((n, m, J, K), (U, eps, delta)), (6, 1), (Rpub, arity, arity + 8),
    z.2.2.2.2.2.1, z.2.2.2.2.1, z.2.2.1),
   (6, z.1.2, z.2.1))

/-- Compiled `O(n + m + J + K + 1)` front `VerifiedRegion` for `SqOverLinInput`. -/
noncomputable def sqFrontRegion : VerifiedRegion sqFront :=
  ((((((((((((verified_action(sqFrontOpen)).thenDo
    (edgeListGCRegion.first _)).thenDo
    (verified_action(sqFrontToDem))).thenDo
    (demandListRegion.first _)).thenDo
    (verified_action(sqFrontToBlk))).thenDo
    (blkListRegion.first _)).thenDo
    (verified_action(sqFrontToScan))).thenDo
    (blockScanRegion.first _)).thenDo
    (verified_action(sqFrontToRows))).thenDo
    (sqRowTableRegion.first _)).thenDo
    (verified_action(sqFrontToDir))).thenDo
    (sqDirRegion.first _)).thenDo
    (verified_action(sqFrontClose)) |>.congr (fun _ => rfl)

theorem sqFrontRegion_cost (inp : List ℕ × ℕ) :
    let s := inp.1
    let n := s.getD 3 0
    let m := s.getD 4 0
    let base := 10 + 9 * m + 3 * n
    let J := s.getD (base + 2) 0
    let K := s.getD (base + 3) 0
    sqFrontRegion.plan.cost inp ≤ 100 * (n + m + J + K + 1) := by
  intro s n m base J K
  let U := s.getD 5 0
  let gcBase := base + 5
  let blkBase := gcBase + 3 * m
  let bBase := blkBase + 1 + 2 * J
  let blocks := blkList (s, J, blkBase)
  have hblen : blocks.length = J := by simp [blocks, blkList]
  have h1 := edgeListGCRegion_cost (s, m, gcBase)
  have h2 := demandListRegion_cost (s, n, m)
  have h3 := blkListRegion_cost (s, J, blkBase)
  have h4 := blockScanRegion_cost (K, blocks)
  rw [hblen] at h4
  have h5 : sqRowTableRegion.plan.cost (s, (blockScan (K, blocks)).2.2.1, K, U, bBase) =
      6 * (6 * K) + 4 :=
    ownedTabulate_action_cost (fun x : List ℕ × List ℕ × ℕ × ℕ × ℕ => 6 * x.2.2.1)
      sqRowEntry sqRowKeepRegion.plan (fun _ => rfl) _
  have h6 : sqDirRegion.plan.cost K = 6 * K + 4 :=
    ownedTabulate_action_cost (fun K : ℕ => K) sqDirEntry sqDirKeepRegion.plan (fun _ => rfl) K
  change ((((((((((((1 + edgeListGCRegion.plan.cost (s, m, gcBase)) + 1) +
      demandListRegion.plan.cost (s, n, m)) + 1) +
      blkListRegion.plan.cost (s, J, blkBase)) + 1) +
      blockScanRegion.plan.cost (K, blocks)) + 1) +
      sqRowTableRegion.plan.cost (s, (blockScan (K, blocks)).2.2.1, K, U, bBase)) + 1) +
      sqDirRegion.plan.cost K) + 1) ≤ _
  rw [h1, h2, h3, h5, h6]
  dsimp only at h4 ⊢
  omega

theorem sqFront_eq (A : ℕ) (x : SqOverLinInput) (tapeLen : ℕ) :
    sqFront (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), tapeLen) =
      ((sqCoreInstance A x).toParsed (PublicInput.R x), (sqCoreInstance A x).store) := by
  let d := x.1
  let s := Formalgo.Code.encode (Value := ℕ) d.sections
  let extra : List (List (List ℕ)) :=
    [[[d.J, d.K]],
     List.ofFn fun e => [(d.group e).val, d.coeff e],
     List.ofFn fun j => [(d.block j).val],
     List.ofFn fun B => [(d.numGroup B).val, (d.denGroup B).val, d.offset B]]
  have hhdr := netHeader_getD d.toNetData extra
  obtain ⟨hn, hm, hU, heps, hdel⟩ := hhdr
  have hex := sqSections_extra_getD d
  obtain ⟨hJ, hK, hGC, hBlk, hB⟩ := hex
  have hedges : edgeListGC (s, d.m, netEnd d.n d.m + 5) =
      List.ofFn fun e : Fin d.m =>
        (((d.tail e).val, (d.head e).val),
         (((d.lower e).toNat, (-d.lower e).toNat),
          ((d.upper e).toNat, (-d.upper e).toNat),
          ((d.start e).toNat, (-d.start e).toNat)),
         (d.group e).val, d.coeff e) := by
    apply List.ext_getElem
    · simp [edgeListGC]
    · intro i h1 h2
      simp only [edgeListGC, List.getElem_map, List.getElem_range, List.getElem_ofFn]
      have hi : i < d.m := by simpa using h2
      have he := netEdge_getD d.toNetData extra ⟨i, hi⟩
      change s.getD (9 + 9 * i + 1) 0 = _ ∧ s.getD (9 + 9 * i + 2) 0 = _ ∧
        s.getD (9 + 9 * i + 3) 0 = _ ∧ s.getD (9 + 9 * i + 4) 0 = _ ∧
        s.getD (9 + 9 * i + 5) 0 = _ ∧ s.getD (9 + 9 * i + 6) 0 = _ ∧
        s.getD (9 + 9 * i + 7) 0 = _ ∧ s.getD (9 + 9 * i + 8) 0 = _ at he
      have hgc := hGC ⟨i, hi⟩
      unfold edgeEntryGC
      dsimp only
      rw [he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2.1,
        he.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2, hgc.1, hgc.2]
  have hdem := demandList_eq d.toNetData extra
  have hblks : blkList (s, d.J, netEnd d.n d.m + 5 + 3 * d.m) =
      List.ofFn fun j : Fin d.J => (d.block j).val := by
    apply List.ext_getElem
    · simp [blkList]
    · intro i h1 h2
      simp only [blkList, List.getElem_map, List.getElem_range, List.getElem_ofFn]
      exact hBlk ⟨i, by simpa using h2⟩
  have hscan := blockScan_spec d.block
  have hdir : (List.range d.K).map (sqDirEntry d.K) =
      List.ofFn fun B : Fin d.K => (B.val * 6, 6, 5) := by
    apply List.ext_getElem <;> simp [sqDirEntry]
  let bBase := netEnd d.n d.m + 5 + 3 * d.m + 1 + 2 * d.J
  let rnks := (blockScan (d.K, List.ofFn fun j : Fin d.J => (d.block j).val)).2.2.1
  have hrows : (List.range (6 * d.K)).map (sqRowEntry (s, rnks, d.K, d.U, bBase)) =
      (List.ofFn fun B : Fin d.K =>
        sqOverLinRatRows (sqNumRank x B).val (sqDenRank x B).val d.U (d.offset B)).flatten := by
    have hflat_len : ((List.ofFn fun B : Fin d.K =>
        sqOverLinRatRows (sqNumRank x B).val (sqDenRank x B).val d.U (d.offset B)).flatten).length =
        6 * d.K := by
      rw [List.length_flatten]
      have hmap : (List.ofFn fun B : Fin d.K =>
          sqOverLinRatRows (sqNumRank x B).val (sqDenRank x B).val d.U (d.offset B)).map
          List.length = List.replicate d.K 6 := by
        apply List.ext_getElem <;> simp [sqOverLinRatRows]
      rw [hmap, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
    apply List.ext_getElem
    · simp [hflat_len]
    · intro idx h1 h2
      have hidx : idx < 6 * d.K := by simpa using h1
      simp only [List.getElem_map, List.getElem_range]
      let BVal := idx / 6
      let rVal := idx - BVal * 6
      have hBLt : BVal < d.K := (Nat.div_lt_iff_lt_mul (by decide : 0 < 6)).mpr (by omega)
      have hrLt : rVal < 6 := by
        have hdm := Nat.div_add_mod idx 6
        have hmod := Nat.mod_lt idx (by decide : 0 < 6)
        omega
      have heqIdx : BVal * 6 + rVal = idx := by
        have hle : BVal * 6 ≤ idx := by rw [Nat.mul_comm]; exact Nat.mul_div_le idx 6
        omega
      have hgetFlat : ∀ {k : ℕ} (f : Fin k → List Rational.RatRow)
          (hf : ∀ i, (f i).length = 6) (B : Fin k) (r : ℕ) (hr : r < 6)
          (hbound : B.val * 6 + r < (List.ofFn f).flatten.length),
          (List.ofFn f).flatten[B.val * 6 + r]'hbound = (f B)[r]'(by rw [hf B]; exact hr) := by
        intro k f hf B r hr hbound
        induction k with
        | zero => exact Fin.elim0 B
        | succ k ih =>
          simp only [List.ofFn_succ, List.flatten_cons] at hbound ⊢
          cases B using Fin.cases with
          | zero =>
            simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add] at hbound ⊢
            rw [List.getElem_append_left (by rw [hf 0]; exact hr)]
          | succ B' =>
            simp only [Fin.val_succ, Nat.add_mul, Nat.one_mul] at hbound ⊢
            have hge : (f 0).length ≤ B'.val * 6 + 6 + r := by rw [hf 0]; omega
            rw [List.getElem_append_right hge]
            have hsub : B'.val * 6 + 6 + r - (f 0).length = B'.val * 6 + r := by rw [hf 0]; omega
            simp only [hsub]
            exact ih (fun j => f j.succ) (fun j => hf j.succ) B' _
      let Bf : Fin d.K := ⟨BVal, hBLt⟩
      have hflat := hgetFlat (fun B : Fin d.K =>
        sqOverLinRatRows (sqNumRank x B).val (sqDenRank x B).val d.U (d.offset B))
        (fun _ => rfl) Bf rVal hrLt (by simpa [heqIdx, Bf] using h2)
      simp only [Bf, heqIdx] at hflat
      rw [hflat]
      obtain ⟨hng, hdg, hoff⟩ := hB Bf
      have hrng : rnks.getD (d.numGroup Bf).val 0 = (sqNumRank x Bf).val := by
        simpa [sqNumRank, rnks] using hscan.2.2.2.2.1 (d.numGroup Bf)
      have hrdg : rnks.getD (d.denGroup Bf).val 0 = (sqDenRank x Bf).val := by
        simpa [sqDenRank, rnks] using hscan.2.2.2.2.1 (d.denGroup Bf)
      unfold sqRowEntry
      dsimp only
      change (if rVal = 0 then (0, rnks.getD (s.getD (bBase + 2 + 4 * BVal) 0) 0, 0, ((0, 0), 0))
        else if rVal = 1 then (0, rnks.getD (s.getD (bBase + 3 + 4 * BVal) 0) 0, 0, ((0, 0), 0))
        else if rVal = 2 then (1, 0, 0, ((s.getD (bBase + 4 + 4 * BVal) 0, 0), d.U))
        else if rVal = 3 then (3, 0, 0, ((0, 0), 0))
        else if rVal = 4 then (2, 1, 2, ((0, 0), 0))
        else (4, 3, 4, ((0, 0), 0))) = _
      rw [hng, hdg, hoff, hrng, hrdg]
      have : rVal = 0 ∨ rVal = 1 ∨ rVal = 2 ∨ rVal = 3 ∨ rVal = 4 ∨ rVal = 5 := by omega
      rcases this with h0 | h0 | h0 | h0 | h0 | h0 <;> simp [h0, sqOverLinRatRows, Bf]
  have hRpub : 2 * (if 2 + d.n + d.m + d.K + d.U < 3 then 3 else 2 + d.n + d.m + d.K + d.U) =
      PublicInput.R x := by
    change 2 * _ = 2 * max (2 + d.n + d.m + d.K + d.U) 3
    congr 1; split_ifs <;> omega
  change sqFront (s, tapeLen) = _
  unfold sqFront CoreInstance.toParsed sqCoreInstance sqStore CoreInstance.arity
  have hL :
      (((((s.getD 3 0, s.getD 4 0, s.getD (netEnd (s.getD 3 0) (s.getD 4 0) + 2) 0,
          s.getD (netEnd (s.getD 3 0) (s.getD 4 0) + 3) 0),
        (s.getD 5 0, s.getD 6 0, s.getD 7 0)),
        (6, 1),
        (2 * (if 2 + s.getD 3 0 + s.getD 4 0 + s.getD (netEnd (s.getD 3 0) (s.getD 4 0) + 3) 0 +
          s.getD 5 0 < 3 then 3 else 2 + s.getD 3 0 + s.getD 4 0 +
          s.getD (netEnd (s.getD 3 0) (s.getD 4 0) + 3) 0 + s.getD 5 0),
         (blockScan (s.getD (netEnd (s.getD 3 0) (s.getD 4 0) + 3) 0,
           blkList (s, s.getD (netEnd (s.getD 3 0) (s.getD 4 0) + 2) 0,
             netEnd (s.getD 3 0) (s.getD 4 0) + 5 + 3 * s.getD 4 0))).2.2.2,
         (blockScan (s.getD (netEnd (s.getD 3 0) (s.getD 4 0) + 3) 0,
           blkList (s, s.getD (netEnd (s.getD 3 0) (s.getD 4 0) + 2) 0,
             netEnd (s.getD 3 0) (s.getD 4 0) + 5 + 3 * s.getD 4 0))).2.2.2 + 8),
        edgeListGC (s, s.getD 4 0, netEnd (s.getD 3 0) (s.getD 4 0) + 5),
        demandList (s, s.getD 3 0, s.getD 4 0),
        (blockScan (s.getD (netEnd (s.getD 3 0) (s.getD 4 0) + 3) 0,
          blkList (s, s.getD (netEnd (s.getD 3 0) (s.getD 4 0) + 2) 0,
            netEnd (s.getD 3 0) (s.getD 4 0) + 5 + 3 * s.getD 4 0))).1),
       (6, (List.range (s.getD (netEnd (s.getD 3 0) (s.getD 4 0) + 3) 0)).map
          (sqDirEntry (s.getD (netEnd (s.getD 3 0) (s.getD 4 0) + 3) 0)),
        (List.range (6 * s.getD (netEnd (s.getD 3 0) (s.getD 4 0) + 3) 0)).map
          (sqRowEntry (s, (blockScan (s.getD (netEnd (s.getD 3 0) (s.getD 4 0) + 3) 0,
            blkList (s, s.getD (netEnd (s.getD 3 0) (s.getD 4 0) + 2) 0,
              netEnd (s.getD 3 0) (s.getD 4 0) + 5 + 3 * s.getD 4 0))).2.2.1,
            s.getD (netEnd (s.getD 3 0) (s.getD 4 0) + 3) 0, s.getD 5 0,
            netEnd (s.getD 3 0) (s.getD 4 0) + 5 + 3 * s.getD 4 0 + 1 +
              2 * s.getD (netEnd (s.getD 3 0) (s.getD 4 0) + 2) 0)))) :
        ParsedCore × CircuitStore) =
      ((((d.n, d.m, d.J, d.K), (d.U, d.eps, d.delta)), (6, 1),
        (PublicInput.R x, blockArity d.block, blockArity d.block + 8),
        List.ofFn fun e => (((d.tail e).val, (d.head e).val),
          (((d.lower e).toNat, (-d.lower e).toNat),
           ((d.upper e).toNat, (-d.upper e).toNat),
           ((d.start e).toNat, (-d.start e).toNat)),
          (d.group e).val, d.coeff e),
        List.ofFn fun v => ((d.demand v).toNat, (-d.demand v).toNat),
        List.ofFn fun j => (d.block j).val),
       (6, List.ofFn fun B : Fin d.K => (B.val * 6, 6, 5),
        (List.ofFn fun B : Fin d.K =>
          sqOverLinRatRows (sqNumRank x B).val (sqDenRank x B).val d.U (d.offset B)).flatten)) := by
    have hs3 : s.getD 3 0 = d.n := hn
    have hs4 : s.getD 4 0 = d.m := hm
    have hs5 : s.getD 5 0 = d.U := hU
    have hs6 : s.getD 6 0 = d.eps := heps
    have hs7 : s.getD 7 0 = d.delta := hdel
    have hdem' : demandList (s, d.n, d.m) =
        List.ofFn fun v => ((d.demand v).toNat, (-d.demand v).toNat) := hdem
    rw [hs3, hs4, hs5, hs6, hs7, hJ, hK, hblks, hscan.1, hscan.2.2.2.2.2, hRpub, hedges,
      hdem', hdir]
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl hrows))
  exact hL

/-! ## 4. `CoreProvider SqOverLinInput CircuitStore` and `tSquareOverLinear` -/

private theorem J_le_m_of_surj {m J : ℕ} (g : Fin m → Fin J) (hg : Function.Surjective g) :
    J ≤ m := by
  have h := Fintype.card_le_of_surjective g hg
  simpa using h

set_option maxHeartbeats 800000 in
-- Large `CoreProvider` structure assembly across all bounds.
theorem sqProvider_exists :
    ∃ (A : ℕ) (P : CoreProvider SqOverLinInput CircuitStore),
      P.core = sqCoreInstance A := by
  obtain ⟨E, A, _, hE⟩ := circuit_implements_tight
  obtain ⟨copyS, measureS, C_ops, hcopy, hmeas⟩ := circuitStore_ops
  let C_front := max (200 * (C_ops + 1)) 400
  have hsz_basic (x : SqOverLinInput) :
      x.1.n + x.1.m + x.1.J + x.1.K + 1 ≤ 2 * PublicInput.size x := by
    have hJm : x.1.J ≤ x.1.m := J_le_m_of_surj x.1.group x.2.onto
    have hk1 : 1 ≤ blockArity x.1.block := le_max_left 1 _
    change x.1.n + x.1.m + x.1.J + x.1.K + 1 ≤
      2 * solverSize x.1.n x.1.m x.1.K (blockArity x.1.block) (blockArity x.1.block + 8)
        3 x.1.U x.1.eps
    unfold solverSize
    have h1 : 1 ≤ (blockArity x.1.block) ^ 2 * ((blockArity x.1.block) ^ 2 +
        (blockArity x.1.block + 8)) := by nlinarith
    have h2 : x.1.m ≤ x.1.m * ((blockArity x.1.block) ^ 2 *
        ((blockArity x.1.block) ^ 2 + (blockArity x.1.block + 8))) :=
      Nat.le_mul_of_pos_right _ h1
    have h3 : x.1.K ≤ x.1.K * (1 + (blockArity x.1.block + 8)) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have h4 : 1 ≤ Nat.sqrt (x.1.U / x.1.eps) + 1 := by omega
    have h5 : x.1.n + x.1.m + x.1.K + 1 ≤
        x.1.n + x.1.m * (blockArity x.1.block) ^ 2 *
          ((blockArity x.1.block) ^ 2 + (blockArity x.1.block + 8)) +
          x.1.K * (1 + (blockArity x.1.block + 8)) + 1 := by
      rw [Nat.mul_assoc]; omega
    nlinarith
  refine ⟨A, {
    evaluator := E
    copyStore := copyS
    measureStore := measureS
    front := sqFront
    frontRegion := sqFrontRegion
    core := sqCoreInstance A
    C_front := C_front
    d_front := 2
    C_eval := 10 * A + 10
    d_eval := 1
    C_κ := 20
    C_W₀ := 4
    C_H := 200
    d_H := 1
    C_size := 10
    minTape := fun _ => 0
    minTape_le := fun _ => Nat.zero_le _
    front_eq := fun x tapeLen _ => sqFront_eq A x tapeLen
    front_cost := fun x tapeLen => by
      let extra : List (List (List ℕ)) :=
        [[[x.1.J, x.1.K]],
         List.ofFn fun e => [(x.1.group e).val, x.1.coeff e],
         List.ofFn fun j => [(x.1.block j).val],
         List.ofFn fun B => [(x.1.numGroup B).val, (x.1.denGroup B).val, x.1.offset B]]
      have hhdr := netHeader_getD x.1.toNetData extra
      have hex := sqSections_extra_getD x.1
      have hc := sqFrontRegion_cost
        (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), tapeLen)
      have hn : (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)).getD 3 0 = x.1.n :=
        hhdr.1
      have hm : (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)).getD 4 0 = x.1.m :=
        hhdr.2.1
      dsimp only at hc
      rw [hn, hm] at hc
      have hJ : (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)).getD
          (10 + 9 * x.1.m + 3 * x.1.n + 2) 0 = x.1.J := hex.1
      have hK : (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)).getD
          (10 + 9 * x.1.m + 3 * x.1.n + 3) 0 = x.1.K := hex.2.1
      rw [hJ, hK] at hc
      have hlog : 1 ≤ (logScale x) ^ 2 := Nat.one_le_pow _ _ (by unfold logScale; omega)
      have hCf : 200 ≤ C_front := by unfold C_front; omega
      have hsz := hsz_basic x
      calc sqFrontRegion.plan.cost _
          ≤ 100 * (x.1.n + x.1.m + x.1.J + x.1.K + 1) := hc
        _ ≤ 100 * (2 * PublicInput.size x) := Nat.mul_le_mul_left 100 hsz
        _ = 200 * PublicInput.size x := by ring
        _ ≤ C_front * (PublicInput.size x + 1) := Nat.mul_le_mul hCf (by omega)
        _ ≤ C_front * (PublicInput.size x + 1) * (logScale x) ^ 2 :=
          Nat.le_mul_of_pos_right _ (by omega)
    implements := fun x =>
      hE (sqCircuitBlocks x) (sqStore x) (2 * Nat.clog 2 x.1.U + 1) (blockArity x.1.block) 6
        (sqStore_encodes x)
        (fun B => le_trans (Finset.le_sup (f := fun b => (members x.1.block b).card)
          (Finset.mem_univ B)) (le_max_right 1 _))
        (fun _ => le_rfl)
    copyStore_cost := fun x => by
      have hlen1 : (sqStore x).2.1.length = x.1.K := by simp [sqStore]
      have hlen2 : (sqStore x).2.2.length = 6 * x.1.K := by
        unfold sqStore; rw [List.length_flatten]
        have hmap : (List.ofFn fun B : Fin x.1.K =>
            sqOverLinRatRows (sqNumRank x B).val (sqDenRank x B).val x.1.U (x.1.offset B)).map
            List.length = List.replicate x.1.K 6 := by
          apply List.ext_getElem <;> simp [sqOverLinRatRows]
        rw [hmap, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
      have hlog : 1 ≤ (logScale x) ^ 2 := Nat.one_le_pow _ _ (by unfold logScale; omega)
      have hsz := hsz_basic x
      have hCf : 14 * C_ops ≤ C_front := by unfold C_front; omega
      refine (hcopy (sqStore x)).trans ?_
      rw [hlen1, hlen2]
      calc C_ops * (x.1.K + 6 * x.1.K + 1)
          ≤ C_ops * (7 * (x.1.n + x.1.m + x.1.J + x.1.K + 1)) :=
            Nat.mul_le_mul_left _ (by omega)
        _ ≤ C_ops * (7 * (2 * PublicInput.size x)) := Nat.mul_le_mul_left _ (by omega)
        _ = (14 * C_ops) * PublicInput.size x := by ring
        _ ≤ C_front * (PublicInput.size x + 1) := Nat.mul_le_mul hCf (by omega)
        _ ≤ C_front * (PublicInput.size x + 1) * (logScale x) ^ 2 :=
          Nat.le_mul_of_pos_right _ (by omega)
    measureStore_cost := fun x => by
      have hlen1 : (sqStore x).2.1.length = x.1.K := by simp [sqStore]
      have hlen2 : (sqStore x).2.2.length = 6 * x.1.K := by
        unfold sqStore; rw [List.length_flatten]
        have hmap : (List.ofFn fun B : Fin x.1.K =>
            sqOverLinRatRows (sqNumRank x B).val (sqDenRank x B).val x.1.U (x.1.offset B)).map
            List.length = List.replicate x.1.K 6 := by
          apply List.ext_getElem <;> simp [sqOverLinRatRows]
        rw [hmap, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
      have hlog : 1 ≤ (logScale x) ^ 2 := Nat.one_le_pow _ _ (by unfold logScale; omega)
      have hsz := hsz_basic x
      have hCf : 14 * C_ops ≤ C_front := by unfold C_front; omega
      refine (hmeas (sqStore x)).trans ?_
      rw [hlen1, hlen2]
      calc C_ops * (x.1.K + 6 * x.1.K + 1)
          ≤ C_ops * (7 * (x.1.n + x.1.m + x.1.J + x.1.K + 1)) :=
            Nat.mul_le_mul_left _ (by omega)
        _ ≤ C_ops * (7 * (2 * PublicInput.size x)) := Nat.mul_le_mul_left _ (by omega)
        _ = (14 * C_ops) * PublicInput.size x := by ring
        _ ≤ C_front * (PublicInput.size x + 1) := Nat.mul_le_mul hCf (by omega)
        _ ≤ C_front * (PublicInput.size x + 1) * (logScale x) ^ 2 :=
          Nat.le_mul_of_pos_right _ (by omega)
    store_metric := fun x => by
      let R := PublicInput.R x
      have hNle : 2 + x.1.n + x.1.m + x.1.K + x.1.U ≤ R / 2 := by
        change _ ≤ (2 * max (2 + x.1.n + x.1.m + x.1.K + x.1.U) 3) / 2
        rw [Nat.mul_div_right _ (by decide : 0 < 2)]
        exact le_max_left _ _
      have hRge : 6 ≤ R := by
        change 6 ≤ 2 * max (2 + x.1.n + x.1.m + x.1.K + x.1.U) 3
        have := le_max_right (2 + x.1.n + x.1.m + x.1.K + x.1.U) 3
        omega
      have hJm : x.1.J ≤ x.1.m := J_le_m_of_surj x.1.group x.2.onto
      have hlen1 : (sqStore x).2.1.length = x.1.K := by simp [sqStore]
      have hlen2 : (sqStore x).2.2.length = 6 * x.1.K := by
        unfold sqStore; rw [List.length_flatten]
        have hmap : (List.ofFn fun B : Fin x.1.K =>
            sqOverLinRatRows (sqNumRank x B).val (sqDenRank x B).val x.1.U (x.1.offset B)).map
            List.length = List.replicate x.1.K 6 := by
          apply List.ext_getElem <;> simp [sqOverLinRatRows]
        rw [hmap, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
      let V := (R + 2) ^ 2
      have hK_le : x.1.K ≤ R := by omega
      have hU_le : x.1.U ≤ R := by omega
      have hm_le : x.1.m ≤ R := by omega
      have hV6 : 6 ≤ V := by unfold V; nlinarith
      have hV6K : 6 * x.1.K ≤ V := by unfold V; nlinarith
      have hmet := circuitStore_inputMetric_le (sqStore x) V hV6 (by rw [hlen1]; nlinarith)
        (fun d hd => by
          simp only [sqStore, List.mem_ofFn] at hd
          obtain ⟨B, rfl⟩ := hd
          have hB : B.val ≤ x.1.K := B.isLt.le
          exact ⟨by unfold V; nlinarith, hV6, by unfold V; nlinarith⟩)
        (by rw [hlen2]; exact hV6K)
        (fun r hr => by
          simp only [sqStore, List.mem_flatten, List.mem_ofFn] at hr
          obtain ⟨l, ⟨B, rfl⟩, hrl⟩ := hr
          have hoff : x.1.offset B ≤ x.1.U ^ 2 := x.2.offset_le B
          have hU2 : x.1.U ^ 2 ≤ V := by unfold V; nlinarith
          have hrn : (sqNumRank x B).val ≤ x.1.J := by
            calc (sqNumRank x B).val ≤ (members x.1.block B).card := (sqNumRank x B).isLt.le
              _ ≤ Fintype.card (Fin x.1.J) := Finset.card_le_univ _
              _ = x.1.J := Fintype.card_fin _
          have hrd : (sqDenRank x B).val ≤ x.1.J := by
            calc (sqDenRank x B).val ≤ (members x.1.block B).card := (sqDenRank x B).isLt.le
              _ ≤ Fintype.card (Fin x.1.J) := Finset.card_le_univ _
              _ = x.1.J := Fintype.card_fin _
          have hJ_le : x.1.J ≤ V := by unfold V; nlinarith
          unfold sqOverLinRatRows at hrl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrl
          rcases hrl with rfl | rfl | rfl | rfl | rfl | rfl <;>
            dsimp only <;>
            refine ⟨by unfold V; nlinarith, by omega, by unfold V; nlinarith,
              by omega, by omega, by unfold V; nlinarith⟩)
      refine hmet.trans ?_
      have h3 : 3 + 3 * (sqStore x).2.1.length + 6 * (sqStore x).2.2.length ≤ (R + 2) ^ 3 := by
        rw [hlen1, hlen2]
        have h1 : 3 + 3 * x.1.K + 6 * (6 * x.1.K) ≤ 20 * (R + 2) := by omega
        have h2 : 20 ≤ (R + 2) ^ 2 := by nlinarith
        calc 3 + 3 * x.1.K + 6 * (6 * x.1.K)
            ≤ 20 * (R + 2) := h1
          _ ≤ (R + 2) ^ 2 * (R + 2) := Nat.mul_le_mul_right _ h2
          _ = (R + 2) ^ 3 := by ring
      have hmax : max V (3 + 3 * (sqStore x).2.1.length + 6 * (sqStore x).2.2.length) ≤
          (R + 2) ^ 3 := max_le (Nat.pow_le_pow_right (by omega) (by decide)) h3
      have hCf : 3 ≤ C_front := by unfold C_front; omega
      exact hmax.trans ((Nat.pow_le_pow_right (by omega) hCf).trans
        (Nat.le_mul_of_pos_right _ (by omega)))
    queryWork_le := fun x W b => by
      change circuitWorkTight A 6 (blockArity x.1.block) 6 W b ≤ _
      unfold circuitWorkTight
      have hclog : Nat.clog 2 6 ≤ 3 := by decide
      have hlog : 1 ≤ logScale x := by unfold logScale; omega
      have h1 : b + W + Nat.clog 2 6 + 1 ≤ 4 * (b + W + logScale x) := by omega
      rw [pow_one]
      have ha : A * (6 + blockArity x.1.block + 1) * (b + W + Nat.clog 2 6 + 1) ≤
          A * (blockArity x.1.block + 8 + 1) * (4 * (b + W + logScale x)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left A (by omega)) h1
      have hb : A * (blockArity x.1.block + 8 + 1) * (4 * (b + W + logScale x)) =
          (4 * A) * (blockArity x.1.block + 8 + 1) * (b + W + logScale x) := by ring
      rw [hb] at ha
      exact ha.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
    kappa_le := fun x => by
      change 512 * ((6 : ℕ) : ℝ) ^ 4 ≤ (PublicInput.R x + 2 : ℝ) ^ 20
      have hR : (8 : ℝ) ≤ PublicInput.R x + 2 := by
        have : 6 ≤ PublicInput.R x := by
          change 6 ≤ 2 * max (2 + x.1.n + x.1.m + x.1.K + x.1.U) 3
          have := le_max_right (2 + x.1.n + x.1.m + x.1.K + x.1.U) 3; omega
        exact_mod_cast (show 8 ≤ PublicInput.R x + 2 by omega)
      have h1 : (512 * (6 : ℝ) ^ 4) ≤ 8 ^ 20 := by norm_num
      have h2 : (8 : ℝ) ^ 20 ≤ (PublicInput.R x + 2 : ℝ) ^ 20 := by gcongr
      norm_num at h1 ⊢
      linarith
    W₀_le := fun x => by
      change 2 * Nat.clog 2 x.1.U + 1 ≤ 4 * logScale x
      have hU : x.1.U ≤ PublicInput.R x := by
        change x.1.U ≤ 2 * max (2 + x.1.n + x.1.m + x.1.K + x.1.U) 3
        have := le_max_left (2 + x.1.n + x.1.m + x.1.K + x.1.U) 3; omega
      have hclog := clog_le_logScale x x.1.U hU
      have hlog : 1 ≤ logScale x := by unfold logScale; omega
      omega
    H_le := fun x W b => by
      change circuitExponent 6 W b ≤
        200 * (PublicInput.R x + 2) ^ 1 * (W + b + logScale x) ^ 1
      unfold circuitExponent
      have hclog : Nat.clog 2 6 ≤ 3 := by decide
      have hlog : 1 ≤ logScale x := by unfold logScale; omega
      have hR : 1 ≤ PublicInput.R x + 2 := by omega
      rw [pow_one, pow_one]
      have h1 : (2 * W + 1 + 6) * 6 + 2 * b + 2 * Nat.clog 2 6 + 2 * W + 6 ≤
          200 * (W + b + logScale x) := by omega
      exact h1.trans (by
        have := Nat.mul_le_mul_left 200 hR
        nlinarith)
    R_two := fun x => by
      change 2 ≤ 2 * max (2 + x.1.n + x.1.m + x.1.K + x.1.U) 3
      have := le_max_right (2 + x.1.n + x.1.m + x.1.K + x.1.U) 3; omega
    R_dims := fun x => by
      change x.1.n + x.1.m + x.1.K + 2 * x.1.U ≤ 2 * max (2 + x.1.n + x.1.m + x.1.K + x.1.U) 3
      have := le_max_left (2 + x.1.n + x.1.m + x.1.K + x.1.U) 3; omega
    R_curv := fun x => by
      change ((6 : ℝ) / (1 : ℕ)) ≤ PublicInput.R x
      rw [Nat.cast_one, div_one]
      have : 6 ≤ PublicInput.R x := by
        change 6 ≤ 2 * max (2 + x.1.n + x.1.m + x.1.K + x.1.U) 3
        have := le_max_right (2 + x.1.n + x.1.m + x.1.K + x.1.U) 3; omega
      exact_mod_cast this
    size_dom := fun x => by
      dsimp only [sqCoreInstance, CoreInstance.arity]
      rw [show (6 + 1 - 1) / 1 = 6 by decide]
      change solverSize x.1.n x.1.m x.1.K (blockArity x.1.block) (blockArity x.1.block + 8)
          6 x.1.U x.1.eps ≤
        10 * solverSize x.1.n x.1.m x.1.K (blockArity x.1.block) (blockArity x.1.block + 8)
          3 x.1.U x.1.eps
      unfold solverSize
      ring_nf
      omega
    size_le_R := fun x => by
      change solverSize x.1.n x.1.m x.1.K (blockArity x.1.block) (blockArity x.1.block + 8)
          3 x.1.U x.1.eps ≤ (PublicInput.R x + 2) ^ 10
      unfold solverSize
      let R := PublicInput.R x
      have hR6 : 6 ≤ R := by
        change 6 ≤ 2 * max (2 + x.1.n + x.1.m + x.1.K + x.1.U) 3
        have := le_max_right (2 + x.1.n + x.1.m + x.1.K + x.1.U) 3; omega
      have hNle2 : 2 * (2 + x.1.n + x.1.m + x.1.K + x.1.U) ≤ R := by
        change _ ≤ 2 * max (2 + x.1.n + x.1.m + x.1.K + x.1.U) 3
        exact Nat.mul_le_mul_left 2 (le_max_left _ _)
      have hJm : x.1.J ≤ x.1.m := J_le_m_of_surj x.1.group x.2.onto
      have hk_le : blockArity x.1.block ≤ x.1.J + 1 := by
        unfold blockArity
        refine max_le (by omega) (Finset.sup_le fun B _ => ?_)
        have hc : (members x.1.block B).card ≤ Fintype.card (Fin x.1.J) := Finset.card_le_univ _
        rw [Fintype.card_fin] at hc; omega
      have hsq : Nat.sqrt (x.1.U / x.1.eps) ≤ x.1.U :=
        (Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)
      have hkR : blockArity x.1.block ≤ R := by omega
      have hk8 : blockArity x.1.block + 8 ≤ 2 * (R + 2) := by omega
      have h1 : x.1.m * (blockArity x.1.block) ^ 2 *
          ((blockArity x.1.block) ^ 2 + (blockArity x.1.block + 8)) ≤ (R + 2) ^ 6 := by
        have ha : x.1.m ≤ R + 2 := by omega
        have hb : (blockArity x.1.block) ^ 2 ≤ (R + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have hc : (blockArity x.1.block) ^ 2 + (blockArity x.1.block + 8) ≤ (R + 2) ^ 3 := by
          have h1' : (R + 2) ^ 2 + 2 * (R + 2) ≤ (R + 2) ^ 3 := by
            have : (R + 2) ^ 3 = (R + 2) * (R + 2) ^ 2 := by ring
            rw [this]; nlinarith
          omega
        calc x.1.m * (blockArity x.1.block) ^ 2 *
              ((blockArity x.1.block) ^ 2 + (blockArity x.1.block + 8))
            ≤ (R + 2) * (R + 2) ^ 2 * (R + 2) ^ 3 :=
              Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
          _ = (R + 2) ^ 6 := by ring
      have h2 : x.1.K * (1 + (blockArity x.1.block + 8)) ≤ (R + 2) ^ 3 := by
        have hK : x.1.K ≤ R + 2 := by omega
        have h9 : 1 + (blockArity x.1.block + 8) ≤ (R + 2) ^ 2 := by nlinarith
        calc x.1.K * (1 + (blockArity x.1.block + 8))
            ≤ (R + 2) * (R + 2) ^ 2 := Nat.mul_le_mul hK h9
          _ = (R + 2) ^ 3 := by ring
      have h3 : x.1.n + x.1.m * (blockArity x.1.block) ^ 2 *
          ((blockArity x.1.block) ^ 2 + (blockArity x.1.block + 8)) +
          x.1.K * (1 + (blockArity x.1.block + 8)) + 1 ≤ (R + 2) ^ 7 := by
        have hp1 : (R + 2) ^ 3 ≤ (R + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
        have hp2 : R + 2 ≤ (R + 2) ^ 6 := le_self_pow₀ (by omega) (by decide)
        have hp3 : 4 * (R + 2) ^ 6 ≤ (R + 2) ^ 7 := by
          rw [pow_succ]; nlinarith
        omega
      have h4 : 3 * (Nat.sqrt (x.1.U / x.1.eps) + 1) ≤ (R + 2) ^ 3 := by
        have h1' : 3 * (Nat.sqrt (x.1.U / x.1.eps) + 1) ≤ 3 * (R + 2) := by omega
        have h2' : 3 ≤ (R + 2) ^ 2 := by nlinarith
        calc 3 * (Nat.sqrt (x.1.U / x.1.eps) + 1)
            ≤ 3 * (R + 2) := h1'
          _ ≤ (R + 2) ^ 2 * (R + 2) := Nat.mul_le_mul_right _ h2'
          _ = (R + 2) ^ 3 := by ring
      rw [Nat.mul_assoc]
      calc _ ≤ (R + 2) ^ 7 * (R + 2) ^ 3 := Nat.mul_le_mul h3 h4
        _ = (R + 2) ^ 10 := by ring
    encode_len := fun x => by
      have hlen : (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)).length =
          17 + 12 * x.1.m + 3 * x.1.n + 2 * x.1.J + 4 * x.1.K := by
        change (Formalgo.Code.encode (Value := ℕ) x.1.sections).length = _
        unfold SqOverLinData.sections
        rw [netSections_prefix_length]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, encodeSec,
          List.length_append, List.length_cons, List.length_nil]
        have h1 := flatMap_ofFn_uniform_length (w := 2)
          (fun e : Fin x.1.m => [(x.1.group e).val, x.1.coeff e]) (fun _ => rfl)
        have h2 := flatMap_ofFn_uniform_length (w := 1)
          (fun j : Fin x.1.J => [(x.1.block j).val]) (fun _ => rfl)
        have h3 := flatMap_ofFn_uniform_length (w := 3)
          (fun B : Fin x.1.K => [(x.1.numGroup B).val, (x.1.denGroup B).val, x.1.offset B])
          (fun _ => rfl)
        rw [h1, h2, h3]; unfold netEnd; omega
      rw [hlen]
      have hsz := hsz_basic x
      have hlog : 1 ≤ (logScale x) ^ 2 := Nat.one_le_pow _ _ (by unfold logScale; omega)
      have hCf : 40 ≤ C_front := by unfold C_front; omega
      have h1 : 17 + 12 * x.1.m + 3 * x.1.n + 2 * x.1.J + 4 * x.1.K ≤
          20 * (x.1.n + x.1.m + x.1.J + x.1.K + 1) := by omega
      calc _ ≤ 20 * (x.1.n + x.1.m + x.1.J + x.1.K + 1) := h1
        _ ≤ 20 * (2 * PublicInput.size x) := Nat.mul_le_mul_left 20 hsz
        _ = 40 * PublicInput.size x := by ring
        _ ≤ C_front * (PublicInput.size x + 1) := Nat.mul_le_mul hCf (by omega)
        _ ≤ C_front * (PublicInput.size x + 1) * (logScale x) ^ 2 :=
          Nat.le_mul_of_pos_right _ (by omega)
    encode_metric := fun x => by
      let R := PublicInput.R x
      have hNle2 : 2 * (2 + x.1.n + x.1.m + x.1.K + x.1.U) ≤ R := by
        change _ ≤ 2 * max (2 + x.1.n + x.1.m + x.1.K + x.1.U) 3
        exact Nat.mul_le_mul_left 2 (le_max_left _ _)
      have hJm : x.1.J ≤ x.1.m := J_le_m_of_surj x.1.group x.2.onto
      let S := R + PublicInput.size x + 2
      have hS6 : 6 ≤ S := by dsimp only [S]; omega
      have hS_sq : S ≤ S ^ 2 := by nlinarith
      let cap := 30 * S ^ 2
      have h8 : 8 ≤ cap := by dsimp only [cap]; nlinarith
      have hn : x.1.n ≤ cap := by
        have : x.1.n ≤ S := by dsimp only [S]; omega
        dsimp only [cap]; nlinarith
      have hm : x.1.m ≤ cap := by
        have : x.1.m ≤ S := by dsimp only [S]; omega
        dsimp only [cap]; nlinarith
      have hJ : x.1.J ≤ cap := by
        have : x.1.J ≤ S := by dsimp only [S]; omega
        dsimp only [cap]; nlinarith
      have hK : x.1.K ≤ cap := by
        have : x.1.K ≤ S := by dsimp only [S]; omega
        dsimp only [cap]; nlinarith
      have hU2 : x.1.U ^ 2 ≤ cap := by
        have hUS : x.1.U ≤ S := by dsimp only [S]; omega
        have hsq : x.1.U ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left hUS 2
        dsimp only [cap]; omega
      have hnet := netSections_fits x.1.toNetData x.2.net cap h8 hn hm hU2
      have hlen : (Formalgo.Code.encode (Value := ℕ) x.1.sections).length ≤ cap := by
        unfold SqOverLinData.sections
        rw [netSections_prefix_length]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, encodeSec,
          List.length_append, List.length_cons, List.length_nil]
        have h1 := flatMap_ofFn_uniform_length (w := 2)
          (fun e : Fin x.1.m => [(x.1.group e).val, x.1.coeff e]) (fun _ => rfl)
        have h2 := flatMap_ofFn_uniform_length (w := 1)
          (fun j : Fin x.1.J => [(x.1.block j).val]) (fun _ => rfl)
        have h3 := flatMap_ofFn_uniform_length (w := 3)
          (fun B : Fin x.1.K => [(x.1.numGroup B).val, (x.1.denGroup B).val, x.1.offset B])
          (fun _ => rfl)
        rw [h1, h2, h3]
        unfold netEnd
        have hsum : 10 + 9 * x.1.m + 3 * x.1.n +
            (4 + (x.1.m * (2 + 1) + 1 + (x.1.J * (1 + 1) + 1 + (x.1.K * (3 + 1) + 1)))) ≤
            25 * S := by
          dsimp only [S]; omega
        dsimp only [cap]
        nlinarith
      have hfits : WordMetric.Fits cap x.1.sections := by
        refine WordMetric.list (by unfold SqOverLinData.sections NetData.sections; simp; omega) ?_
        intro sec hsec
        unfold SqOverLinData.sections at hsec
        rw [List.mem_append] at hsec
        rcases hsec with hsec | hsec
        · exact hnet sec hsec
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsec
          rcases hsec with rfl | rfl | rfl | rfl
          · refine WordMetric.list (by simp; omega) fun r hr => ?_
            rw [List.mem_singleton] at hr; subst hr
            refine WordMetric.list (by simp; omega) fun w hw => ?_
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl <;> exact WordMetric.nat (by omega)
          · refine WordMetric.list (by simpa using hm) fun r hr => ?_
            rw [List.mem_ofFn] at hr; obtain ⟨e, rfl⟩ := hr
            refine WordMetric.list (by simp; omega) fun w hw => ?_
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl
            · exact WordMetric.nat ((x.1.group e).isLt.le.trans hJ)
            · exact WordMetric.nat ((x.2.coeff_le e).trans hU2)
          · refine WordMetric.list (by simpa using hJ) fun r hr => ?_
            rw [List.mem_ofFn] at hr; obtain ⟨j, rfl⟩ := hr
            refine WordMetric.list (by simp; omega) fun w hw => ?_
            rw [List.mem_singleton] at hw; subst hw
            exact WordMetric.nat ((x.1.block j).isLt.le.trans hK)
          · refine WordMetric.list (by simpa using hK) fun r hr => ?_
            rw [List.mem_ofFn] at hr; obtain ⟨B, rfl⟩ := hr
            refine WordMetric.list (by simp; omega) fun w hw => ?_
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl | rfl
            · exact WordMetric.nat ((x.1.numGroup B).isLt.le.trans hJ)
            · exact WordMetric.nat ((x.1.denGroup B).isLt.le.trans hJ)
            · exact WordMetric.nat ((x.2.offset_le B).trans hU2)
      have hmet := WordMetric.metric_le hfits hlen
      have hCf : 30 ≤ C_front := by unfold C_front; omega
      exact hmet.trans (Nat.mul_le_mul_right _ hCf)
  }, rfl⟩

/-- **T-sq-over-lin:** `(1 + ε)OPT + δ` square-over-linear flow (`z_num^2 / (z_den + offset/U)`). -/
theorem tSquareOverLinear (a : ℕ) : TSquareOverLinear a := by
  obtain ⟨A, P, hcore⟩ := sqProvider_exists
  refine tCore P (fun x y hy => ?_) a
  have hcomp := acceptsCompare_of_acceptsDual (P.core x) y hy
  rw [hcore] at hcomp
  exact hcomp

end BlockFlow.Word.Applications.Direct
