import BlockFlow.Word.Applications.Direct.SqOverLin
import BlockFlow.Word.Applications.Direct.MinCost

/-!
# Dual-Potential Exports for `SqOverLin` and `MinCost`

Exposes dual vertex potentials (`AcceptsDual`) directly from the core solver pipeline for:
1. **`SqOverLinInput`** (`SqOverLinInput.acceptsDual`, `tSquareOverLinearDual`,
   `sqOverLinDualWitness`), together with the exact QOL Lagrangian dual and box-non-binding
   corollaries (`sqOverLinDual_qol_le_eval`, `sqOverLinDual_qol_closed_form`,
   `sqOverLinDual_qol_box_nonbinding`, `sqOverLinDual_qol_supply_form`) matching
   Corollary 4.15 / eq. (7) of `convex_flows_and_directed_spectral_cuts`.
2. **`MinCostInput`** (`MinCostInput.acceptsDual`, `tMinCostDual`, `minCostDualWitness`),
   proving exact invariance of the Lagrangian dual under the edge-reversal reduction in
   `MinCostReduce.lean` (`minCostToEdgeData_dual_eq`, `minCostPost_acceptsDual`), together
   with the exact closed-form circulation dual and duality-gap corollaries
   (`minCostDual_circulation_eq`, `minCostDual_circulation_gap`) matching Lemma 4.8.
3. **Subroutine provider / witness exports** (`sqOverLinProvider_dual`, `minCostProvider_dual`):
   note that `BlockFlow.Word.Program.Core` currently exports `coreWitness` / `coreWitnessPost`
   / `tCore` / `tCorePost` (wrapping `runRawPost_region` with fixed tape length `bits.eval x`),
   rather than a standalone `VerifiedRegion (List ℕ × List ℕ → Output)` analogous to
   `High.highSolverRegion`. This file exports both the `SolvesNearLinear` theorems, the
   `Nonempty (Witness ...)` witnesses, and the `CoreProvider` + `AcceptsDual` bridges.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace Formalgo.Algorithms.BlockConvexFlow.Word

/-- Lagrangian dual objective for `SqOverLinInput` at vertex potentials `p`:
`inf_{ℓ ≤ g ≤ u} (energy g + ∑_v p_v (b_v - (∂ᵀ g)_v))`. -/
noncomputable def sqOverLinDual (x : SqOverLinInput) (p : Fin x.1.n → ℝ) : ℝ :=
  sInf ((fun g : Fin x.1.m → ℝ =>
      x.1.energy g + ∑ v : Fin x.1.n, p v * (x.1.val (x.1.demand v) - x.1.graph.inflow g v)) ''
    {g : Fin x.1.m → ℝ | ∀ e, x.1.val (x.1.lower e) ≤ g e ∧ g e ≤ x.1.val (x.1.upper e)})

/-- Dual-certifying acceptance predicate for `SqOverLinInput`: returns both a feasible flow
`y.flow` and vertex potentials `y.price` satisfying
`energy y.flow ≤ (1 + ε) * sqOverLinDual x y.price + δ`. -/
def SqOverLinInput.acceptsDual (x : SqOverLinInput) (y : Output) : Prop :=
  0 < y.2.1 ∧ y.2.2.1.length = x.1.m ∧ y.2.2.2.length = x.1.n ∧
    x.1.toNetData.Feasible y.flow ∧
    x.1.energy y.flow ≤ (1 + x.1.ε) * sqOverLinDual x y.price + x.1.δ

/-- Lagrangian dual objective for `MinCostInput` at vertex potentials `p`:
`inf_{ℓ ≤ g ≤ u} (shiftedCost g + ∑_v p_v (b_v - (∂ᵀ g)_v))`. -/
noncomputable def minCostDual (x : MinCostInput) (p : Fin x.1.n → ℝ) : ℝ :=
  sInf ((fun g : Fin x.1.m → ℝ =>
      x.1.shiftedCost g + ∑ v : Fin x.1.n, p v * (x.1.val (x.1.demand v) - x.1.graph.inflow g v)) ''
    {g : Fin x.1.m → ℝ | ∀ e, x.1.val (x.1.lower e) ≤ g e ∧ g e ≤ x.1.val (x.1.upper e)})

/-- Dual-certifying acceptance predicate for `MinCostInput`: returns both a feasible flow
`y.flow` and vertex potentials `y.price` satisfying
`shiftedCost y.flow ≤ (1 + ε) * minCostDual x y.price + δ`. -/
def MinCostInput.acceptsDual (x : MinCostInput) (y : Output) : Prop :=
  0 < y.2.1 ∧ y.2.2.1.length = x.1.m ∧ y.2.2.2.length = x.1.n ∧
    x.1.toNetData.Feasible y.flow ∧
    x.1.shiftedCost y.flow ≤ (1 + x.1.ε) * minCostDual x y.price + x.1.δ

end Formalgo.Algorithms.BlockConvexFlow.Word

namespace BlockFlow.Word.Applications.Direct

open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow BlockFlow.Ipm BlockFlow.Word BlockFlow.Word.Eval BlockFlow.Word.Program

/-! ## 1. `SqOverLinInput` dual exports and `tSquareOverLinearDual` -/

theorem sqCoreInstance_dual_eq (A : ℕ) (x : SqOverLinInput) (p : Fin x.1.n → ℝ) :
    Certificate.dual (sqCoreInstance A x).inst p = sqOverLinDual x p := rfl

theorem sqOverLin_acceptsDual_of_core (A : ℕ) (x : SqOverLinInput) (y : Output)
    (hy : AcceptsDual (sqCoreInstance A x).inst (sqCoreInstance A x).net.ε
      (sqCoreInstance A x).net.δ y) :
    SqOverLinInput.acceptsDual x y :=
  hy

/-- `CoreProvider` + `AcceptsDual` bridge for `SqOverLinInput`. -/
theorem sqOverLinProvider_dual :
    ∃ (P : CoreProvider SqOverLinInput CircuitStore),
      ∀ x y, AcceptsDual (P.core x).inst (P.core x).net.ε (P.core x).net.δ y →
        SqOverLinInput.acceptsDual x y := by
  obtain ⟨A, P, hcore⟩ := sqProvider_exists
  refine ⟨P, fun x y hy => ?_⟩
  rw [hcore] at hy
  exact sqOverLin_acceptsDual_of_core A x y hy

/-- Compiled word-RAM witness for `SqOverLinInput.acceptsDual`. -/
theorem sqOverLinDualWitness (a : ℕ) :
    Nonempty (Witness SqOverLinInput SqOverLinInput.acceptsDual a) := by
  obtain ⟨P, hacc⟩ := sqOverLinProvider_dual
  exact coreWitness P hacc a

/-- **T-sq-over-lin-dual:** `(1 + ε) · sqOverLinDual x y.price + δ` square-over-linear flow
returning certifying dual vertex potentials `y.price`. -/
theorem tSquareOverLinearDual (a : ℕ) :
    SolvesNearLinear SqOverLinInput SqOverLinInput.acceptsDual a :=
  let ⟨w⟩ := sqOverLinDualWitness a
  w.solves

/-! ## 2. QOL Lagrangian dual and box-non-binding corollaries (Corollary 4.15, eq. (7)) -/

private theorem netData_priceTerm_bddBelow (d : NetData) (p : Fin d.n → ℝ)
    {g : Fin d.m → ℝ} (hg : ∀ e, d.val (d.lower e) ≤ g e ∧ g e ≤ d.val (d.upper e)) :
    -(∑ v : Fin d.n, |p v| * (|d.val (d.demand v)| +
        2 * ∑ e : Fin d.m, (|d.val (d.lower e)| + |d.val (d.upper e)|))) ≤
      ∑ v : Fin d.n, p v * (d.val (d.demand v) - d.graph.inflow g v) := by
  let M : ℝ := ∑ e : Fin d.m, (|d.val (d.lower e)| + |d.val (d.upper e)|)
  have hgabs : ∀ e, |g e| ≤ |d.val (d.lower e)| + |d.val (d.upper e)| := fun e => by
    have hl := (hg e).1
    have hu := (hg e).2
    rw [abs_le]
    constructor <;>
      linarith [neg_abs_le (d.val (d.lower e)), le_abs_self (d.val (d.upper e)),
        abs_nonneg (d.val (d.lower e)), abs_nonneg (d.val (d.upper e))]
  have hinflow_abs : ∀ v : Fin d.n, |d.graph.inflow g v| ≤ 2 * M := fun v => by
    calc |d.graph.inflow g v|
        = |∑ e, ((if d.graph.head e = v then g e else 0) -
            (if d.graph.tail e = v then g e else 0))| := rfl
      _ ≤ ∑ e, |(if d.graph.head e = v then g e else 0) -
            (if d.graph.tail e = v then g e else 0)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e, (|d.val (d.lower e)| + |d.val (d.upper e)|) * 2 := by
          refine Finset.sum_le_sum fun e _ => ?_
          have h1 : |(if d.graph.head e = v then g e else 0)| ≤ |g e| := by
            by_cases h : d.graph.head e = v <;> simp [h]
          have h2 : |(if d.graph.tail e = v then g e else 0)| ≤ |g e| := by
            by_cases h : d.graph.tail e = v <;> simp [h]
          have hsub := abs_sub (if d.graph.head e = v then g e else 0)
            (if d.graph.tail e = v then g e else 0)
          linarith [hgabs e]
      _ = 2 * M := by rw [← Finset.sum_mul]; dsimp only [M]; ring
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have h1 : |d.val (d.demand v) - d.graph.inflow g v| ≤ |d.val (d.demand v)| + 2 * M :=
    (abs_sub _ _).trans (by linarith [hinflow_abs v])
  have h2 : |p v * (d.val (d.demand v) - d.graph.inflow g v)| ≤
      |p v| * (|d.val (d.demand v)| + 2 * M) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg (p v))
  linarith [neg_abs_le (p v * (d.val (d.demand v) - d.graph.inflow g v))]

theorem sqOverLinData_load_nonneg (x : SqOverLinInput) {g : Fin x.1.m → ℝ}
    (hg : ∀ e, x.1.val (x.1.lower e) ≤ g e) (j : Fin x.1.J) :
    0 ≤ x.1.load g j := by
  unfold SqOverLinData.load
  refine Finset.sum_nonneg fun e _ => ?_
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) x.2.net.U_pos.le) (sub_nonneg.mpr (hg e))

theorem sqOverLinData_energy_nonneg (x : SqOverLinInput) {g : Fin x.1.m → ℝ}
    (hg : ∀ e, x.1.val (x.1.lower e) ≤ g e) :
    0 ≤ x.1.energy g := by
  unfold SqOverLinData.energy
  refine Finset.sum_nonneg fun B _ => ?_
  have hden : 0 < x.1.load g (x.1.denGroup B) + (x.1.offset B : ℝ) / x.1.U := by
    have hl := sqOverLinData_load_nonneg x hg (x.1.denGroup B)
    have hoff : (0 : ℝ) < (x.1.offset B : ℝ) / x.1.U :=
      div_pos (by exact_mod_cast x.2.offset_pos B) x.2.net.U_pos
    linarith
  exact div_nonneg (sq_nonneg _) hden.le

theorem sqOverLinDual_bddBelow (x : SqOverLinInput) (p : Fin x.1.n → ℝ) :
    BddBelow ((fun g : Fin x.1.m → ℝ =>
        x.1.energy g + ∑ v : Fin x.1.n, p v * (x.1.val (x.1.demand v) - x.1.graph.inflow g v)) ''
      {g : Fin x.1.m → ℝ | ∀ e, x.1.val (x.1.lower e) ≤ g e ∧ g e ≤ x.1.val (x.1.upper e)}) := by
  refine ⟨-(∑ v : Fin x.1.n, |p v| * (|x.1.val (x.1.demand v)| +
      2 * ∑ e : Fin x.1.m, (|x.1.val (x.1.lower e)| + |x.1.val (x.1.upper e)|))), ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  have he := sqOverLinData_energy_nonneg x (fun e => (hg e).1)
  have hp := netData_priceTerm_bddBelow x.1.toNetData p hg
  linarith

/-- Evaluating the Lagrangian at any box-feasible flow `g` upper-bounds `sqOverLinDual x p`. -/
theorem sqOverLinDual_le_eval (x : SqOverLinInput) (p : Fin x.1.n → ℝ)
    (g : Fin x.1.m → ℝ)
    (hg : ∀ e, x.1.val (x.1.lower e) ≤ g e ∧ g e ≤ x.1.val (x.1.upper e)) :
    sqOverLinDual x p ≤
      x.1.energy g + ∑ v : Fin x.1.n, p v * (x.1.val (x.1.demand v) - x.1.graph.inflow g v) :=
  csInf_le (sqOverLinDual_bddBelow x p) ⟨g, hg, rfl⟩

/-- Any output accepted by `SqOverLinInput.acceptsDual` has dual value at least `-1`
(since `energy y.flow ≥ 0`, `ε ≥ 0`, and `δ ≤ 1`). -/
theorem sqOverLinDual_ge_neg_one_of_acceptsDual (x : SqOverLinInput) (y : Output)
    (hy : SqOverLinInput.acceptsDual x y) :
    -1 ≤ sqOverLinDual x y.price := by
  have he_nn : 0 ≤ x.1.energy y.flow := sqOverLinData_energy_nonneg x (fun e => (hy.2.2.2.1.1 e).1)
  have hε_nn : 0 ≤ x.1.ε := div_nonneg (Nat.cast_nonneg _) x.2.net.U_pos.le
  have hδ_le : x.1.δ ≤ 1 := (div_le_one x.2.net.U_pos).mpr (by exact_mod_cast x.2.net.delta_le)
  have h1 : 0 ≤ (1 + x.1.ε) * sqOverLinDual x y.price + x.1.δ := he_nn.trans hy.2.2.2.2
  have h1pe_pos : 0 < 1 + x.1.ε := by linarith
  by_contra hlt
  push Not at hlt
  have hmul : (1 + x.1.ε) * sqOverLinDual x y.price < (1 + x.1.ε) * (-1) :=
    mul_lt_mul_of_pos_left hlt h1pe_pos
  linarith

/-- **QOL Lagrangian inequality (eq. (7) of Corollary 4.15):**
For a `SqOverLinInput` where each block `B` has a unique numerator arc `numEdge B` (with
`lower = 0`, disjoint from all denominator groups) and `gDen` is a box-feasible circulation on
the remaining (denominator) arcs, evaluating `sqOverLinDual x p` at any numerator flow
`fNum B ∈ [0, upper (numEdge B) / U]` yields
`sqOverLinDual x p ≤ ∑ v, p v * b v + ∑ B, ((a B * fNum B)^2 / D B - (p(head e_B) - p(tail e_B)) * fNum B)`. -/
theorem sqOverLinDual_qol_le_eval (x : SqOverLinInput) (p : Fin x.1.n → ℝ)
    (numEdge : Fin x.1.K → Fin x.1.m)
    (hnum_inj : Function.Injective numEdge)
    (hnum_grp : ∀ B, x.1.group (numEdge B) = x.1.numGroup B ∧
      ∀ e, x.1.group e = x.1.numGroup B → e = numEdge B)
    (hnum_low : ∀ B, x.1.lower (numEdge B) = 0)
    (hdisj : ∀ B₁ B₂ : Fin x.1.K, x.1.group (numEdge B₁) ≠ x.1.denGroup B₂)
    (gDen : Fin x.1.m → ℝ)
    (hden_bounds : ∀ e, (∀ B, e ≠ numEdge B) →
      x.1.val (x.1.lower e) ≤ gDen e ∧ gDen e ≤ x.1.val (x.1.upper e))
    (hden_circ : ∀ v, x.1.graph.inflow (fun e => if ∃ B, e = numEdge B then 0 else gDen e) v = 0)
    (fNum : Fin x.1.K → ℝ)
    (hfNum : ∀ B, 0 ≤ fNum B ∧ fNum B ≤ x.1.val (x.1.upper (numEdge B))) :
    let a : Fin x.1.K → ℝ := fun B => (x.1.coeff (numEdge B) : ℝ) / x.1.U
    let D : Fin x.1.K → ℝ := fun B => x.1.load gDen (x.1.denGroup B) + (x.1.offset B : ℝ) / x.1.U
    sqOverLinDual x p ≤
      (∑ v : Fin x.1.n, p v * x.1.val (x.1.demand v)) +
        ∑ B : Fin x.1.K,
          ((a B * fNum B) ^ 2 / D B -
            (p (x.1.head (numEdge B)) - p (x.1.tail (numEdge B))) * fNum B) := by
  intro a D
  let g_num : Fin x.1.m → ℝ := fun e => if h : ∃ B, e = numEdge B then fNum h.choose else 0
  let g_den : Fin x.1.m → ℝ := fun e => if ∃ B, e = numEdge B then 0 else gDen e
  let g : Fin x.1.m → ℝ := g_num + g_den
  have hg_num (B : Fin x.1.K) : g (numEdge B) = fNum B := by
    have hex : ∃ B', numEdge B = numEdge B' := ⟨B, rfl⟩
    simp only [g, Pi.add_apply, g_num, g_den, dif_pos hex, if_pos hex, add_zero]
    congr 1
    exact hnum_inj hex.choose_spec.symm
  have hg_den {e : Fin x.1.m} (he : ∀ B, e ≠ numEdge B) : g e = gDen e := by
    have hnex : ¬ ∃ B, e = numEdge B := by rintro ⟨B, hB⟩; exact he B hB
    simp only [g, Pi.add_apply, g_num, g_den, dif_neg hnex, if_neg hnex, zero_add]
  have hg_bounds : ∀ e, x.1.val (x.1.lower e) ≤ g e ∧ g e ≤ x.1.val (x.1.upper e) := by
    intro e
    by_cases hex : ∃ B, e = numEdge B
    · obtain ⟨B, rfl⟩ := hex
      have hlow : x.1.val (x.1.lower (numEdge B)) = 0 := by
        rw [hnum_low B]; unfold NetData.val; simp
      rw [hg_num B, hlow]
      exact hfNum B
    · have hnot : ∀ B, e ≠ numEdge B := fun B hB => hex ⟨B, hB⟩
      rw [hg_den hnot]
      exact hden_bounds e hnot
  have hload_num (B : Fin x.1.K) : x.1.load g (x.1.numGroup B) = a B * fNum B := by
    unfold SqOverLinData.load
    rw [Finset.sum_filter, Finset.sum_eq_single (numEdge B)]
    · rw [if_pos (hnum_grp B).1, hg_num B, hnum_low B]
      unfold NetData.val
      simp [a]
    · intro e _ hne
      rw [if_neg]
      intro hEq
      exact hne ((hnum_grp B).2 e hEq)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hload_den (B : Fin x.1.K) : x.1.load g (x.1.denGroup B) = x.1.load gDen (x.1.denGroup B) := by
    unfold SqOverLinData.load
    refine Finset.sum_congr rfl fun e he => ?_
    have hge : x.1.group e = x.1.denGroup B := (Finset.mem_filter.mp he).2
    have hnot : ∀ B', e ≠ numEdge B' := fun B' hEq => hdisj B' B (hEq ▸ hge)
    rw [hg_den hnot]
  have henergy : x.1.energy g = ∑ B : Fin x.1.K, (a B * fNum B) ^ 2 / D B := by
    unfold SqOverLinData.energy
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [hload_num B, hload_den B]
  have hinflow_eq : ∑ v : Fin x.1.n, p v * x.1.graph.inflow g v =
      ∑ B : Fin x.1.K, (p (x.1.head (numEdge B)) - p (x.1.tail (numEdge B))) * fNum B := by
    have hin : ∀ v, x.1.graph.inflow g v = x.1.graph.inflow g_num v := fun v => by
      dsimp only [g]
      rw [x.1.graph.inflow_add, hden_circ v, add_zero]
    simp_rw [hin]
    rw [x.1.graph.sum_mul_inflow]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image numEdge))]
    · rw [Finset.sum_image (fun B₁ _ B₂ _ h => hnum_inj h)]
      refine Finset.sum_congr rfl fun B _ => ?_
      have hex : ∃ B', numEdge B = numEdge B' := ⟨B, rfl⟩
      have hgn : g_num (numEdge B) = fNum B := by
        dsimp only [g_num]
        rw [dif_pos hex]
        congr 1
        exact hnum_inj hex.choose_spec.symm
      rw [hgn]
      rfl
    · intro e _ hnot
      have hnex : ¬ ∃ B, e = numEdge B := by
        rintro ⟨B, rfl⟩
        exact hnot (Finset.mem_image.mpr ⟨B, Finset.mem_univ B, rfl⟩)
      simp [g_num, dif_neg hnex]
  have hev := sqOverLinDual_le_eval x p g hg_bounds
  have hprice : ∑ v : Fin x.1.n, p v * (x.1.val (x.1.demand v) - x.1.graph.inflow g v) =
      (∑ v : Fin x.1.n, p v * x.1.val (x.1.demand v)) -
        ∑ B : Fin x.1.K, (p (x.1.head (numEdge B)) - p (x.1.tail (numEdge B))) * fNum B := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, hinflow_eq]
  rw [henergy, hprice] at hev
  rw [Finset.sum_sub_distrib]
  linarith

/-- Closed-form QOL dual upper bound when the unconstrained optimal numerator flow
`fNum B = (D B / (2 * a B ^ 2)) * max 0 (p(head e_B) - p(tail e_B))` lies within `[0, M B]`. -/
theorem sqOverLinDual_qol_closed_form (x : SqOverLinInput) (p : Fin x.1.n → ℝ)
    (numEdge : Fin x.1.K → Fin x.1.m)
    (hnum_inj : Function.Injective numEdge)
    (hnum_grp : ∀ B, x.1.group (numEdge B) = x.1.numGroup B ∧
      ∀ e, x.1.group e = x.1.numGroup B → e = numEdge B)
    (hnum_low : ∀ B, x.1.lower (numEdge B) = 0)
    (hdisj : ∀ B₁ B₂ : Fin x.1.K, x.1.group (numEdge B₁) ≠ x.1.denGroup B₂)
    (gDen : Fin x.1.m → ℝ)
    (hden_bounds : ∀ e, (∀ B, e ≠ numEdge B) →
      x.1.val (x.1.lower e) ≤ gDen e ∧ gDen e ≤ x.1.val (x.1.upper e))
    (hden_circ : ∀ v, x.1.graph.inflow (fun e => if ∃ B, e = numEdge B then 0 else gDen e) v = 0)
    (hbox_ok : ∀ B : Fin x.1.K,
      let a : ℝ := (x.1.coeff (numEdge B) : ℝ) / x.1.U
      let D : ℝ := x.1.load gDen (x.1.denGroup B) + (x.1.offset B : ℝ) / x.1.U
      (D / (2 * a ^ 2)) * max 0 (p (x.1.head (numEdge B)) - p (x.1.tail (numEdge B))) ≤
        x.1.val (x.1.upper (numEdge B))) :
    let a : Fin x.1.K → ℝ := fun B => (x.1.coeff (numEdge B) : ℝ) / x.1.U
    let D : Fin x.1.K → ℝ := fun B => x.1.load gDen (x.1.denGroup B) + (x.1.offset B : ℝ) / x.1.U
    sqOverLinDual x p ≤
      (∑ v : Fin x.1.n, p v * x.1.val (x.1.demand v)) -
        ∑ B : Fin x.1.K,
          (D B / (4 * (a B) ^ 2)) *
            (max 0 (p (x.1.head (numEdge B)) - p (x.1.tail (numEdge B)))) ^ 2 := by
  intro a D
  have ha_pos : ∀ B, 0 < a B := fun B =>
    div_pos (by exact_mod_cast x.2.coeff_pos (numEdge B)) x.2.net.U_pos
  have hD_pos : ∀ B, 0 < D B := fun B => by
    have hload_nn : 0 ≤ x.1.load gDen (x.1.denGroup B) := by
      unfold SqOverLinData.load
      refine Finset.sum_nonneg fun e he => ?_
      have hge : x.1.group e = x.1.denGroup B := (Finset.mem_filter.mp he).2
      have hnot : ∀ B', e ≠ numEdge B' := fun B' hEq => hdisj B' B (hEq ▸ hge)
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) x.2.net.U_pos.le)
        (sub_nonneg.mpr (hden_bounds e hnot).1)
    have hoff : (0 : ℝ) < (x.1.offset B : ℝ) / x.1.U :=
      div_pos (by exact_mod_cast x.2.offset_pos B) x.2.net.U_pos
    linarith
  let Δ : Fin x.1.K → ℝ := fun B => p (x.1.head (numEdge B)) - p (x.1.tail (numEdge B))
  let fNum : Fin x.1.K → ℝ := fun B => (D B / (2 * (a B) ^ 2)) * max 0 (Δ B)
  have hfNum : ∀ B, 0 ≤ fNum B ∧ fNum B ≤ x.1.val (x.1.upper (numEdge B)) := fun B =>
    ⟨mul_nonneg (div_nonneg (hD_pos B).le (by positivity)) (le_max_left 0 _), hbox_ok B⟩
  have hle := sqOverLinDual_qol_le_eval x p numEdge hnum_inj hnum_grp hnum_low hdisj
    gDen hden_bounds hden_circ fNum hfNum
  have hterm : ∀ B : Fin x.1.K,
      (a B * fNum B) ^ 2 / D B - Δ B * fNum B =
        -((D B / (4 * (a B) ^ 2)) * (max 0 (Δ B)) ^ 2) := fun B => by
    have ha0 : a B ≠ 0 := (ha_pos B).ne'
    have hD0 : D B ≠ 0 := (hD_pos B).ne'
    dsimp only [fNum]
    by_cases hΔ : 0 ≤ Δ B
    · rw [max_eq_right hΔ]
      field_simp [ha0, hD0]
      ring
    · rw [max_eq_left (le_of_not_ge hΔ)]
      ring
  have hsum : (∑ B : Fin x.1.K, ((a B * fNum B) ^ 2 / D B - Δ B * fNum B)) =
      -(∑ B : Fin x.1.K, (D B / (4 * (a B) ^ 2)) * (max 0 (Δ B)) ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun B _ => hterm B
  dsimp only [Δ] at hsum
  linarith

/-- **Box-non-binding QOL dual corollary (Corollary 4.15 of `convex_flows_and_directed_spectral_cuts`):**
Whenever `sqOverLinDual x p ≥ -C_lb` (e.g. `C_lb = 1` from `SqOverLinInput.acceptsDual`) and
there is a feasible numerator routing `fstar` with `0 ≤ fstar B ≤ M B / 4` and total energy `K_0`
such that `2 * (K_0 + C_lb) * D B ≤ (a B) ^ 2 * (M B) ^ 2` for every block `B`, the box upper
bounds `M B` never bind at the dual minimizer and `sqOverLinDual x p` satisfies the exact
closed-form QOL dual upper bound. -/
theorem sqOverLinDual_qol_box_nonbinding (x : SqOverLinInput) (p : Fin x.1.n → ℝ)
    (numEdge : Fin x.1.K → Fin x.1.m)
    (hnum_inj : Function.Injective numEdge)
    (hnum_grp : ∀ B, x.1.group (numEdge B) = x.1.numGroup B ∧
      ∀ e, x.1.group e = x.1.numGroup B → e = numEdge B)
    (hnum_low : ∀ B, x.1.lower (numEdge B) = 0)
    (hdisj : ∀ B₁ B₂ : Fin x.1.K, x.1.group (numEdge B₁) ≠ x.1.denGroup B₂)
    (gDen : Fin x.1.m → ℝ)
    (hden_bounds : ∀ e, (∀ B, e ≠ numEdge B) →
      x.1.val (x.1.lower e) ≤ gDen e ∧ gDen e ≤ x.1.val (x.1.upper e))
    (hden_circ : ∀ v, x.1.graph.inflow (fun e => if ∃ B, e = numEdge B then 0 else gDen e) v = 0)
    (C_lb : ℝ) (hdual_lb : -C_lb ≤ sqOverLinDual x p)
    (fstar : Fin x.1.K → ℝ)
    (hfstar_bal : ∀ v,
      x.1.graph.inflow (fun e => if h : ∃ B, e = numEdge B then fstar h.choose else 0) v =
        x.1.val (x.1.demand v))
    (hfstar_bounds : ∀ B, 0 ≤ fstar B ∧ fstar B ≤ x.1.val (x.1.upper (numEdge B)) / 4)
    (hM_large : ∀ B : Fin x.1.K,
      let a : Fin x.1.K → ℝ := fun B' => (x.1.coeff (numEdge B') : ℝ) / x.1.U
      let D : Fin x.1.K → ℝ := fun B' => x.1.load gDen (x.1.denGroup B') + (x.1.offset B' : ℝ) / x.1.U
      let K_0 : ℝ := ∑ B' : Fin x.1.K, (a B' * fstar B') ^ 2 / D B'
      2 * (K_0 + C_lb) * D B ≤ (a B) ^ 2 * (x.1.val (x.1.upper (numEdge B))) ^ 2) :
    let a : Fin x.1.K → ℝ := fun B => (x.1.coeff (numEdge B) : ℝ) / x.1.U
    let D : Fin x.1.K → ℝ := fun B => x.1.load gDen (x.1.denGroup B) + (x.1.offset B : ℝ) / x.1.U
    sqOverLinDual x p ≤
      (∑ v : Fin x.1.n, p v * x.1.val (x.1.demand v)) -
        ∑ B : Fin x.1.K,
          (D B / (4 * (a B) ^ 2)) *
            (max 0 (p (x.1.head (numEdge B)) - p (x.1.tail (numEdge B)))) ^ 2 := by
  intro a D
  let M : Fin x.1.K → ℝ := fun B => x.1.val (x.1.upper (numEdge B))
  let Δ : Fin x.1.K → ℝ := fun B => p (x.1.head (numEdge B)) - p (x.1.tail (numEdge B))
  let K_0 : ℝ := ∑ B' : Fin x.1.K, (a B' * fstar B') ^ 2 / D B'
  have ha_pos : ∀ B, 0 < a B := fun B =>
    div_pos (by exact_mod_cast x.2.coeff_pos (numEdge B)) x.2.net.U_pos
  have hD_pos : ∀ B, 0 < D B := fun B => by
    have hload_nn : 0 ≤ x.1.load gDen (x.1.denGroup B) := by
      unfold SqOverLinData.load
      refine Finset.sum_nonneg fun e he => ?_
      have hge : x.1.group e = x.1.denGroup B := (Finset.mem_filter.mp he).2
      have hnot : ∀ B', e ≠ numEdge B' := fun B' hEq => hdisj B' B (hEq ▸ hge)
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) x.2.net.U_pos.le)
        (sub_nonneg.mpr (hden_bounds e hnot).1)
    have hoff : (0 : ℝ) < (x.1.offset B : ℝ) / x.1.U :=
      div_pos (by exact_mod_cast x.2.offset_pos B) x.2.net.U_pos
    linarith
  have hM_pos : ∀ B, 0 < M B := fun B => by
    have hint := x.2.net.interior (numEdge B)
    have hlow := hnum_low B
    have hu : (0 : ℤ) < x.1.upper (numEdge B) := by omega
    exact div_pos (by exact_mod_cast hu) x.2.net.U_pos
  -- Express `∑ v, p v * b v = ∑ B, Δ B * fstar B` via `fstar` balance
  have hpb_eq : (∑ v : Fin x.1.n, p v * x.1.val (x.1.demand v)) =
      ∑ B : Fin x.1.K, Δ B * fstar B := by
    let g_star : Fin x.1.m → ℝ :=
      fun e => if h : ∃ B, e = numEdge B then fstar h.choose else 0
    have h1 : (∑ v : Fin x.1.n, p v * x.1.val (x.1.demand v)) =
        ∑ v : Fin x.1.n, p v * x.1.graph.inflow g_star v :=
      Finset.sum_congr rfl fun v _ => by rw [hfstar_bal v]
    rw [h1, x.1.graph.sum_mul_inflow]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image numEdge))]
    · rw [Finset.sum_image (fun B₁ _ B₂ _ h => hnum_inj h)]
      refine Finset.sum_congr rfl fun B _ => ?_
      have hex : ∃ B', numEdge B = numEdge B' := ⟨B, rfl⟩
      have hgs : g_star (numEdge B) = fstar B := by
        dsimp only [g_star]
        rw [dif_pos hex]
        congr 1
        exact hnum_inj hex.choose_spec.symm
      rw [hgs]
      rfl
    · intro e _ hnot
      have hnex : ¬ ∃ B, e = numEdge B := by
        rintro ⟨B, rfl⟩
        exact hnot (Finset.mem_image.mpr ⟨B, Finset.mem_univ B, rfl⟩)
      simp [g_star, dif_neg hnex]
  -- Prove the box upper bound never binds at any block `B₀`
  refine sqOverLinDual_qol_closed_form x p numEdge hnum_inj hnum_grp hnum_low hdisj
    gDen hden_bounds hden_circ (fun B₀ => ?_)
  by_contra hgt
  change ¬ ((D B₀ / (2 * (a B₀) ^ 2)) * max 0 (Δ B₀) ≤ M B₀) at hgt
  push Not at hgt
  have hΔ_pos : 0 < Δ B₀ := by
    by_contra hle
    have hmax : max 0 (Δ B₀) = 0 := max_eq_left (not_lt.mp hle)
    rw [hmax, mul_zero] at hgt
    linarith [hM_pos B₀]
  rw [max_eq_right hΔ_pos.le] at hgt
  have ha0_pos : 0 < a B₀ := ha_pos B₀
  have hM0_pos : 0 < M B₀ := hM_pos B₀
  have h2a2_pos : 0 < 2 * (a B₀) ^ 2 := by positivity
  have hD0_pos : 0 < D B₀ := hD_pos B₀
  have hΔ_gt : 2 * (a B₀) ^ 2 * M B₀ / D B₀ < Δ B₀ := by
    rw [div_lt_iff₀ hD0_pos]
    have h1 : M B₀ * (2 * (a B₀) ^ 2) < D B₀ * Δ B₀ := by
      have := mul_lt_mul_of_pos_left hgt h2a2_pos
      have hcancel : (2 * (a B₀) ^ 2) * (D B₀ / (2 * (a B₀) ^ 2) * Δ B₀) = D B₀ * Δ B₀ := by
        field_simp [ha0_pos.ne']
      linarith
    linarith
  -- Substitute `fNum B := if B = B₀ then M B₀ else fstar B` into eq. (7)
  let fNum : Fin x.1.K → ℝ := fun B => if B = B₀ then M B₀ else fstar B
  have hfNum_bounds : ∀ B, 0 ≤ fNum B ∧ fNum B ≤ M B := fun B => by
    dsimp only [fNum]
    split_ifs with hB
    · subst hB; exact ⟨(hM_pos B).le, le_rfl⟩
    · have hfb := hfstar_bounds B
      exact ⟨hfb.1, hfb.2.trans (by linarith [hM_pos B])⟩
  have hle := sqOverLinDual_qol_le_eval x p numEdge hnum_inj hnum_grp hnum_low hdisj
    gDen hden_bounds hden_circ fNum hfNum_bounds
  rw [hpb_eq] at hle
  change sqOverLinDual x p ≤ (∑ B : Fin x.1.K, Δ B * fstar B) +
      ∑ B : Fin x.1.K, ((a B * fNum B) ^ 2 / D B - Δ B * fNum B) at hle
  have hrew : (∑ B : Fin x.1.K, Δ B * fstar B) +
      ∑ B : Fin x.1.K, ((a B * fNum B) ^ 2 / D B - Δ B * fNum B) =
      (∑ B ∈ Finset.univ.erase B₀, (a B * fstar B) ^ 2 / D B) +
        ((a B₀ * M B₀) ^ 2 / D B₀ - Δ B₀ * (M B₀ - fstar B₀)) := by
    rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ B₀)]
    have hrest : ∑ B ∈ Finset.univ.erase B₀,
        (Δ B * fstar B + ((a B * fNum B) ^ 2 / D B - Δ B * fNum B)) =
        ∑ B ∈ Finset.univ.erase B₀, (a B * fstar B) ^ 2 / D B := by
      refine Finset.sum_congr rfl fun B hB => ?_
      have hne : B ≠ B₀ := (Finset.mem_erase.mp hB).1
      simp only [fNum, if_neg hne]
      ring
    rw [hrest]
    simp only [fNum, if_pos rfl]
    ring
  rw [hrew] at hle
  have herase_le : ∑ B ∈ Finset.univ.erase B₀, (a B * fstar B) ^ 2 / D B ≤ K_0 := by
    dsimp only [K_0]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ B₀)]
    have hnn : 0 ≤ (a B₀ * fstar B₀) ^ 2 / D B₀ := div_nonneg (sq_nonneg _) hD0_pos.le
    linarith
  have hgap_pos : 0 < M B₀ - fstar B₀ := by linarith [(hfstar_bounds B₀).2, hM_pos B₀]
  have hgap_ge : (3 / 4 : ℝ) * M B₀ ≤ M B₀ - fstar B₀ := by linarith [(hfstar_bounds B₀).2]
  have hmul1 : (2 * (a B₀) ^ 2 * M B₀ / D B₀) * (M B₀ - fstar B₀) < Δ B₀ * (M B₀ - fstar B₀) :=
    mul_lt_mul_of_pos_right hΔ_gt hgap_pos
  have hmul2 : (3 / 2 : ℝ) * ((a B₀) ^ 2 * (M B₀) ^ 2 / D B₀) ≤
      (2 * (a B₀) ^ 2 * M B₀ / D B₀) * (M B₀ - fstar B₀) := by
    have h1 : (2 * (a B₀) ^ 2 * M B₀ / D B₀) * ((3 / 4 : ℝ) * M B₀) ≤
        (2 * (a B₀) ^ 2 * M B₀ / D B₀) * (M B₀ - fstar B₀) :=
      mul_le_mul_of_nonneg_left hgap_ge (by positivity)
    have h2 : (2 * (a B₀) ^ 2 * M B₀ / D B₀) * ((3 / 4 : ℝ) * M B₀) =
        (3 / 2 : ℝ) * ((a B₀) ^ 2 * (M B₀) ^ 2 / D B₀) := by
      field_simp [hD0_pos.ne']
      ring
    linarith
  have hsq_eq : (a B₀ * M B₀) ^ 2 / D B₀ = (a B₀) ^ 2 * (M B₀) ^ 2 / D B₀ := by ring
  have hlarge : K_0 + C_lb ≤ (1 / 2 : ℝ) * ((a B₀) ^ 2 * (M B₀) ^ 2 / D B₀) := by
    have hM0 : 2 * (K_0 + C_lb) * D B₀ ≤ (a B₀) ^ 2 * (M B₀) ^ 2 := hM_large B₀
    have hdiv : (K_0 + C_lb) * (2 * D B₀) ≤ (a B₀) ^ 2 * (M B₀) ^ 2 := by linarith
    have h1 := (le_div_iff₀ (by positivity : 0 < 2 * D B₀)).mpr hdiv
    have h2 : (a B₀) ^ 2 * (M B₀) ^ 2 / (2 * D B₀) =
        (1 / 2 : ℝ) * ((a B₀) ^ 2 * (M B₀) ^ 2 / D B₀) := by
      field_simp [hD0_pos.ne']
    linarith
  linarith

/-- Supply-convention form of `sqOverLinDual_qol_box_nonbinding` with `q := -p` and
supplies `s v := -x.1.val (x.1.demand v)`:
`sqOverLinDual x p ≤ ∑ v, q v * s v - ∑ B, (D B / (4 * a B ^ 2)) * max 0 (q(tail e_B) - q(head e_B)) ^ 2`. -/
theorem sqOverLinDual_qol_supply_form (x : SqOverLinInput) (p : Fin x.1.n → ℝ)
    (numEdge : Fin x.1.K → Fin x.1.m)
    (hnum_inj : Function.Injective numEdge)
    (hnum_grp : ∀ B, x.1.group (numEdge B) = x.1.numGroup B ∧
      ∀ e, x.1.group e = x.1.numGroup B → e = numEdge B)
    (hnum_low : ∀ B, x.1.lower (numEdge B) = 0)
    (hdisj : ∀ B₁ B₂ : Fin x.1.K, x.1.group (numEdge B₁) ≠ x.1.denGroup B₂)
    (gDen : Fin x.1.m → ℝ)
    (hden_bounds : ∀ e, (∀ B, e ≠ numEdge B) →
      x.1.val (x.1.lower e) ≤ gDen e ∧ gDen e ≤ x.1.val (x.1.upper e))
    (hden_circ : ∀ v, x.1.graph.inflow (fun e => if ∃ B, e = numEdge B then 0 else gDen e) v = 0)
    (C_lb : ℝ) (hdual_lb : -C_lb ≤ sqOverLinDual x p)
    (fstar : Fin x.1.K → ℝ)
    (hfstar_bal : ∀ v,
      x.1.graph.inflow (fun e => if h : ∃ B, e = numEdge B then fstar h.choose else 0) v =
        x.1.val (x.1.demand v))
    (hfstar_bounds : ∀ B, 0 ≤ fstar B ∧ fstar B ≤ x.1.val (x.1.upper (numEdge B)) / 4)
    (hM_large : ∀ B : Fin x.1.K,
      let a : Fin x.1.K → ℝ := fun B' => (x.1.coeff (numEdge B') : ℝ) / x.1.U
      let D : Fin x.1.K → ℝ := fun B' => x.1.load gDen (x.1.denGroup B') + (x.1.offset B' : ℝ) / x.1.U
      let K_0 : ℝ := ∑ B' : Fin x.1.K, (a B' * fstar B') ^ 2 / D B'
      2 * (K_0 + C_lb) * D B ≤ (a B) ^ 2 * (x.1.val (x.1.upper (numEdge B))) ^ 2) :
    let q : Fin x.1.n → ℝ := fun v => -p v
    let s : Fin x.1.n → ℝ := fun v => -x.1.val (x.1.demand v)
    let a : Fin x.1.K → ℝ := fun B => (x.1.coeff (numEdge B) : ℝ) / x.1.U
    let D : Fin x.1.K → ℝ := fun B => x.1.load gDen (x.1.denGroup B) + (x.1.offset B : ℝ) / x.1.U
    sqOverLinDual x p ≤
      (∑ v : Fin x.1.n, q v * s v) -
        ∑ B : Fin x.1.K,
          (D B / (4 * (a B) ^ 2)) *
            (max 0 (q (x.1.tail (numEdge B)) - q (x.1.head (numEdge B)))) ^ 2 := by
  have h := sqOverLinDual_qol_box_nonbinding x p numEdge hnum_inj hnum_grp hnum_low hdisj
    gDen hden_bounds hden_circ C_lb hdual_lb fstar hfstar_bal hfstar_bounds hM_large
  dsimp only at h ⊢
  have h1 : (∑ v : Fin x.1.n, (-p v) * (-x.1.val (x.1.demand v))) =
      ∑ v : Fin x.1.n, p v * x.1.val (x.1.demand v) :=
    Finset.sum_congr rfl fun v _ => by ring
  have h2 : ∀ B : Fin x.1.K,
      (-p (x.1.tail (numEdge B))) - (-p (x.1.head (numEdge B))) =
        p (x.1.head (numEdge B)) - p (x.1.tail (numEdge B)) := fun B => by ring
  rw [h1]
  simp_rw [h2]
  exact h

/-! ## 3. `MinCostInput` dual exports and `tMinCostDual` -/

theorem minCostPost_prices_length (raw : List ℕ) (y : Output) :
    (minCostPost (raw, y)).2.2.2.length = y.2.2.2.length := rfl

theorem minCostPost_price (raw : List ℕ) (y : Output) {n : ℕ} :
    (minCostPost (raw, y)).price (n := n) = y.price (n := n) := rfl

/-- Edge reversal (`minCostToEdge`) leaves `Certificate.dual` identically equal to
`minCostDual x p` with the SAME vertex potentials `p` (no sign flip). -/
theorem minCostToEdgeData_dual_eq (h11 : 1 ≤ 1) (h12 : 1 ≤ 2) (A : ℕ) (x : MinCostInput)
    (p : Fin x.1.n → ℝ) :
    Certificate.dual (edgeCoreInstance 1 h11 h12 A (minCostToEdge x)).inst p =
      minCostDual x p := by
  unfold Certificate.dual minCostDual
  congr 1
  ext r
  constructor
  · rintro ⟨g', hg', rfl⟩
    let g0 : Fin x.1.m → ℝ := g'
    refine ⟨minCostFlipFlow x.1 g0, ?_, ?_⟩
    · intro e
      have he := hg' e
      dsimp only [edgeCoreInstance, CoreInstance.inst, NetData.problem, minCostToEdge,
        minCostToEdgeData, minCostFlipFlow, NetData.val, g0] at he ⊢
      split_ifs at he ⊢ with hc
      · simp only [Int.cast_neg, neg_div] at he
        constructor <;> linarith
      · exact he
    · dsimp only
      have hobj := edgeCoreInstance_objective 1 h11 h12 A (minCostToEdge x) g'
      have hsh := minCostToEdgeData_shifted x.1 (minCostFlipFlow x.1 g0)
      rw [minCostFlipFlow_invol] at hsh
      have hinf := minCostToEdgeData_inflow x.1 (minCostFlipFlow x.1 g0)
      simp_rw [minCostFlipFlow_invol] at hinf
      rw [hobj]
      change x.1.shiftedCost (minCostFlipFlow x.1 g0) + _ =
        (minCostToEdgeData x.1).shifted 1 g0 + _
      rw [← hsh]
      congr 1
      unfold Certificate.priceTerm
      refine Finset.sum_congr rfl fun v _ => ?_
      change p v * (x.1.val (x.1.demand v) - x.1.graph.inflow (minCostFlipFlow x.1 g0) v) =
        p v * (x.1.val (x.1.demand v) -
          (minCostToEdgeData x.1).toNetData.graph.inflow g0 v)
      rw [← hinf v]
  · rintro ⟨g, hg, rfl⟩
    refine ⟨minCostFlipFlow x.1 g, ?_, ?_⟩
    · intro e
      have he := hg e
      dsimp only [Certificate.InBounds, edgeCoreInstance, CoreInstance.inst, NetData.problem,
        minCostToEdge, minCostToEdgeData, minCostFlipFlow, NetData.val] at he ⊢
      split_ifs with hc
      · simp only [Int.cast_neg, neg_div]
        constructor <;> linarith
      · exact he
    · dsimp only
      have hobj := edgeCoreInstance_objective 1 h11 h12 A (minCostToEdge x)
        (minCostFlipFlow x.1 g)
      rw [hobj]
      change (minCostToEdgeData x.1).shifted 1 (minCostFlipFlow x.1 g) +
          ∑ v : Fin x.1.n, p v * (x.1.val (x.1.demand v) -
            (minCostToEdgeData x.1).toNetData.graph.inflow (minCostFlipFlow x.1 g) v) = _
      rw [minCostToEdgeData_shifted]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [minCostToEdgeData_inflow]

theorem minCostPost_acceptsDual (h11 : 1 ≤ 1) (h12 : 1 ≤ 2) (A : ℕ) (x : MinCostInput)
    (y : Output)
    (hy : AcceptsDual (edgeCoreInstance 1 h11 h12 A (minCostToEdge x)).inst
      (edgeCoreInstance 1 h11 h12 A (minCostToEdge x)).net.ε
      (edgeCoreInstance 1 h11 h12 A (minCostToEdge x)).net.δ y) :
    MinCostInput.acceptsDual x
      (minCostPost (Formalgo.Code.encode (Value := ℕ) x.1.sections, y)) := by
  obtain ⟨hden, hfl_len, hpr_len, hfeas, hdual⟩ := hy
  change y.2.2.1.length = x.1.m at hfl_len
  change y.2.2.2.length = x.1.n at hpr_len
  have hflow := minCostPost_flow x.1 y hfl_len
  have hfeas' : x.1.toNetData.Feasible
      (minCostPost (Formalgo.Code.encode (Value := ℕ) x.1.sections, y)).flow := by
    rw [hflow, ← minCostToEdgeData_feasible x.1, minCostFlipFlow_invol]
    exact hfeas
  refine ⟨hden, by rw [minCostPost_flows_length, hfl_len], hpr_len, hfeas', ?_⟩
  rw [minCostPost_price]
  have hobj := edgeCoreInstance_objective 1 h11 h12 A (minCostToEdge x) y.flow
  have hdual_eq := minCostToEdgeData_dual_eq h11 h12 A x y.price
  have hdual' : (minCostToEdgeData x.1).shifted 1 y.flow ≤
      (1 + x.1.ε) * minCostDual x y.price + x.1.δ := by
    calc (minCostToEdgeData x.1).shifted 1 y.flow
        = (edgeCoreInstance 1 h11 h12 A (minCostToEdge x)).inst.objective y.flow := hobj.symm
      _ ≤ (1 + (edgeCoreInstance 1 h11 h12 A (minCostToEdge x)).net.ε) *
            Certificate.dual (edgeCoreInstance 1 h11 h12 A (minCostToEdge x)).inst y.price +
            (edgeCoreInstance 1 h11 h12 A (minCostToEdge x)).net.δ := hdual
      _ = (1 + x.1.ε) * minCostDual x y.price + x.1.δ :=
            congrArg (fun d => (1 + x.1.ε) * d + x.1.δ) hdual_eq
  have hshift := minCostToEdgeData_shifted x.1 (minCostFlipFlow x.1 y.flow)
  rw [minCostFlipFlow_invol] at hshift
  rw [hflow, ← hshift]
  exact hdual'

/-- `CoreProvider` + `minCostPostRegion` + `AcceptsDual` bridge for `MinCostInput`. -/
theorem minCostProvider_dual :
    ∃ (P : CoreProvider MinCostInput CircuitStore),
      ∀ x y, AcceptsDual (P.core x).inst (P.core x).net.ε (P.core x).net.δ y →
        MinCostInput.acceptsDual x
          (minCostPost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), y)) := by
  obtain ⟨A, P, hcore⟩ := minCostProvider_exists
  refine ⟨P, fun x y hy => ?_⟩
  rw [hcore x] at hy
  exact minCostPost_acceptsDual _ _ A x y hy

/-- Compiled word-RAM witness for `MinCostInput.acceptsDual`. -/
theorem minCostDualWitness (a : ℕ) :
    Nonempty (Witness MinCostInput MinCostInput.acceptsDual a) := by
  obtain ⟨P, hacc⟩ := minCostProvider_dual
  refine coreWitnessPost P minCostPostRegion 6 1
    minCostPost_flag
    (fun x y => by
      have hc := minCostPostRegion_cost (Formalgo.Code.encode (Value := ℕ) x.1.sections) y
      have hlog : 1 ≤ logScale x := by unfold logScale; omega
      change minCostPostRegion.plan.cost (Formalgo.Code.encode (Value := ℕ) x.1.sections, y) ≤ _
      rw [hc, pow_one]
      have h1 : 6 * y.2.2.1.length + 6 ≤
          6 * (PublicInput.size x + y.2.2.1.length + y.2.2.2.length + 1) := by omega
      exact h1.trans (Nat.le_mul_of_pos_right _ hlog))
    (fun x y => by
      change inputMetric (minCostPost (Formalgo.Code.encode (Value := ℕ) x.1.sections, y)) ≤ _
      rw [minCostPost_inputMetric_eq, pow_one]
      omega)
    hacc a

/-- **T-mincost-dual:** `(1 + ε) · minCostDual x y.price + δ` minimum-cost flow with signed
edge costs returning certifying dual vertex potentials `y.price`. -/
theorem tMinCostDual (a : ℕ) :
    SolvesNearLinear MinCostInput MinCostInput.acceptsDual a :=
  let ⟨w⟩ := minCostDualWitness a
  w.solves

/-! ## 4. Closed-form circulation dual & Lemma 4.8 gap corollary for `MinCostInput` -/

/-- Constant shift between `shiftedCost g` and raw linear cost `∑ e, (cost e / U) * g e`
when `lower e = 0` on all edges. -/
noncomputable def minCostShiftConst (d : MinCostData) : ℝ :=
  ∑ e : Fin d.m,
    if 0 ≤ d.cost e then 0 else ((-d.cost e : ℤ) : ℝ) / d.U * d.val (d.upper e)

theorem minCostData_shiftedCost_of_lower_zero (d : MinCostData)
    (hlow0 : ∀ e, d.lower e = 0) (g : Fin d.m → ℝ) :
    d.shiftedCost g = minCostShiftConst d + ∑ e : Fin d.m, ((d.cost e : ℝ) / d.U) * g e := by
  unfold MinCostData.shiftedCost minCostShiftConst
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hlow0 e]
  unfold NetData.val
  simp only [Int.cast_zero, zero_div, sub_zero]
  split_ifs with hc
  · ring
  · rw [Int.cast_neg]
    ring

theorem minCostDual_bddBelow (x : MinCostInput) (p : Fin x.1.n → ℝ) :
    BddBelow ((fun g : Fin x.1.m → ℝ =>
        x.1.shiftedCost g +
          ∑ v : Fin x.1.n, p v * (x.1.val (x.1.demand v) - x.1.graph.inflow g v)) ''
      {g : Fin x.1.m → ℝ | ∀ e, x.1.val (x.1.lower e) ≤ g e ∧ g e ≤ x.1.val (x.1.upper e)}) := by
  refine ⟨-(∑ v : Fin x.1.n, |p v| * (|x.1.val (x.1.demand v)| +
      2 * ∑ e : Fin x.1.m, (|x.1.val (x.1.lower e)| + |x.1.val (x.1.upper e)|))), ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  have hsh : 0 ≤ x.1.shiftedCost g := by
    unfold MinCostData.shiftedCost
    refine Finset.sum_nonneg fun e _ => ?_
    split_ifs with hc
    · exact mul_nonneg (div_nonneg (by exact_mod_cast hc) x.2.net.U_pos.le)
        (sub_nonneg.mpr (hg e).1)
    · have hneg : (0 : ℤ) ≤ -x.1.cost e := by omega
      exact mul_nonneg (div_nonneg (by exact_mod_cast hneg) x.2.net.U_pos.le)
        (sub_nonneg.mpr (hg e).2)
  have hp := netData_priceTerm_bddBelow x.1.toNetData p hg
  linarith

/-- **Closed-form circulation dual (Lemma 4.8):**
For a circulation (`demand = 0`, `lower = 0`), `minCostDual x p` equals the exact closed-form
reduced-cost sum `shiftConst + ∑ e, u_e * min (q_e + p(tail e) - p(head e)) 0`. -/
theorem minCostDual_circulation_eq (x : MinCostInput) (p : Fin x.1.n → ℝ)
    (hdem0 : ∀ v, x.1.demand v = 0) (hlow0 : ∀ e, x.1.lower e = 0) :
    minCostDual x p =
      minCostShiftConst x.1 +
        ∑ e : Fin x.1.m,
          x.1.val (x.1.upper e) *
            min ((x.1.cost e : ℝ) / x.1.U + p (x.1.tail e) - p (x.1.head e)) 0 := by
  classical
  let q : Fin x.1.m → ℝ := fun e => (x.1.cost e : ℝ) / x.1.U
  let u : Fin x.1.m → ℝ := fun e => x.1.val (x.1.upper e)
  let r : Fin x.1.m → ℝ := fun e => q e + p (x.1.tail e) - p (x.1.head e)
  have hu_nn : ∀ e, 0 ≤ u e := fun e => by
    have hint := x.2.net.interior e
    have hl := hlow0 e
    have hpos : (0 : ℤ) ≤ x.1.upper e := by omega
    exact div_nonneg (by exact_mod_cast hpos) x.2.net.U_pos.le
  have hlag : ∀ g : Fin x.1.m → ℝ,
      x.1.shiftedCost g + ∑ v : Fin x.1.n, p v * (x.1.val (x.1.demand v) - x.1.graph.inflow g v) =
        minCostShiftConst x.1 + ∑ e : Fin x.1.m, r e * g e := fun g => by
    rw [minCostData_shiftedCost_of_lower_zero x.1 hlow0 g]
    have hp_eq : ∑ v : Fin x.1.n, p v * (x.1.val (x.1.demand v) - x.1.graph.inflow g v) =
        -(∑ e : Fin x.1.m, (p (x.1.head e) - p (x.1.tail e)) * g e) := by
      have h1 : ∀ v, p v * (x.1.val (x.1.demand v) - x.1.graph.inflow g v) =
          -(p v * x.1.graph.inflow g v) := fun v => by
        rw [hdem0 v]; unfold NetData.val; simp
      simp_rw [h1, Finset.sum_neg_distrib]
      congr 1
      exact x.1.graph.sum_mul_inflow p g
    rw [hp_eq]
    have hsub : (∑ e : Fin x.1.m, q e * g e) -
        ∑ e : Fin x.1.m, (p (x.1.head e) - p (x.1.tail e)) * g e =
        ∑ e : Fin x.1.m, r e * g e := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp only [r]; ring
    linarith
  apply le_antisymm
  · -- Upper bound: evaluate at `gstar e = if r e < 0 then u e else 0`
    let gstar : Fin x.1.m → ℝ := fun e => if r e < 0 then u e else 0
    have hgstar : ∀ e, x.1.val (x.1.lower e) ≤ gstar e ∧ gstar e ≤ x.1.val (x.1.upper e) := fun e => by
      rw [hlow0 e]
      unfold NetData.val
      simp only [Int.cast_zero, zero_div]
      dsimp only [gstar]
      split_ifs
      · exact ⟨hu_nn e, le_rfl⟩
      · exact ⟨le_rfl, hu_nn e⟩
    have hle : minCostDual x p ≤
        x.1.shiftedCost gstar +
          ∑ v : Fin x.1.n, p v * (x.1.val (x.1.demand v) - x.1.graph.inflow gstar v) :=
      csInf_le (minCostDual_bddBelow x p) ⟨gstar, hgstar, rfl⟩
    rw [hlag gstar] at hle
    have hsum_eq : ∑ e : Fin x.1.m, r e * gstar e = ∑ e : Fin x.1.m, u e * min (r e) 0 := by
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp only [gstar]
      by_cases hr : r e < 0
      · rw [if_pos hr, min_eq_left hr.le]; ring
      · rw [if_neg hr, min_eq_right (not_lt.mp hr)]; ring
    rwa [hsum_eq] at hle
  · -- Lower bound: every box-feasible `g` has `r e * g e ≥ u e * min (r e) 0`
    have hne : ((fun g : Fin x.1.m → ℝ =>
        x.1.shiftedCost g + ∑ v : Fin x.1.n, p v * (x.1.val (x.1.demand v) - x.1.graph.inflow g v)) ''
      {g : Fin x.1.m → ℝ | ∀ e, x.1.val (x.1.lower e) ≤ g e ∧ g e ≤ x.1.val (x.1.upper e)}).Nonempty := by
      refine ⟨_, ⟨fun _ => 0, fun e => ?_, rfl⟩⟩
      rw [hlow0 e]
      unfold NetData.val
      simp only [Int.cast_zero, zero_div]
      exact ⟨le_rfl, hu_nn e⟩
    refine le_csInf hne ?_
    rintro _ ⟨g, hg, rfl⟩
    dsimp only
    rw [hlag g]
    have hsum_le : ∑ e : Fin x.1.m, u e * min (r e) 0 ≤ ∑ e : Fin x.1.m, r e * g e := by
      refine Finset.sum_le_sum fun e _ => ?_
      have hg0 : 0 ≤ g e := by
        have := (hg e).1
        rw [hlow0 e] at this
        unfold NetData.val at this
        simpa only [Int.cast_zero, zero_div] using this
      have hgu : g e ≤ u e := (hg e).2
      by_cases hr : r e < 0
      · rw [min_eq_left hr.le]
        have := mul_le_mul_of_nonpos_left hgu hr.le
        linarith
      · rw [min_eq_right (not_lt.mp hr), mul_zero]
        exact mul_nonneg (not_lt.mp hr) hg0
    linarith

/-- **Lemma 4.8 duality-gap corollary for circulations:**
From `MinCostInput.acceptsDual x y` on a circulation (`demand = 0`, `lower = 0`), setting
`p' v := -(y.price v)` yields the exact reduced-cost duality gap inequality
`∑ e, q_e z_e - ∑ e, u_e * min (q_e - p'_{tail e} + p'_{head e}) 0 ≤ ε * minCostDual x y.price + δ ≤ ε * shiftConst + δ`. -/
theorem minCostDual_circulation_gap (x : MinCostInput) (y : Output)
    (hdem0 : ∀ v, x.1.demand v = 0) (hlow0 : ∀ e, x.1.lower e = 0)
    (hy : MinCostInput.acceptsDual x y) :
    let q : Fin x.1.m → ℝ := fun e => (x.1.cost e : ℝ) / x.1.U
    let u : Fin x.1.m → ℝ := fun e => x.1.val (x.1.upper e)
    let p' : Fin x.1.n → ℝ := fun v => -y.price v
    (∑ e : Fin x.1.m, q e * y.flow e) -
        (∑ e : Fin x.1.m, u e * min (q e - p' (x.1.tail e) + p' (x.1.head e)) 0) ≤
      x.1.ε * minCostDual x y.price + x.1.δ ∧
    (∑ e : Fin x.1.m, q e * y.flow e) -
        (∑ e : Fin x.1.m, u e * min (q e - p' (x.1.tail e) + p' (x.1.head e)) 0) ≤
      x.1.ε * minCostShiftConst x.1 + x.1.δ := by
  intro q u p'
  have hsh := minCostData_shiftedCost_of_lower_zero x.1 hlow0 y.flow
  have hdual_eq := minCostDual_circulation_eq x y.price hdem0 hlow0
  have hsign : ∀ e : Fin x.1.m,
      q e - p' (x.1.tail e) + p' (x.1.head e) =
        (x.1.cost e : ℝ) / x.1.U + y.price (x.1.tail e) - y.price (x.1.head e) := fun e => by
    dsimp only [q, p']; ring
  have hgap1 : (∑ e : Fin x.1.m, q e * y.flow e) -
      (∑ e : Fin x.1.m, u e * min (q e - p' (x.1.tail e) + p' (x.1.head e)) 0) ≤
      x.1.ε * minCostDual x y.price + x.1.δ := by
    have hacc := hy.2.2.2.2
    rw [hsh] at hacc
    simp_rw [hsign]
    have h1 : (∑ e : Fin x.1.m, q e * y.flow e) -
        (∑ e : Fin x.1.m, u e * min ((x.1.cost e : ℝ) / x.1.U + y.price (x.1.tail e) - y.price (x.1.head e)) 0) =
        (minCostShiftConst x.1 + ∑ e : Fin x.1.m, q e * y.flow e) - minCostDual x y.price := by
      rw [hdual_eq]; ring
    linarith
  refine ⟨hgap1, hgap1.trans ?_⟩
  have hzero_in : ∀ e, x.1.val (x.1.lower e) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ x.1.val (x.1.upper e) := fun e => by
    rw [hlow0 e]
    unfold NetData.val
    simp only [Int.cast_zero, zero_div]
    have hint := x.2.net.interior e
    have hl := hlow0 e
    exact ⟨le_rfl, div_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ x.1.upper e)) x.2.net.U_pos.le⟩
  have hdual_le_shift : minCostDual x y.price ≤ minCostShiftConst x.1 := by
    have hle := csInf_le (minCostDual_bddBelow x y.price) ⟨fun _ => 0, hzero_in, rfl⟩
    dsimp only at hle
    have hsh0 : x.1.shiftedCost (fun _ => 0) = minCostShiftConst x.1 := by
      rw [minCostData_shiftedCost_of_lower_zero x.1 hlow0]; simp
    have hinf0 : ∀ v, x.1.graph.inflow (fun _ => (0 : ℝ)) v = 0 := fun v => by
      unfold Digraph.inflow; simp
    have hp0 : ∑ v : Fin x.1.n, y.price v * (x.1.val (x.1.demand v) -
        x.1.graph.inflow (fun _ => (0 : ℝ)) v) = 0 := by
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [hdem0 v, hinf0 v]; unfold NetData.val; simp
    rw [hsh0, hp0, add_zero] at hle
    exact hle
  have hε_nn : 0 ≤ x.1.ε := div_nonneg (Nat.cast_nonneg _) x.2.net.U_pos.le
  linarith [mul_le_mul_of_nonneg_left hdual_le_shift hε_nn]

end BlockFlow.Word.Applications.Direct
