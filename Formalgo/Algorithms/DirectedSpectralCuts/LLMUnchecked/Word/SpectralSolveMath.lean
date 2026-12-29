import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.WordSpec
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.DualCert
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.MMWU
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.QOLReduction
import BlockFlow.Word.Applications.Direct.StreamCodec
import BlockFlow.Word.Program.RefineRegion.StageBounds

set_option linter.all false

/-!
# Directed Spectral Solver: MMWU, Binary Search, and Edge-Case Mathematics

Pure-mathematics and functional specification layer for Part II of the compiled Word-RAM
Directed Spectral Cuts pipeline (`THEORY.md` §§4.3–4.5, Theorem 5.1 `TSpectralSolve`, and the
`ε = 1/2` specialization for Theorem 2 `TDirectedSpectralCut`):

1. **Uniform `effKappa` reduction & capacity upper bounds**:
   - `DirectedSpectralData.targetGamma_eq_gammaKappa`: unifies `κ = ∞` (`kappaNum = 0`) and
     finite `κ` via `effKappa = if kappaNum = 0 then piTotal else κ`.
   - `DirectedSpectralData.effKappa_feasible`, `DirectedSpectralData.cBar_le`,
     `embedCost_le_of_balanced`, `DirectedSpectralData.targetGamma_le_upper`.
2. **Explicit `O(n)` pure-integer 1D balanced embedding & DAG (`E_in = ∅`) dispatch**:
   - `trivialEmbedCut`, `trivialEmbedPairs`, `trivialSolveOutput`: a single-pass `O(n)` greedy
     cut indicator embedding (`k = 1`, pure integer numerators `≤ piTotal`) that is always
     `(3 · effKappa)`-balanced (hence `(8 · effKappa / (ε / 32))`-balanced).
   - `dag_trivialSolve_accepts`: if a topological ordering separates every arc (`comp u < comp v`),
     every circulation is `0`, `embedCost = 0`, and `trivialSolveOutput` with `γHat = 0` directly
     satisfies `SpectralSolveInput.accepts`.
   - `trivialEmbed_upper_bound`: also serves as the explicit feasible upper-bracket witness for
     the outer binary search.
3. **Exact MMWU–Sketch equivalence & abstract MMWU feasibility loop**:
   - `mmwuQ_eq_sketchQ`: proves that `SketchMath`'s normalized shifted exponential Gram matrix
     `(frobSq B*)⁻¹ • (B* B*ᵀ)` equals `MMWU.mmwu_regret`'s projected Gibbs state `Q_t` identically.
   - `regLossMatrix_sq_le_one`, `projU_ne_zero`, `mmwu_infeasible_of_all_high_payoff`: certifies
     `σ ≤ gammaKappa G π c κ` whenever all `T = ⌈32 ln n / ε₀²⌉` rounds return Outcome 2 with
     payoff `≥ 1/2 + (5/8) ε₀`.
   - `qol_sketch_to_roundStep` and `mmwuFeasible_spec`: combines `qol_two_outcome_decoding` with
     `4 ζ ≤ ε₀ / 8` sketch payoff accuracy into a two-outcome feasibility oracle.
4. **Word-RAM-friendly dyadic-mantissa geometric binary search (`binarySearch_spec`)**:
   - Exact rational grid `σ_j = (δ / 4) · 2^e · (B + m) / B` (`B = ⌊16 U / eps⌋ + 1`) whose
     numerator and denominator are both `poly(R)` (`O(log R)` bits!), step ratio `≤ 1 + ε / 16`,
     and search depth `O(log R)` calls to MMWU, certifying `SpectralSolveInput.accepts`.
5. **`DirectedCutData` → `DirectedSpectralData` specialization (`cutToSpectral`)**:
   - Exact `ε = 1/2` capacity-preserving scaling with `PublicInput.size = 2187 (n + m + 1)`,
     `R' = poly(R)`, and `cutToSpectral_round_accepts` proving that composing `TSpectralSolve`
     at `ε = 1/2` with `ROUND` satisfies `DirectedCutInput.accepts`.
6. **Closed-form flat stream parsers & encoding bounds** for `DirectedSpectralData.sections`
   and `DirectedCutData.sections`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.DirectedSpectral

open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Math
open Formalgo.Algorithms.DirectedSpectralCuts.Word
open BlockFlow.Word.Applications.Direct
open scoped Matrix

private abbrev MathDigraph := Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph

/-! ## 1. Uniform `effKappa` Reduction and Capacity Upper Bounds -/

theorem dsd_effKappa_pos {d : DirectedSpectralData} (h : d.Valid) :
    0 < d.effKappa :=
  lt_of_lt_of_le zero_lt_one h.effKappa_ge_one

theorem dsd_eps_le_one {d : DirectedSpectralData} (h : d.Valid) :
    d.ε ≤ 1 := by
  unfold DirectedSpectralData.ε
  exact (div_le_one h.U_pos_real).mpr (by exact_mod_cast h.eps_le)

theorem dsd_delta_le_one {d : DirectedSpectralData} (h : d.Valid) :
    d.δ ≤ 1 := by
  unfold DirectedSpectralData.δ
  exact (div_le_one h.U_pos_real).mpr (by exact_mod_cast h.delta_le)

theorem dsd_piTotal_le {d : DirectedSpectralData} (h : d.Valid) :
    d.piTotal ≤ d.n * d.U ^ 2 := by
  unfold DirectedSpectralData.piTotal
  calc ∑ v : Fin d.n, d.piNum v
      ≤ ∑ _v : Fin d.n, d.U ^ 2 := Finset.sum_le_sum fun v _ => h.pi_le v
    _ = d.n * d.U ^ 2 := by simp

theorem dsd_effKappa_le {d : DirectedSpectralData} (h : d.Valid) :
    d.effKappa ≤ (d.n : ℝ) * (d.U : ℝ) ^ 2 := by
  unfold DirectedSpectralData.effKappa
  split_ifs with h0
  · exact_mod_cast dsd_piTotal_le h
  · unfold DirectedSpectralData.κ
    have hkd : (1 : ℝ) ≤ d.kappaDen := by exact_mod_cast h.kappaDen_pos
    have hkn : (d.kappaNum : ℝ) ≤ (d.U : ℝ) ^ 2 := by exact_mod_cast h.kappaNum_le
    have hn : (1 : ℝ) ≤ (d.n : ℝ) := by exact_mod_cast (by have := h.n_ge_two; omega : 1 ≤ d.n)
    have hdiv : (d.kappaNum : ℝ) / d.kappaDen ≤ (d.kappaNum : ℝ) :=
      div_le_self (Nat.cast_nonneg _) hkd
    nlinarith [sq_nonneg (d.U : ℝ)]

/-- Unification of `targetGamma` with `gammaKappa G π c d.effKappa` in both finite-`κ` and
`κ = ∞` (`kappaNum = 0`) regimes. -/
theorem dsd_targetGamma_eq_gammaKappa {d : DirectedSpectralData} (h : d.Valid) :
    d.targetGamma h =
      gammaKappa d.toDigraph (d.toMeasure h) (d.toCapacities h) d.effKappa := by
  unfold DirectedSpectralData.targetGamma DirectedSpectralData.effKappa
  split_ifs with h0
  · symm
    refine gammaKappa_eq_gammaInfty_of_large d.toDigraph (d.toMeasure h) (d.toCapacities h) ?_
    intro v
    change 1 / ((d.piNum v : ℝ) / (d.piTotal : ℝ)) ≤ (d.piTotal : ℝ)
    rw [one_div_div]
    exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast h.pi_pos v)
  · rfl

/-- Unification of `DirectedCutData.targetGamma` with `gammaKappa ... d.effKappa`. -/
theorem dcd_targetGamma_eq_gammaKappa {d : DirectedCutData} (h : d.Valid) :
    d.targetGamma h =
      gammaKappa d.toDigraph (d.toMeasure h) (d.toCapacities h) d.effKappa :=
  dsd_targetGamma_eq_gammaKappa (h.toSpectralData_valid h.U_pos le_rfl)

/-- Every vertex weight satisfies `π(v) ≤ effKappa / (1 + effKappa)` unconditionally. -/
theorem dsd_effKappa_feasible {d : DirectedSpectralData} (h : d.Valid)
    (v : Fin d.n) :
    (d.toMeasure h) v ≤ d.effKappa / (1 + d.effKappa) := by
  unfold DirectedSpectralData.effKappa
  split_ifs with h0
  · change (d.piNum v : ℝ) / (d.piTotal : ℝ) ≤ (d.piTotal : ℝ) / (1 + (d.piTotal : ℝ))
    have hn2 : 2 ≤ d.n := h.n_ge_two
    have hex : ∃ u : Fin d.n, u ≠ v := by
      by_cases hv0 : v.val = 0
      · exact ⟨⟨1, by omega⟩, fun heq => by
          have h1 := congrArg Fin.val heq; dsimp only at h1; omega⟩
      · exact ⟨⟨0, by omega⟩, fun heq => by
          have h1 := congrArg Fin.val heq; dsimp only at h1; omega⟩
    obtain ⟨u, huv⟩ := hex
    have hpair : d.piNum v + d.piNum u ≤ d.piTotal := by
      unfold DirectedSpectralData.piTotal
      have hsub : ({v, u} : Finset (Fin d.n)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum := Finset.sum_le_sum_of_subset (f := d.piNum) hsub
      rw [Finset.sum_pair (Ne.symm huv)] at hsum
      exact hsum
    have hle : d.piNum v + 1 ≤ d.piTotal := by have := h.pi_pos u; omega
    have hpi_pos : (0 : ℝ) < (d.piTotal : ℝ) := by exact_mod_cast h.piTotal_pos
    rw [div_le_div_iff₀ hpi_pos (by linarith)]
    have hle_r : (d.piNum v : ℝ) + 1 ≤ (d.piTotal : ℝ) := by exact_mod_cast hle
    nlinarith
  · exact h.kappa_feasible h0 v

/-- Integer capacity sum upper bound for `cBar`. -/
theorem dsd_cBar_le_nat {d : DirectedSpectralData} (h : d.Valid) :
    cBar d.toDigraph (d.toCapacities h) ≤
      (((∑ v : Fin d.n, d.cVNum v) + (∑ e : Fin d.m, d.cENum e) : ℕ) : ℝ) / (d.U : ℝ) := by
  unfold cBar
  have hU_pos : (0 : ℝ) < d.U := h.U_pos_real
  have hV : ∑ v : Fin d.n, ((d.toCapacities h).cV v).toReal ≤
      (∑ v : Fin d.n, (d.cVNum v : ℝ)) / (d.U : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun v _ => ?_
    unfold DirectedSpectralData.toCapacities
    dsimp only
    split_ifs with h0
    · simp [h0]
    · simp
  have hE : ∑ e : Fin d.m, ((d.toCapacities h).cE e).toReal ≤
      (∑ e : Fin d.m, (d.cENum e : ℝ)) / (d.U : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun e _ => ?_
    unfold DirectedSpectralData.toCapacities
    dsimp only
    split_ifs with h0
    · simp [h0]
    · simp
  push_cast
  rw [add_div]
  linarith

/-- Coarse upper bound `cBar ≤ (n + m) · U`. -/
theorem dsd_cBar_le {d : DirectedSpectralData} (h : d.Valid) :
    cBar d.toDigraph (d.toCapacities h) ≤ ((d.n + d.m : ℕ) : ℝ) * (d.U : ℝ) := by
  have h1 := dsd_cBar_le_nat h
  have hU_pos : (0 : ℝ) < d.U := h.U_pos_real
  have hV : ∑ v : Fin d.n, d.cVNum v ≤ d.n * d.U ^ 2 := by
    calc ∑ v : Fin d.n, d.cVNum v
        ≤ ∑ _v : Fin d.n, d.U ^ 2 := Finset.sum_le_sum fun v _ => h.cV_le v
      _ = d.n * d.U ^ 2 := by simp
  have hE : ∑ e : Fin d.m, d.cENum e ≤ d.m * d.U ^ 2 := by
    calc ∑ e : Fin d.m, d.cENum e
        ≤ ∑ _e : Fin d.m, d.U ^ 2 := Finset.sum_le_sum fun e _ => h.cE_le e
      _ = d.m * d.U ^ 2 := by simp
  have hsum : ((∑ v : Fin d.n, d.cVNum v) + (∑ e : Fin d.m, d.cENum e) : ℕ) ≤
      (d.n + d.m) * d.U ^ 2 := by
    calc (∑ v : Fin d.n, d.cVNum v) + (∑ e : Fin d.m, d.cENum e)
        ≤ d.n * d.U ^ 2 + d.m * d.U ^ 2 := Nat.add_le_add hV hE
      _ = (d.n + d.m) * d.U ^ 2 := by ring
  have hsum_r : (((∑ v : Fin d.n, d.cVNum v) + (∑ e : Fin d.m, d.cENum e) : ℕ) : ℝ) ≤
      ((d.n + d.m : ℕ) : ℝ) * (d.U : ℝ) ^ 2 := by exact_mod_cast hsum
  have hdiv : (((∑ v : Fin d.n, d.cVNum v) + (∑ e : Fin d.m, d.cENum e) : ℕ) : ℝ) / (d.U : ℝ) ≤
      ((d.n + d.m : ℕ) : ℝ) * (d.U : ℝ) := by
    rw [div_le_iff₀ hU_pos]
    nlinarith
  exact h1.trans hdiv

/-- Every arc flow in a `c`-bounded circulation is at most `cBar G c`. -/
theorem circulation_arc_le_cBar {n m : ℕ} (G : MathDigraph n m) (c : Capacities G)
    {x : Fin m → ℝ} (hx : x ∈ Circulations G c) (e : Fin m) :
    x e ≤ cBar G c := by
  have hv_nn : ∀ v : Fin n, 0 ≤ (c.cV v).toReal := fun v =>
    Cap.toReal_nonneg (Cap.isNonneg_of_isPos (c.cV_pos v))
  have he_nn : ∀ e' : Fin m, 0 ≤ (c.cE e').toReal := fun e' =>
    Cap.toReal_nonneg (Cap.isNonneg_of_isPos (c.cE_pos e'))
  have hle := hx.arc_le e
  unfold cBar
  rcases c.arc_finite e with hce | hcv
  · have hmin : (Cap.min (c.cE e) (c.cV (G.head e))).toReal ≤ (c.cE e).toReal :=
      Cap.toReal_min_le_left hce
    have hsumE : (c.cE e).toReal ≤ ∑ e' : Fin m, (c.cE e').toReal :=
      Finset.single_le_sum (fun e' _ => he_nn e') (Finset.mem_univ e)
    have hsumV : 0 ≤ ∑ v : Fin n, (c.cV v).toReal :=
      Finset.sum_nonneg fun v _ => hv_nn v
    linarith
  · have hmin : (Cap.min (c.cE e) (c.cV (G.head e))).toReal ≤ (c.cV (G.head e)).toReal :=
      Cap.toReal_min_le_right hcv
    have hsumV : (c.cV (G.head e)).toReal ≤ ∑ v : Fin n, (c.cV v).toReal :=
      Finset.single_le_sum (fun v _ => hv_nn v) (Finset.mem_univ (G.head e))
    have hsumE : 0 ≤ ∑ e' : Fin m, (c.cE e').toReal :=
      Finset.sum_nonneg fun e' _ => he_nn e'
    linarith

/-- Any embedding with vertex squared norms bounded by `κ` has `embedCost ≤ 4 κ m · cBar`. -/
theorem embedCost_le_of_vecNormSq {n m k : ℕ} (G : MathDigraph n m) (c : Capacities G)
    {κ : ℝ} {f : Fin n → Fin k → ℝ} (hκ : ∀ v : Fin n, vecNormSq (f v) ≤ κ) :
    embedCost G c f ≤ 4 * κ * (m : ℝ) * cBar G c := by
  have hsq_le : ∀ u v : Fin n, sqDist f u v ≤ 4 * κ := by
    intro u v
    have h1 : sqDist f u v ≤ 2 * (vecNormSq (f u) + vecNormSq (f v)) := by
      unfold sqDist vecNormSq
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      nlinarith [sq_nonneg (f u j + f v j)]
    linarith [hκ u, hκ v]
  refine embedCost_le G c f fun x hx => ?_
  calc ∑ e : Fin m, x e * sqDist f (G.tail e) (G.head e)
      ≤ ∑ _e : Fin m, cBar G c * (4 * κ) := by
        refine Finset.sum_le_sum fun e _ => ?_
        have h1 : x e * sqDist f (G.tail e) (G.head e) ≤ x e * (4 * κ) :=
          mul_le_mul_of_nonneg_left (hsq_le (G.tail e) (G.head e)) (hx.nonneg e)
        have hκ_nn : 0 ≤ 4 * κ := by
          have := (sqDist_nonneg f (G.tail e) (G.head e)).trans (hsq_le (G.tail e) (G.head e))
          exact this
        have h2 : x e * (4 * κ) ≤ cBar G c * (4 * κ) :=
          mul_le_mul_of_nonneg_right (circulation_arc_le_cBar G c hx e) hκ_nn
        exact h1.trans h2
    _ = 4 * κ * (m : ℝ) * cBar G c := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring

/-- Coarse polynomial upper bound on `d.targetGamma h`. -/
theorem dsd_targetGamma_le_upper {d : DirectedSpectralData} (h : d.Valid) :
    d.targetGamma h ≤ 4 * d.effKappa * (d.m : ℝ) * ((d.n + d.m : ℕ) : ℝ) * (d.U : ℝ) := by
  rw [dsd_targetGamma_eq_gammaKappa h]
  have hex : ∃ f : Fin d.n → Fin d.n → ℝ, IsBalanced (d.toMeasure h) d.effKappa f :=
    (exists_isBalanced_iff (d.toMeasure h) h.effKappa_ge_one).mpr
      ⟨h.n_ge_two, dsd_effKappa_feasible h⟩
  obtain ⟨f, hf⟩ := hex
  have h1 := gammaKappa_le_of_balanced d.toDigraph (d.toMeasure h) (d.toCapacities h) hf
  have h2 := embedCost_le_of_vecNormSq d.toDigraph (d.toCapacities h) hf.2
  have h3 := dsd_cBar_le h
  have hcoeff : 0 ≤ 4 * d.effKappa * (d.m : ℝ) := by
    have := dsd_effKappa_pos h
    positivity
  calc gammaKappa d.toDigraph (d.toMeasure h) (d.toCapacities h) d.effKappa
      ≤ embedCost d.toDigraph (d.toCapacities h) f := h1
    _ ≤ 4 * d.effKappa * (d.m : ℝ) * cBar d.toDigraph (d.toCapacities h) := h2
    _ ≤ 4 * d.effKappa * (d.m : ℝ) * (((d.n + d.m : ℕ) : ℝ) * (d.U : ℝ)) :=
        mul_le_mul_of_nonneg_left h3 hcoeff
    _ = 4 * d.effKappa * (d.m : ℝ) * ((d.n + d.m : ℕ) : ℝ) * (d.U : ℝ) := by ring

/-! ## 2. Explicit `O(n)` Pure-Integer 1D Balanced Embedding & DAG Dispatch -/

/-- Scan vertices `0..n-1` for the first vertex with `piTotal ≤ 4 * piNum[v]`.
Returns `(found, vStar)` where `found ∈ {0, 1}`. -/
def findHeavyVertex (n piTotal : ℕ) (piNum : List ℕ) : ℕ × ℕ :=
  (List.range n).foldl (fun st v =>
    if st.1 = 1 then st
    else if piTotal ≤ 4 * piNum.getD v 0 then (1, v) else st) (0, 0)

/-- Scan vertices `0..n-1` for the shortest prefix `0..kCut-1` whose cumulative weight satisfies
`piTotal ≤ 4 * pref`. Returns `(kCut, pNum)` where `kCut` is the prefix length and `pNum` is its
weight sum. -/
def findPrefixCut (n piTotal : ℕ) (piNum : List ℕ) : ℕ × ℕ :=
  (List.range n).foldl (fun st v =>
    if piTotal ≤ 4 * st.2 then st
    else (v + 1, st.2 + piNum.getD v 0)) (0, 0)

/-- Construct a balanced vertex subset `S` in `O(n)` integer arithmetic, returning
`((pNum, qNum), ind)` where `ind[v] ∈ {0, 1}` is the `0/1` indicator of `S`, `pNum = ∑_{v ∈ S} pi`,
and `qNum = piTotal - pNum`. -/
def trivialEmbedCut (n piTotal : ℕ) (piNum : List ℕ) : (ℕ × ℕ) × List ℕ :=
  let hv := findHeavyVertex n piTotal piNum
  if hv.1 = 1 then
    let pNum := piNum.getD hv.2 0
    ((pNum, piTotal - pNum), (List.range n).map fun v => if v = hv.2 then 1 else 0)
  else
    let pf := findPrefixCut n piTotal piNum
    ((pf.2, piTotal - pf.2), (List.range n).map fun v => if v < pf.1 then 1 else 0)

/-- Pure-integer 1D centred embedding pairs `(pos, neg)` for `trivialEmbedCut`:
`(qNum, 0)` on `S` and `(0, pNum)` on `Sᶜ`. -/
def trivialEmbedPairs (n piTotal : ℕ) (piNum : List ℕ) : List (ℕ × ℕ) :=
  let cut := trivialEmbedCut n piTotal piNum
  let pNum := cut.1.1
  let qNum := cut.1.2
  cut.2.map fun b => if b = 1 then (qNum, 0) else (0, pNum)

/-- Complete `Output` record `(1, gammaDen, [(gammaNum, 0), (1, 0)], trivialEmbedPairs ...)` for
the trivial 1D balanced embedding with rational estimate `gammaNum / gammaDen`. -/
def trivialSolveOutput (n piTotal gammaNum gammaDen : ℕ) (piNum : List ℕ) : Output :=
  (1, gammaDen, [(gammaNum, 0), (1, 0)], trivialEmbedPairs n piTotal piNum)

private theorem findHeavyVertex_spec (n piTotal : ℕ) (piNum : List ℕ) :
    let res := findHeavyVertex n piTotal piNum
    (res.1 = 0 ∨ res.1 = 1) ∧
    (res.1 = 1 → res.2 < n ∧ piTotal ≤ 4 * piNum.getD res.2 0) ∧
    (res.1 = 0 → ∀ v < n, 4 * piNum.getD v 0 < piTotal) := by
  unfold findHeavyVertex
  suffices h : ∀ m : ℕ,
      let res := (List.range m).foldl (fun st v =>
        if st.1 = 1 then st
        else if piTotal ≤ 4 * piNum.getD v 0 then (1, v) else st) (0, 0)
      (res.1 = 0 ∨ res.1 = 1) ∧
      (res.1 = 1 → res.2 < m ∧ piTotal ≤ 4 * piNum.getD res.2 0) ∧
      (res.1 = 0 → ∀ v < m, 4 * piNum.getD v 0 < piTotal) from h n
  intro m
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set prev := (List.range m).foldl (fun st v =>
      if st.1 = 1 then st
      else if piTotal ≤ 4 * piNum.getD v 0 then (1, v) else st) (0, 0)
    rcases ih.1 with h0 | h1
    · rw [if_neg (by omega : prev.1 ≠ 1)]
      by_cases hge : piTotal ≤ 4 * piNum.getD m 0
      · rw [if_pos hge]
        refine ⟨Or.inr rfl, fun _ => ⟨Nat.lt_succ_self m, hge⟩, fun hc => by omega⟩
      · rw [if_neg hge]
        refine ⟨Or.inl h0, fun hc => by omega, fun _ v hv => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
        · exact ih.2.2 h0 v hlt
        · omega
    · rw [if_pos h1]
      obtain ⟨hlt, hge⟩ := ih.2.1 h1
      exact ⟨Or.inr h1, fun _ => ⟨Nat.lt_succ_of_lt hlt, hge⟩, fun hc => by omega⟩

private theorem sum_range_getD_ofFn {n : ℕ} (f : Fin n → ℕ) (k : ℕ) (hk : k ≤ n) :
    (∑ i ∈ Finset.range k, (List.ofFn f).getD i 0) =
      ∑ v ∈ Finset.univ.filter (fun v : Fin n => v.val < k), f v := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkn : k < n := by omega
    rw [Finset.sum_range_succ, ih (by omega)]
    have hins : Finset.univ.filter (fun v : Fin n => v.val < k + 1) =
        insert ⟨k, hkn⟩ (Finset.univ.filter (fun v : Fin n => v.val < k)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨k, hkn⟩ : Fin n) ∉ Finset.univ.filter (fun v : Fin n => v.val < k) := by simp
    rw [hins, Finset.sum_insert hnot, add_comm]
    congr 1
    rw [List.getD_eq_getElem _ _ (by simp [hkn]), List.getElem_ofFn]

private theorem findPrefixCut_spec (n piTotal : ℕ) (piNum : List ℕ)
    (hsum : ∑ i ∈ Finset.range n, piNum.getD i 0 = piTotal)
    (hlight : ∀ v < n, 4 * piNum.getD v 0 < piTotal)
    (hpos : 0 < piTotal) :
    let res := findPrefixCut n piTotal piNum
    res.1 ≤ n ∧
    res.2 = ∑ i ∈ Finset.range res.1, piNum.getD i 0 ∧
    piTotal ≤ 4 * res.2 ∧
    4 * res.2 < 2 * piTotal := by
  unfold findPrefixCut
  have hind : ∀ m : ℕ, m ≤ n →
      let res := (List.range m).foldl (fun st v =>
        if piTotal ≤ 4 * st.2 then st
        else (v + 1, st.2 + piNum.getD v 0)) (0, 0)
      res.1 ≤ m ∧
      res.2 = ∑ i ∈ Finset.range res.1, piNum.getD i 0 ∧
      4 * res.2 < 2 * piTotal ∧
      (¬ piTotal ≤ 4 * res.2 → res.1 = m) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [hpos]
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hih := ih (by omega)
      set prev := (List.range m).foldl (fun st v =>
        if piTotal ≤ 4 * st.2 then st
        else (v + 1, st.2 + piNum.getD v 0)) (0, 0)
      by_cases hge : piTotal ≤ 4 * prev.2
      · rw [if_pos hge]
        exact ⟨Nat.le_succ_of_le hih.1, hih.2.1, hih.2.2.1, fun hc => absurd hge hc⟩
      · rw [if_neg hge]
        have hpm : prev.1 = m := hih.2.2.2 hge
        have hsum_succ : prev.2 + piNum.getD m 0 = ∑ i ∈ Finset.range (m + 1), piNum.getD i 0 := by
          rw [Finset.sum_range_succ, hih.2.1, hpm]
        have hlt_m : 4 * piNum.getD m 0 < piTotal := hlight m (by omega)
        refine ⟨le_rfl, hsum_succ, by omega, fun _ => rfl⟩
  have hn := hind n le_rfl
  refine ⟨hn.1, hn.2.1, ?_, hn.2.2.1⟩
  by_contra hlt
  have heq : ((List.range n).foldl (fun st v =>
      if piTotal ≤ 4 * st.2 then st
      else (v + 1, st.2 + piNum.getD v 0)) (0, 0)).1 = n := hn.2.2.2 hlt
  have hval := hn.2.1
  rw [heq, hsum] at hval
  omega

/-- Complete specification of `trivialSolveOutput`: exact output shape, centering, strict
positivity, `(3 · effKappa)`-balance (hence `(8 · effKappa / (ε / 32))`-balance), and
`embedCost ≤ 12 · effKappa · m · cBar`. -/
theorem trivialSolveOutput_spec {d : DirectedSpectralData} (h : d.Valid)
    (gammaNum gammaDen : ℕ) (hden : 0 < gammaDen) :
    let y := trivialSolveOutput d.n d.piTotal gammaNum gammaDen (List.ofFn d.piNum)
    let G := d.toDigraph
    let π := d.toMeasure h
    let c := d.toCapacities h
    let k := Output.embedDim y
    let fTilde : Fin d.n → Fin k → ℝ := Output.embedding y
    let f : Fin d.n → Fin k → ℝ := normalizeEmbed π fTilde
    0 < y.2.1 ∧ 2 ≤ y.2.2.1.length ∧ k = 1 ∧ y.2.2.2.length = d.n * k ∧
    Output.gammaHat y = (gammaNum : ℝ) / (gammaDen : ℝ) ∧
    IsCentred π fTilde ∧ 0 < normSq π fTilde ∧
    IsBalanced π (3 * d.effKappa) f ∧
    IsBalanced π (8 * d.effKappa / (d.ε / 32)) f ∧
    embedCost G c f ≤ 12 * d.effKappa * (d.m : ℝ) * cBar G c := by
  intro y G π c k fTilde f
  set piList := List.ofFn d.piNum
  set cut := trivialEmbedCut d.n d.piTotal piList
  set pNum := cut.1.1
  set qNum := cut.1.2
  set ind := cut.2
  have hk_eq : k = 1 := rfl
  have hlen_ind : ind.length = d.n := by
    simp only [ind, cut, trivialEmbedCut]
    split_ifs <;> simp
  have hlen_pairs : y.2.2.2.length = d.n * k := by
    simp only [y, trivialSolveOutput, trivialEmbedPairs, List.length_map, hk_eq, mul_one]
    exact hlen_ind
  have hgamma : Output.gammaHat y = (gammaNum : ℝ) / (gammaDen : ℝ) := by
    simp [Output.gammaHat, y, trivialSolveOutput, readNumber]
  -- Define subset `S : Finset (Fin d.n)` matching `ind`.
  let S : Finset (Fin d.n) := Finset.univ.filter fun v => ind.getD v.val 0 = 1
  have hsum_piList : ∑ i ∈ Finset.range d.n, piList.getD i 0 = d.piTotal := by
    rw [sum_range_getD_ofFn d.piNum d.n le_rfl]
    unfold DirectedSpectralData.piTotal
    have hf : Finset.univ.filter (fun v : Fin d.n => v.val < d.n) = Finset.univ := by
      ext v; simp
    rw [hf]
  -- Prove `pNum = ∑_{v ∈ S} piNum v`, `pNum + qNum = piTotal`, `0 < pNum`, `0 < qNum`,
  -- and both ratios `qNum / pNum ≤ 3 * effKappa` and `pNum / qNum ≤ 3 * effKappa`.
  have hcut_props :
      pNum = ∑ v ∈ S, d.piNum v ∧
      pNum + qNum = d.piTotal ∧
      0 < pNum ∧ 0 < qNum ∧
      (qNum : ℝ) / (pNum : ℝ) ≤ 3 * d.effKappa ∧
      (pNum : ℝ) / (qNum : ℝ) ≤ 3 * d.effKappa := by
    have hhv := findHeavyVertex_spec d.n d.piTotal piList
    set hv := findHeavyVertex d.n d.piTotal piList
    rcases hhv.1 with hv0 | hv1
    · -- Light case: prefix cut
      have hlight : ∀ v < d.n, 4 * piList.getD v 0 < d.piTotal := hhv.2.2 hv0
      have hpf := findPrefixCut_spec d.n d.piTotal piList hsum_piList hlight h.piTotal_pos
      set pf := findPrefixCut d.n d.piTotal piList
      have hp_eq : pNum = pf.2 := by
        simp [pNum, cut, trivialEmbedCut, hv, hv0, pf]
      have hq_eq : qNum = d.piTotal - pf.2 := by
        simp [qNum, cut, trivialEmbedCut, hv, hv0, pf]
      have hS_eq : S = Finset.univ.filter (fun v : Fin d.n => v.val < pf.1) := by
        ext v
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ind, cut, trivialEmbedCut,
          hv, hv0, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, pf]
        rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
        split_ifs with hlt
        · simp [hlt]
        · simp [hlt]
      have hp_sum : pNum = ∑ v ∈ S, d.piNum v := by
        rw [hp_eq, hpf.2.1, hS_eq, sum_range_getD_ofFn d.piNum pf.1 hpf.1]
      have hp_pos : 0 < pNum := by
        have := h.piTotal_pos; have := hpf.2.2.1; omega
      have hq_pos : 0 < qNum := by
        have := hpf.2.2.2; omega
      have hpq : pNum + qNum = d.piTotal := by
        have := hpf.2.2.2; omega
      have hq_le_3p : qNum ≤ 3 * pNum := by
        have := hpf.2.2.1; omega
      have hp_le_q : pNum ≤ qNum := by
        have := hpf.2.2.2; omega
      have heff1 : (1 : ℝ) ≤ d.effKappa := h.effKappa_ge_one
      have hratio1 : (qNum : ℝ) / (pNum : ℝ) ≤ 3 * d.effKappa := by
        rw [div_le_iff₀ (by exact_mod_cast hp_pos)]
        have hq3p : (qNum : ℝ) ≤ 3 * (pNum : ℝ) := by exact_mod_cast hq_le_3p
        nlinarith
      have hratio2 : (pNum : ℝ) / (qNum : ℝ) ≤ 3 * d.effKappa := by
        rw [div_le_iff₀ (by exact_mod_cast hq_pos)]
        have hpq' : (pNum : ℝ) ≤ (qNum : ℝ) := by exact_mod_cast hp_le_q
        nlinarith
      exact ⟨hp_sum, hpq, hp_pos, hq_pos, hratio1, hratio2⟩
    · -- Heavy vertex case: singleton `{vStar}`
      obtain ⟨hv_lt, hv_heavy⟩ := hhv.2.1 hv1
      let vStar : Fin d.n := ⟨hv.2, hv_lt⟩
      have hp_eq : pNum = d.piNum vStar := by
        simp only [pNum, cut, trivialEmbedCut, hv, hv1, ↓reduceIte, piList]
        rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; exact hv_lt),
          List.getElem_ofFn]
      have hq_eq : qNum = d.piTotal - d.piNum vStar := by
        simp only [qNum, cut, trivialEmbedCut, hv, hv1, ↓reduceIte, piList]
        rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; exact hv_lt),
          List.getElem_ofFn]
      have hS_eq : S = {vStar} := by
        ext v
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          ind, cut, trivialEmbedCut, hv, hv1, ↓reduceIte, Fin.ext_iff, vStar]
        rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
        split_ifs with heq
        · simp [heq]
        · simp [heq]
      have hp_sum : pNum = ∑ v ∈ S, d.piNum v := by rw [hS_eq, Finset.sum_singleton, hp_eq]
      have hfeas := dsd_effKappa_feasible h vStar
      have hpi_lt_tot : d.piNum vStar < d.piTotal := by
        have htot_pos : (0 : ℝ) < (d.piTotal : ℝ) := by exact_mod_cast h.piTotal_pos
        have h1k : 0 < 1 + d.effKappa := by linarith [h.effKappa_ge_one]
        have hlt1 : d.effKappa / (1 + d.effKappa) < 1 := (div_lt_one h1k).mpr (by linarith)
        have hlt : (d.piNum vStar : ℝ) / (d.piTotal : ℝ) < 1 := lt_of_le_of_lt hfeas hlt1
        have hlt' : (d.piNum vStar : ℝ) < (d.piTotal : ℝ) := (div_lt_one htot_pos).mp hlt
        exact_mod_cast hlt'
      have hp_pos : 0 < pNum := by rw [hp_eq]; exact h.pi_pos vStar
      have hq_pos : 0 < qNum := by omega
      have hpq : pNum + qNum = d.piTotal := by omega
      have hv_heavy' : d.piTotal ≤ 4 * d.piNum vStar := by
        dsimp only [piList] at hv_heavy
        rwa [List.getD_eq_getElem _ _ (by simp [hv_lt]), List.getElem_ofFn] at hv_heavy
      have hq_le_3p : qNum ≤ 3 * pNum := by omega
      have heff1 : (1 : ℝ) ≤ d.effKappa := h.effKappa_ge_one
      have hratio1 : (qNum : ℝ) / (pNum : ℝ) ≤ 3 * d.effKappa := by
        rw [div_le_iff₀ (by exact_mod_cast hp_pos)]
        have hq3p : (qNum : ℝ) ≤ 3 * (pNum : ℝ) := by exact_mod_cast hq_le_3p
        nlinarith
      have hratio2 : (pNum : ℝ) / (qNum : ℝ) ≤ 3 * d.effKappa := by
        have htot_pos : (0 : ℝ) < (d.piTotal : ℝ) := by exact_mod_cast h.piTotal_pos
        have h1k : 0 < 1 + d.effKappa := by linarith
        have hcross : (d.piNum vStar : ℝ) * (1 + d.effKappa) ≤ d.effKappa * (d.piTotal : ℝ) := by
          have h1 := (div_le_div_iff₀ htot_pos h1k).mp hfeas
          linarith
        have htot_eq : (d.piTotal : ℝ) = (pNum : ℝ) + (qNum : ℝ) := by exact_mod_cast hpq.symm
        have hp_cast : (pNum : ℝ) = (d.piNum vStar : ℝ) := by exact_mod_cast hp_eq
        rw [div_le_iff₀ (by exact_mod_cast hq_pos)]
        nlinarith
      exact ⟨hp_sum, hpq, hp_pos, hq_pos, hratio1, hratio2⟩
  obtain ⟨hp_sum, hpq, hp_pos, hq_pos, hratio1, hratio2⟩ := hcut_props
  have hpiS : π.measure S = (pNum : ℝ) / (d.piTotal : ℝ) := by
    unfold ProbMeasure.measure
    change (∑ v ∈ S, (d.piNum v : ℝ) / (d.piTotal : ℝ)) = _
    rw [← Finset.sum_div, hp_sum]
    push_cast; rfl
  have hpiSc : π.measure Sᶜ = (qNum : ℝ) / (d.piTotal : ℝ) := by
    rw [π.measure_compl, hpiS]
    have htot_pos : (0 : ℝ) < (d.piTotal : ℝ) := by exact_mod_cast h.piTotal_pos
    have htot_eq : (d.piTotal : ℝ) = (pNum : ℝ) + (qNum : ℝ) := by exact_mod_cast hpq.symm
    field_simp [ne_of_gt htot_pos]
    linarith
  -- Evaluate `fTilde v j` explicitly.
  have hfTilde_eq : ∀ (v : Fin d.n) (j : Fin k),
      fTilde v j = (if v ∈ S then (qNum : ℝ) else -(pNum : ℝ)) / (gammaDen : ℝ) := by
    intro v j
    have hj0 : j.val = 0 := by omega
    have hidx : v.val * k + j.val = v.val := by rw [hj0]; simp only [hk_eq, mul_one, add_zero]
    change readNumber gammaDen ((trivialEmbedPairs d.n d.piTotal piList).getD (v.val * k + j.val) (0, 0)) = _
    rw [hidx]
    unfold trivialEmbedPairs
    have hlt : v.val < ind.length := by rw [hlen_ind]; exact v.isLt
    rw [List.getD_eq_getElem _ _ (by simp [ind, cut, hlt]), List.getElem_map]
    have hget : ind[v.val] = ind.getD v.val 0 := (List.getD_eq_getElem ind 0 hlt).symm
    change readNumber gammaDen (if ind[v.val] = 1 then (qNum, 0) else (0, pNum)) = _
    rw [hget]
    by_cases hv : v ∈ S
    · have h1 : ind.getD v.val 0 = 1 := (Finset.mem_filter.mp hv).2
      rw [if_pos hv, if_pos h1]; simp [readNumber]
    · have h0 : ind.getD v.val 0 ≠ 1 := by
        intro hc; exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hc⟩)
      rw [if_neg hv, if_neg h0]; simp [readNumber]
  have hD_pos : (0 : ℝ) < (gammaDen : ℝ) := by exact_mod_cast hden
  have htot_pos : (0 : ℝ) < (d.piTotal : ℝ) := by exact_mod_cast h.piTotal_pos
  have hcent : IsCentred π fTilde := by
    intro j
    calc ∑ v : Fin d.n, π v * fTilde v j
        = (∑ v ∈ S, π v * ((qNum : ℝ) / (gammaDen : ℝ))) +
          (∑ v ∈ Sᶜ, π v * (-(pNum : ℝ) / (gammaDen : ℝ))) := by
          rw [← Finset.sum_add_sum_compl S (fun v => π v * fTilde v j)]
          congr 1
          · refine Finset.sum_congr rfl fun v hv => by rw [hfTilde_eq v j, if_pos hv]
          · refine Finset.sum_congr rfl fun v hv => by
              rw [hfTilde_eq v j, if_neg (Finset.mem_compl.mp hv)]
      _ = π.measure S * ((qNum : ℝ) / (gammaDen : ℝ)) +
          π.measure Sᶜ * (-(pNum : ℝ) / (gammaDen : ℝ)) := by
          simp [ProbMeasure.measure, ← Finset.sum_mul]
      _ = 0 := by
          rw [hpiS, hpiSc]; ring
  have hvec_eq : ∀ v : Fin d.n,
      vecNormSq (fTilde v) =
        (if v ∈ S then (qNum : ℝ) ^ 2 else (pNum : ℝ) ^ 2) / (gammaDen : ℝ) ^ 2 := by
    intro v
    unfold vecNormSq
    have hsingle : ∑ j : Fin k, (fTilde v j) ^ 2 = (fTilde v ⟨0, by omega⟩) ^ 2 := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · intro j _ hj
        exact absurd (Fin.ext (by omega)) hj
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [hsingle, hfTilde_eq v ⟨0, by omega⟩]
    split_ifs <;> simp [div_pow]
  have hnorm_eq : normSq π fTilde = ((pNum : ℝ) * (qNum : ℝ)) / (gammaDen : ℝ) ^ 2 := by
    unfold normSq
    calc ∑ v : Fin d.n, π v * vecNormSq (fTilde v)
        = (∑ v ∈ S, π v * ((qNum : ℝ) ^ 2 / (gammaDen : ℝ) ^ 2)) +
          (∑ v ∈ Sᶜ, π v * ((pNum : ℝ) ^ 2 / (gammaDen : ℝ) ^ 2)) := by
          rw [← Finset.sum_add_sum_compl S (fun v => π v * vecNormSq (fTilde v))]
          congr 1
          · refine Finset.sum_congr rfl fun v hv => by rw [hvec_eq v, if_pos hv]
          · refine Finset.sum_congr rfl fun v hv => by
              rw [hvec_eq v, if_neg (Finset.mem_compl.mp hv)]
      _ = π.measure S * ((qNum : ℝ) ^ 2 / (gammaDen : ℝ) ^ 2) +
          π.measure Sᶜ * ((pNum : ℝ) ^ 2 / (gammaDen : ℝ) ^ 2) := by
          simp [ProbMeasure.measure, ← Finset.sum_mul]
      _ = ((pNum : ℝ) * (qNum : ℝ)) / (gammaDen : ℝ) ^ 2 := by
          rw [hpiS, hpiSc]
          have htot_eq : (d.piTotal : ℝ) = (pNum : ℝ) + (qNum : ℝ) := by exact_mod_cast hpq.symm
          field_simp [ne_of_gt htot_pos, ne_of_gt hD_pos]
          rw [htot_eq]; ring
  have hnorm_pos : 0 < normSq π fTilde := by
    rw [hnorm_eq]
    have hp_r : (0 : ℝ) < pNum := by exact_mod_cast hp_pos
    have hq_r : (0 : ℝ) < qNum := by exact_mod_cast hq_pos
    positivity
  have hbal3 : IsBalanced π (3 * d.effKappa) f := by
    refine isBalanced_normalizeEmbed π hcent hnorm_pos fun v => ?_
    rw [hvec_eq v, hnorm_eq]
    have hp_r : (0 : ℝ) < pNum := by exact_mod_cast hp_pos
    have hq_r : (0 : ℝ) < qNum := by exact_mod_cast hq_pos
    split_ifs with hv
    · have heq : ((qNum : ℝ) ^ 2 / (gammaDen : ℝ) ^ 2) /
          ((pNum : ℝ) * (qNum : ℝ) / (gammaDen : ℝ) ^ 2) = (qNum : ℝ) / (pNum : ℝ) := by
        field_simp [ne_of_gt hp_r, ne_of_gt hq_r, ne_of_gt hD_pos]
      rw [heq]; exact hratio1
    · have heq : ((pNum : ℝ) ^ 2 / (gammaDen : ℝ) ^ 2) /
          ((pNum : ℝ) * (qNum : ℝ) / (gammaDen : ℝ) ^ 2) = (pNum : ℝ) / (qNum : ℝ) := by
        field_simp [ne_of_gt hp_r, ne_of_gt hq_r, ne_of_gt hD_pos]
      rw [heq]; exact hratio2
  have hbal_target : IsBalanced π (8 * d.effKappa / (d.ε / 32)) f := by
    refine ⟨hbal3.1, fun v => (hbal3.2 v).trans ?_⟩
    have heps_pos : 0 < d.ε := h.eps_pos_real
    have heps_le : d.ε ≤ 1 := dsd_eps_le_one h
    have heff_pos : 0 < d.effKappa := dsd_effKappa_pos h
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hcost : embedCost G c f ≤ 12 * d.effKappa * (d.m : ℝ) * cBar G c := by
    have hle := embedCost_le_of_vecNormSq G c hbal3.2
    linarith
  refine ⟨hden, by simp [y, trivialSolveOutput], hk_eq, hlen_pairs, hgamma, hcent, hnorm_pos,
    hbal3, hbal_target, hcost⟩

/-- **DAG Circulation Vanishing**: if a topological ordering `comp : Fin n → ℕ` strictly increases
along every arc `e`, then every circulation `x ∈ Circulations G c` is identically `0`. -/
theorem circulation_eq_zero_of_dag {n m : ℕ} (G : MathDigraph n m) (c : Capacities G)
    (comp : Fin n → ℕ) (hdag : ∀ e : Fin m, comp (G.tail e) < comp (G.head e))
    {x : Fin m → ℝ} (hx : x ∈ Circulations G c) (e : Fin m) :
    x e = 0 := by
  let φ : Fin n → ℝ := fun v => (comp v : ℝ)
  have hsum_zero : ∑ a : Fin m, x a * (φ (G.head a) - φ (G.tail a)) = 0 := by
    have h1 : ∑ a : Fin m, x a * (φ (G.head a) - φ (G.tail a)) =
        (∑ a : Fin m, x a * φ (G.head a)) - (∑ a : Fin m, x a * φ (G.tail a)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    have h2 : ∑ a : Fin m, x a * φ (G.head a) = ∑ v : Fin n, φ v * G.inFlow x v := by
      rw [← G.sum_inFlow_mul x φ]
    have h3 : ∑ a : Fin m, x a * φ (G.tail a) = ∑ v : Fin n, φ v * G.outFlow x v := by
      rw [← G.sum_outFlow_mul x φ]
    rw [h1, h2, h3]
    have hbal : ∑ v : Fin n, φ v * G.inFlow x v = ∑ v : Fin n, φ v * G.outFlow x v :=
      Finset.sum_congr rfl fun v _ => by rw [hx.balanced v]
    linarith
  have hterm_nn : ∀ a : Fin m, 0 ≤ x a * (φ (G.head a) - φ (G.tail a)) := fun a => by
    have hlt : φ (G.tail a) < φ (G.head a) := by dsimp only [φ]; exact_mod_cast hdag a
    exact mul_nonneg (hx.nonneg a) (by linarith)
  have hterm_zero : x e * (φ (G.head e) - φ (G.tail e)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hterm_nn a).mp hsum_zero e (Finset.mem_univ e)
  have hdiff_pos : 0 < φ (G.head e) - φ (G.tail e) := by
    have hlt : φ (G.tail e) < φ (G.head e) := by dsimp only [φ]; exact_mod_cast hdag e
    linarith
  exact (mul_eq_zero.mp hterm_zero).resolve_right (ne_of_gt hdiff_pos)

/-- **DAG Edge-Case Dispatch (`THEORY.md` §4.5)**: when `E_in = ∅` (all arcs go strictly forward
across SCCs), `trivialSolveOutput` with `γHat = 0` satisfies `SpectralSolveInput.accepts`. -/
theorem dag_trivialSolve_accepts (x : SpectralSolveInput)
    (comp : Fin x.1.n → ℕ)
    (hdag : ∀ e : Fin x.1.m, comp (x.1.tail e) < comp (x.1.head e)) :
    SpectralSolveInput.accepts x
      (trivialSolveOutput x.1.n x.1.piTotal 0 1 (List.ofFn x.1.piNum)) := by
  let d := x.1
  have h := x.2
  let y := trivialSolveOutput d.n d.piTotal 0 1 (List.ofFn d.piNum)
  have hsp := trivialSolveOutput_spec h 0 1 Nat.one_pos
  obtain ⟨hden, hlen1, hk1, hlen2, hgam, hcent, hnorm, _, hbal, _⟩ := hsp
  have hcost0 : embedCost d.toDigraph (d.toCapacities h)
      (normalizeEmbed (d.toMeasure h)
        (Output.embedding (n := d.n) (k := Output.embedDim y) y)) = 0 := by
    apply le_antisymm _ (embedCost_nonneg _ _ _)
    refine embedCost_le _ _ _ fun flow hflow => ?_
    have hsum0 : ∑ e : Fin d.m, flow e *
        sqDist (normalizeEmbed (d.toMeasure h)
          (Output.embedding (n := d.n) (k := Output.embedDim y) y))
          (d.toDigraph.tail e) (d.toDigraph.head e) = 0 :=
      Finset.sum_eq_zero fun e _ => by
        rw [circulation_eq_zero_of_dag d.toDigraph (d.toCapacities h) comp hdag hflow e, zero_mul]
    linarith
  refine ⟨hden, hlen1, by rw [hk1], hlen2, hcent, hnorm, hbal, ?_, ?_⟩
  · rw [hcost0, hgam]; norm_num
  · rw [hgam]
    have h1 : 0 ≤ (1 + d.ε) * d.targetGamma h :=
      mul_nonneg (by linarith [h.eps_pos_real]) h.targetGamma_nonneg
    have h2 : 0 < d.δ := h.delta_pos_real
    linarith

/-! ## 3. Exact MMWU–Sketch Equivalence and Abstract MMWU Feasibility Loop -/

private theorem exp_smul_idem_mul_idem {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP_herm : P.IsHermitian) (hP_idem : P * P = P) (c : ℝ) :
    NormedSpace.exp (c • P) * P = Real.exp c • P := by
  let U : Matrix (Fin n) (Fin n) ℝ := hP_herm.eigenvectorUnitary
  let Uu : (Matrix (Fin n) (Fin n) ℝ)ˣ := Unitary.toUnits hP_herm.eigenvectorUnitary
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
  have hUsU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hspec : P = U * Matrix.diagonal hP_herm.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hP_herm.spectral_theorem
  have heig01 : ∀ i : Fin n, hP_herm.eigenvalues i = 0 ∨ hP_herm.eigenvalues i = 1 := by
    have hP2 : P * P = U * Matrix.diagonal (fun i => (hP_herm.eigenvalues i) ^ 2) * star U := by
      conv_lhs => rw [hspec]
      calc U * Matrix.diagonal hP_herm.eigenvalues * star U *
              (U * Matrix.diagonal hP_herm.eigenvalues * star U)
          = U * Matrix.diagonal hP_herm.eigenvalues * (star U * U) *
              Matrix.diagonal hP_herm.eigenvalues * star U := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal hP_herm.eigenvalues * Matrix.diagonal hP_herm.eigenvalues) *
              star U := by rw [hUsU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => (hP_herm.eigenvalues i) ^ 2) * star U := by
              rw [Matrix.diagonal_mul_diagonal]
              have hfun : (fun i => hP_herm.eigenvalues i * hP_herm.eigenvalues i) =
                  (fun i => (hP_herm.eigenvalues i) ^ 2) := funext fun i => (sq _).symm
              rw [hfun]
    have hdiag : Matrix.diagonal (fun i => (hP_herm.eigenvalues i) ^ 2) =
        Matrix.diagonal hP_herm.eigenvalues := by
      have h1 : star U * (P * P) * U = star U * P * U := by rw [hP_idem]
      rw [hP2] at h1
      conv_rhs at h1 => rw [hspec]
      simp only [← Matrix.mul_assoc, hUsU, Matrix.one_mul] at h1
      have h2 := congrArg (fun M => M) h1
      have hL : (Matrix.diagonal (fun i => (hP_herm.eigenvalues i) ^ 2) * star U) * U =
          Matrix.diagonal (fun i => (hP_herm.eigenvalues i) ^ 2) := by
        rw [Matrix.mul_assoc, hUsU, Matrix.mul_one]
      have hR : (Matrix.diagonal hP_herm.eigenvalues * star U) * U =
          Matrix.diagonal hP_herm.eigenvalues := by
        rw [Matrix.mul_assoc, hUsU, Matrix.mul_one]
      rwa [hL, hR] at h2
    intro i
    have hi : (hP_herm.eigenvalues i) ^ 2 = hP_herm.eigenvalues i := by
      have := congr_fun (congr_fun hdiag i) i
      simpa [Matrix.diagonal_apply] using this
    have hfac : hP_herm.eigenvalues i * (hP_herm.eigenvalues i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  have hcP : c • P = (Uu : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal (fun i => c * hP_herm.eigenvalues i) *
      ((Uu⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ) := by
    conv_lhs => rw [hspec]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    rfl
  have hexp_cP : NormedSpace.exp (c • P) =
      U * Matrix.diagonal (fun i => Real.exp (c * hP_herm.eigenvalues i)) * star U := by
    rw [hcP, Matrix.exp_units_conj Uu, Matrix.exp_diagonal]
    have hdiag_exp : NormedSpace.exp (fun i : Fin n => c * hP_herm.eigenvalues i) =
        fun i : Fin n => Real.exp (c * hP_herm.eigenvalues i) := by
      rw [Pi.exp_def]
      funext i; rw [← Real.exp_eq_exp_ℝ]
    rw [hdiag_exp]; rfl
  calc NormedSpace.exp (c • P) * P
      = (U * Matrix.diagonal (fun i => Real.exp (c * hP_herm.eigenvalues i)) * star U) *
          (U * Matrix.diagonal hP_herm.eigenvalues * star U) := by rw [hexp_cP, ← hspec]
    _ = U * Matrix.diagonal (fun i => Real.exp (c * hP_herm.eigenvalues i)) * (star U * U) *
          Matrix.diagonal hP_herm.eigenvalues * star U := by simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i => Real.exp (c * hP_herm.eigenvalues i)) *
          Matrix.diagonal hP_herm.eigenvalues) * star U := by
          rw [hUsU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => Real.exp c * hP_herm.eigenvalues i) * star U := by
          rw [Matrix.diagonal_mul_diagonal]
          have hfun : (fun i => Real.exp (c * hP_herm.eigenvalues i) * hP_herm.eigenvalues i) =
              (fun i => Real.exp c * hP_herm.eigenvalues i) := by
            funext i
            rcases heig01 i with h0 | h1
            · simp [h0]
            · simp [h1]
          rw [hfun]
    _ = Real.exp c • (U * Matrix.diagonal hP_herm.eigenvalues * star U) := by
          rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]; rfl
    _ = Real.exp c • P := by rw [← hspec]

/-- **Exact MMWU–Sketch State Equivalence**: the normalized Gram matrix of the shifted
exponential `B* = exp((η/2) ∑_{s < t} (P_U - M_s)) * P_U` (as approximated by `SketchMath`)
is IDENTICAL to the projected Gibbs state `Q_t = (W_t.trace)⁻¹ • W_t` of `MMWU.mmwu_regret`. -/
theorem mmwuQ_eq_sketchQ {n T : ℕ} {P_U : Matrix (Fin n) (Fin n) ℝ}
    (hP_herm : P_U.IsHermitian) (hP_idem : P_U * P_U = P_U)
    (M : Fin T → Matrix (Fin n) (Fin n) ℝ)
    (hM_herm : ∀ s, (M s).IsHermitian)
    (hM_proj : ∀ s, P_U * M s * P_U = M s)
    (η : ℝ) (t : Fin T) :
    let idx := Finset.univ.filter (fun s : Fin T => s.val < t.val)
    let W := P_U * NormedSpace.exp ((-η) • ∑ s ∈ idx, M s) * P_U
    let Q_mmwu := (W.trace)⁻¹ • W
    let C := (η / 2) • ∑ s ∈ idx, (P_U - M s)
    let Bstar := NormedSpace.exp C * P_U
    let Q_sketch := (frobSq Bstar)⁻¹ • (Bstar * Bstarᵀ)
    Q_sketch = Q_mmwu := by
  intro idx W Q_mmwu C Bstar Q_sketch
  set S : Matrix (Fin n) (Fin n) ℝ := ∑ s ∈ idx, M s
  have hS_herm : S.IsHermitian := isSelfAdjoint_sum _ fun s _ => hM_herm s
  have hS_symm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS_herm
  have hP_symm : P_U.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP_herm
  have hPS : P_U * S = S := by
    simp only [S, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    calc P_U * M s = P_U * (P_U * M s * P_U) := by rw [hM_proj s]
      _ = (P_U * P_U) * M s * P_U := by simp only [Matrix.mul_assoc]
      _ = P_U * M s * P_U := by rw [hP_idem]
      _ = M s := hM_proj s
  have hSP : S * P_U = S := by
    simp only [S, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    calc M s * P_U = (P_U * M s * P_U) * P_U := by rw [hM_proj s]
      _ = P_U * M s * (P_U * P_U) := by simp only [Matrix.mul_assoc]
      _ = P_U * M s * P_U := by rw [hP_idem]
      _ = M s := hM_proj s
  have hcomm_PS : Commute P_U S := by
    change P_U * S = S * P_U; rw [hPS, hSP]
  have hcard : idx.card = t.val := by
    have hbij : idx = (Finset.range t.val).attach.map
        ⟨fun i => ⟨i.1, lt_trans (Finset.mem_range.mp i.2) t.isLt⟩,
          fun a b hab => Subtype.ext (by simpa [Fin.ext_iff] using hab)⟩ := by
      ext s
      simp only [idx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Function.Embedding.coeFn_mk, Fin.ext_iff, true_and, Subtype.exists]
      constructor
      · intro hs; exact ⟨s.val, Finset.mem_range.mpr hs, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact Finset.mem_range.mp ha
    rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
  set c : ℝ := η * (t.val : ℝ) / 2
  have hC_eq : C = c • P_U + (-η / 2) • S := by
    change (η / 2) • ∑ s ∈ idx, (P_U - M s) = _
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub,
      smul_smul]
    have h1 : (η / 2) * (t.val : ℝ) = c := by ring
    rw [h1, sub_eq_add_neg, ← neg_smul]
    congr 1
    rw [show -(η / 2) = -η / 2 by ring]
  have hcomm_terms : Commute (c • P_U) ((-η / 2) • S) :=
    (hcomm_PS.smul_left c).smul_right (-η / 2)
  have hBstar_eq : Bstar = Real.exp c • (NormedSpace.exp ((-η / 2) • S) * P_U) := by
    change NormedSpace.exp C * P_U = _
    rw [hC_eq, Matrix.exp_add_of_commute _ _ hcomm_terms]
    have hcomm_e : Commute (NormedSpace.exp (c • P_U)) (NormedSpace.exp ((-η / 2) • S)) :=
      hcomm_terms.exp_left.exp_right
    rw [hcomm_e.eq, Matrix.mul_assoc, exp_smul_idem_mul_idem hP_herm hP_idem c, Matrix.mul_smul]
  set Ehalf : Matrix (Fin n) (Fin n) ℝ := NormedSpace.exp ((-η / 2) • S)
  have hEhalf_symm : Ehalf.IsSymm := by
    refine Matrix.IsSymm.exp ?_
    rw [Matrix.IsSymm, Matrix.transpose_smul, hS_symm.eq]
  have hcomm_PE : Commute P_U Ehalf := (hcomm_PS.smul_right (-η / 2)).exp_right
  have hEhalf_sq : Ehalf * Ehalf = NormedSpace.exp ((-η) • S) := by
    have hcomm_self : Commute ((-η / 2) • S) ((-η / 2) • S) := Commute.refl _
    rw [← Matrix.exp_add_of_commute _ _ hcomm_self, ← add_smul]
    congr 2; ring
  have hBBt : Bstar * Bstarᵀ = (Real.exp c) ^ 2 • W := by
    rw [hBstar_eq, Matrix.transpose_smul, Matrix.transpose_mul, hP_symm.eq, hEhalf_symm.eq,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
    congr 1
    calc Ehalf * P_U * (P_U * Ehalf)
        = (P_U * Ehalf) * (P_U * Ehalf) := by rw [← hcomm_PE.eq]
      _ = (P_U * Ehalf) * (Ehalf * P_U) := congrArg ((P_U * Ehalf) * ·) hcomm_PE.eq
      _ = P_U * (Ehalf * Ehalf) * P_U := by simp only [Matrix.mul_assoc]
      _ = W := by rw [hEhalf_sq]
  have hfrob : frobSq Bstar = (Real.exp c) ^ 2 * W.trace := by
    rw [frobSq_eq_trace_mul_transpose, hBBt, Matrix.trace_smul, smul_eq_mul]
  have hexp_ne : (Real.exp c) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (Real.exp_pos c))
  dsimp only [Q_sketch, Q_mmwu]
  rw [hfrob, hBBt, smul_smul, mul_inv, mul_comm ((Real.exp c) ^ 2)⁻¹, mul_assoc,
    inv_mul_cancel₀ hexp_ne, mul_one]

/-- `projU π ≠ 0` whenever `2 ≤ n`. -/
theorem projU_ne_zero {n : ℕ} (hn : 2 ≤ n) (π : ProbMeasure n) : projU π ≠ 0 := by
  intro h0
  have htr : (projU π).trace = (n : ℝ) - 1 := by
    unfold projU
    rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply]
    calc ∑ v : Fin n, Real.sqrt (π v) * Real.sqrt (π v)
        = ∑ v : Fin n, π v :=
            Finset.sum_congr rfl fun v _ => Real.mul_self_sqrt (le_of_lt (π.pos v))
      _ = 1 := π.sum_eq_one
  rw [h0, Matrix.trace_zero] at htr
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

/-- `M̃_{x,d}` satisfies `P_U M̃_{x,d} P_U = M̃_{x,d}`. -/
theorem regLossMatrix_projU {n m : ℕ} (G : MathDigraph n m) (π : ProbMeasure n)
    (σ ε₀ κ : ℝ) (x : Fin m → ℝ) (d : Fin n → ℝ) :
    projU π * regLossMatrix G π σ ε₀ κ x d * projU π = regLossMatrix G π σ ε₀ κ x d := by
  unfold regLossMatrix
  calc projU π * (projU π * rawLossMatrix G π σ ε₀ κ x d * projU π) * projU π
      = (projU π * projU π) * rawLossMatrix G π σ ε₀ κ x d * (projU π * projU π) := by
        simp only [Matrix.mul_assoc]
    _ = projU π * rawLossMatrix G π σ ε₀ κ x d * projU π := by rw [projU_mul_self]

/-- `M̃_{x,d}` satisfies `M̃_{x,d}² ⪯ I` (the operator-norm hypothesis of `MMWU.mmwu_regret`). -/
theorem regLossMatrix_sq_le_one {n m : ℕ} (G : MathDigraph n m) (π : ProbMeasure n)
    {σ ε₀ κ : ℝ} (hσ : 0 < σ) (hε₀ : 0 ≤ ε₀) (hκ : 0 < κ)
    {x : Fin m → ℝ} {d : Fin n → ℝ} (hx : ∀ e, 0 ≤ x e) (hd : ∀ v, 0 ≤ d v) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) -
      regLossMatrix G π σ ε₀ κ x d * regLossMatrix G π σ ε₀ κ x d).PosSemidef := by
  have hM_psd := regLossMatrix_posSemidef G π hσ hε₀ hκ hx hd
  have hM_le_P := regLossMatrix_le_projU G π hσ hε₀ hκ hx hd
  have h1mP : ((1 : Matrix (Fin n) (Fin n) ℝ) - projU π).PosSemidef := by
    have heq : (1 : Matrix (Fin n) (Fin n) ℝ) - projU π =
        (1 - projU π)ᴴ * (1 - projU π) := by
      have hP_h := projU_isHermitian π
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_h.eq,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, projU_mul_self]
      abel
    rw [heq]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hlo : ((1 : Matrix (Fin n) (Fin n) ℝ) + regLossMatrix G π σ ε₀ κ x d).PosSemidef :=
    Matrix.PosSemidef.one.add hM_psd
  have hhi : ((1 : Matrix (Fin n) (Fin n) ℝ) - regLossMatrix G π σ ε₀ κ x d).PosSemidef := by
    have heq : (1 : Matrix (Fin n) (Fin n) ℝ) - regLossMatrix G π σ ε₀ κ x d =
        ((1 : Matrix (Fin n) (Fin n) ℝ) - projU π) + (projU π - regLossMatrix G π σ ε₀ κ x d) := by
      abel
    rw [heq]
    exact h1mP.add hM_le_P
  exact one_sub_sq_posSemidef_of_bounds hM_psd.1 hlo hhi

/-- **MMWU Infeasibility Certificate (`THEORY.md` §4.3)**:
If `T ≥ 32 ln n / ε₀²` rounds of MMWU with step `η = ε₀ / 4` all return pairs
`(x_t, d_t) ∈ IsInDomainD G c` whose projected Gibbs payoff satisfies
`⟨M̃_{x_t, d_t}, Q_t⟩ ≥ 1/2 + (5/8) ε₀`, then `σ ≤ gammaKappa G π c κ`. -/
theorem mmwu_infeasible_of_all_high_payoff {n m T : ℕ} (hn : 2 ≤ n) (hT : 0 < T)
    (G : MathDigraph n m) (π : ProbMeasure n) (c : Capacities G)
    {σ ε₀ κ : ℝ} (hσ : 0 < σ) (hε₀ : 0 < ε₀) (hκ : 1 ≤ κ)
    (hfeas : ∀ v : Fin n, π v ≤ κ / (1 + κ))
    (hT_ge : 32 * Real.log (n : ℝ) / ε₀ ^ 2 ≤ (T : ℝ))
    (xs : Fin T → Fin m → ℝ) (ds : Fin T → Fin n → ℝ)
    (hdom : ∀ t : Fin T, IsInDomainD G c (xs t) (ds t))
    (hpay : ∀ t : Fin T,
      let M : Fin T → Matrix (Fin n) (Fin n) ℝ :=
        fun s => regLossMatrix G π σ ε₀ κ (xs s) (ds s)
      let W : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k =>
        projU π * NormedSpace.exp ((-(ε₀ / 4)) •
          ∑ s ∈ Finset.univ.filter (fun s : Fin T => s.val < k), M s) * projU π
      let Q : Fin T → Matrix (Fin n) (Fin n) ℝ := fun s => ((W s.val).trace)⁻¹ • W s.val
      1 / 2 + (5 / 8 : ℝ) * ε₀ ≤ (M t * Q t).trace) :
    σ ≤ gammaKappa G π c κ := by
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hne : { r : ℝ | ∃ f : Fin n → Fin n → ℝ,
      IsBalanced π κ f ∧ r = embedCost G c f }.Nonempty := by
    obtain ⟨f0, hf0⟩ := (exists_isBalanced_iff π hκ).mpr ⟨hn, hfeas⟩
    exact ⟨embedCost G c f0, f0, hf0, rfl⟩
  unfold gammaKappa
  refine le_csInf hne ?_
  rintro r ⟨fStar, hfBal, rfl⟩
  by_contra hlt
  push Not at hlt
  have hfCost : embedCost G c fStar ≤ σ := le_of_lt hlt
  let M : Fin T → Matrix (Fin n) (Fin n) ℝ :=
    fun s => regLossMatrix G π σ ε₀ κ (xs s) (ds s)
  let QStar : Matrix (Fin n) (Fin n) ℝ := piSqrt π * gramMatrix fStar * piSqrt π
  let F : Matrix (Fin n) (Fin n) ℝ := Matrix.of fStar
  have hgram_eq : gramMatrix fStar = F * Fᵀ := by
    ext u v; simp [gramMatrix, F, Matrix.mul_apply]
  have hQ_psd : QStar.PosSemidef := by
    have heq : QStar = ((piSqrt π * F)ᴴ)ᴴ * (piSqrt π * F)ᴴ := by
      have hsym : (piSqrt π)ᵀ = piSqrt π := Matrix.diagonal_transpose _
      have hH : (piSqrt π * F)ᴴ = Fᵀ * piSqrt π := by
        change (piSqrt π * F)ᵀ = Fᵀ * piSqrt π
        rw [Matrix.transpose_mul, hsym]
      rw [Matrix.conjTranspose_conjTranspose, hH]
      dsimp only [QStar]
      rw [hgram_eq]
      simp only [Matrix.mul_assoc]
    rw [heq]
    exact Matrix.posSemidef_conjTranspose_mul_self (piSqrt π * F)ᴴ
  have hQ_tr : QStar.trace = 1 := by
    have htr : QStar.trace = normSq π fStar := by
      simp only [QStar, normSq, vecNormSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        piSqrt, Matrix.diagonal_apply, gramMatrix, Matrix.of_apply]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_eq_single v]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single v]
        · simp only [↓reduceIte]
          have hsq : Real.sqrt (π v) * Real.sqrt (π v) = π v :=
            Real.mul_self_sqrt (le_of_lt (π.pos v))
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          calc Real.sqrt (π v) * (fStar v j * fStar v j) * Real.sqrt (π v)
              = (Real.sqrt (π v) * Real.sqrt (π v)) * (fStar v j) ^ 2 := by ring
            _ = π v * (fStar v j) ^ 2 := by rw [hsq]
        · intro u _ huv; simp [Ne.symm huv]
        · intro hv; exact absurd (Finset.mem_univ v) hv
      · intro u _ huv; simp [huv]
      · intro hv; exact absurd (Finset.mem_univ v) hv
    rw [htr, hfBal.1.2]
  have hfeas_t : ∀ t : Fin T, projU π * QStar * projU π = QStar ∧
      (M t * QStar).trace ≤ 1 / 2 + ε₀ / 4 := fun t => by
    have hb := regLossMatrix_feasible_bound G π c hσ (le_of_lt hε₀) hκ_pos (hdom t) hfBal hfCost
    exact ⟨hb.1, hb.2.2.1.trans hb.2.2.2⟩
  have hQ_proj : projU π * QStar * projU π = QStar := (hfeas_t ⟨0, hT⟩).1
  have hreg := mmwu_regret hT (projU_isHermitian π) (projU_mul_self π) (projU_ne_zero hn π) M
    (fun s => (regLossMatrix_posSemidef G π hσ (le_of_lt hε₀) hκ_pos
      (hdom s).circ.nonneg (hdom s).d_nonneg).1)
    (fun s => regLossMatrix_projU G π σ ε₀ κ (xs s) (ds s))
    (fun s => regLossMatrix_sq_le_one G π hσ (le_of_lt hε₀) hκ_pos
      (hdom s).circ.nonneg (hdom s).d_nonneg)
    (by linarith : 0 < ε₀ / 4) hQ_psd hQ_tr hQ_proj
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hlhs : 1 / 2 + (5 / 8 : ℝ) * ε₀ ≤
      (1 / (T : ℝ)) * ∑ t : Fin T, (M t * (((projU π * NormedSpace.exp ((-(ε₀ / 4)) •
        ∑ s ∈ Finset.univ.filter (fun s : Fin T => s.val < t.val), M s) * projU π).trace)⁻¹ •
        (projU π * NormedSpace.exp ((-(ε₀ / 4)) •
        ∑ s ∈ Finset.univ.filter (fun s : Fin T => s.val < t.val), M s) * projU π))).trace := by
    have hsum : (T : ℝ) * (1 / 2 + (5 / 8 : ℝ) * ε₀) ≤
        ∑ t : Fin T, (M t * (((projU π * NormedSpace.exp ((-(ε₀ / 4)) •
          ∑ s ∈ Finset.univ.filter (fun s : Fin T => s.val < t.val), M s) * projU π).trace)⁻¹ •
          (projU π * NormedSpace.exp ((-(ε₀ / 4)) •
          ∑ s ∈ Finset.univ.filter (fun s : Fin T => s.val < t.val), M s) * projU π))).trace := by
      calc (T : ℝ) * (1 / 2 + (5 / 8 : ℝ) * ε₀)
          = ∑ _t : Fin T, (1 / 2 + (5 / 8 : ℝ) * ε₀) := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum fun t _ => hpay t
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (T : ℝ))
    have hsimp : (1 / (T : ℝ)) * ((T : ℝ) * (1 / 2 + (5 / 8 : ℝ) * ε₀)) =
        1 / 2 + (5 / 8 : ℝ) * ε₀ := by field_simp [ne_of_gt hT_pos]
    linarith
  have hrhs_star : (1 / (T : ℝ)) * ∑ t : Fin T, (M t * QStar).trace ≤ 1 / 2 + ε₀ / 4 := by
    have hsum : ∑ t : Fin T, (M t * QStar).trace ≤ (T : ℝ) * (1 / 2 + ε₀ / 4) := by
      calc ∑ t : Fin T, (M t * QStar).trace
          ≤ ∑ _t : Fin T, (1 / 2 + ε₀ / 4) := Finset.sum_le_sum fun t _ => (hfeas_t t).2
        _ = (T : ℝ) * (1 / 2 + ε₀ / 4) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (T : ℝ))
    have hsimp : (1 / (T : ℝ)) * ((T : ℝ) * (1 / 2 + ε₀ / 4)) = 1 / 2 + ε₀ / 4 := by
      field_simp [ne_of_gt hT_pos]
    linarith
  have hlog_term : Real.log (n : ℝ) / ((ε₀ / 4) * (T : ℝ)) ≤ ε₀ / 8 := by
    have hηT : 0 < (ε₀ / 4) * (T : ℝ) := mul_pos (by linarith) hT_pos
    rw [div_le_iff₀ hηT]
    have hmul := mul_le_mul_of_nonneg_left hT_ge (by positivity : (0 : ℝ) ≤ ε₀ ^ 2 / 32)
    have hsimp : (ε₀ ^ 2 / 32) * (32 * Real.log (n : ℝ) / ε₀ ^ 2) = Real.log (n : ℝ) := by
      field_simp [ne_of_gt hε₀]
    have hr : (ε₀ ^ 2 / 32) * (T : ℝ) = (ε₀ / 8) * ((ε₀ / 4) * (T : ℝ)) := by ring
    linarith
  linarith

/-- Integer round count `T_mmwu` sufficient for `32 ln n / ε₀² ≤ T_mmwu`
when `ε₀ = eps / (32 U)`. -/
def mmwuRoundCount (n U eps : ℕ) : ℕ :=
  32 * (Nat.clog 2 n + 1) * (32 * U / eps + 1) ^ 2

theorem mmwuRoundCount_pos (n U eps : ℕ) : 0 < mmwuRoundCount n U eps := by
  unfold mmwuRoundCount
  positivity

theorem real_log_le_clog_add_one (n : ℕ) : Real.log (n : ℝ) ≤ (Nat.clog 2 n + 1 : ℕ) := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hpow : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 n) := by
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
    have hlog := Real.log_le_log hn_pos hpow
    rw [Real.log_pow] at hlog
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hnn : (0 : ℝ) ≤ (Nat.clog 2 n : ℝ) := Nat.cast_nonneg _
    push_cast
    nlinarith

theorem mmwuRoundCount_ge {d : DirectedSpectralData} (h : d.Valid) :
    32 * Real.log (d.n : ℝ) / (d.ε / 32) ^ 2 ≤ (mmwuRoundCount d.n d.U d.eps : ℝ) := by
  unfold mmwuRoundCount
  have heps_pos : 0 < d.eps := h.eps_pos
  have he0_pos : 0 < d.ε / 32 := by linarith [h.eps_pos_real]
  have hinv : (d.ε / 32)⁻¹ ≤ ((32 * d.U / d.eps + 1 : ℕ) : ℝ) := by
    have hnat : 32 * d.U < d.eps * (32 * d.U / d.eps + 1) := by
      have := Nat.div_add_mod (32 * d.U) d.eps
      have := Nat.mod_lt (32 * d.U) heps_pos
      nlinarith
    have hreal : (32 * d.U : ℝ) ≤ (d.eps : ℝ) * ((32 * d.U / d.eps + 1 : ℕ) : ℝ) := by
      exact_mod_cast le_of_lt hnat
    have he_eq : d.ε / 32 = (d.eps : ℝ) / (32 * (d.U : ℝ)) := by
      unfold DirectedSpectralData.ε; ring
    rw [he_eq, inv_div, div_le_iff₀ (by exact_mod_cast heps_pos)]
    linarith
  have hsq : ((d.ε / 32) ^ 2)⁻¹ ≤ (((32 * d.U / d.eps + 1 : ℕ) : ℝ)) ^ 2 := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by positivity) hinv 2
  have hlog : Real.log (d.n : ℝ) ≤ ((Nat.clog 2 d.n + 1 : ℕ) : ℝ) := real_log_le_clog_add_one d.n
  push_cast at hlog
  rw [div_eq_mul_inv]
  push_cast
  have h1 : 32 * Real.log (d.n : ℝ) ≤ 32 * ((Nat.clog 2 d.n : ℝ) + 1) := by linarith
  have h2 : 32 * Real.log (d.n : ℝ) * ((d.ε / 32) ^ 2)⁻¹ ≤
      (32 * ((Nat.clog 2 d.n : ℝ) + 1)) * ((d.ε / 32) ^ 2)⁻¹ :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  have h3 : (32 * ((Nat.clog 2 d.n : ℝ) + 1)) * ((d.ε / 32) ^ 2)⁻¹ ≤
      (32 * ((Nat.clog 2 d.n : ℝ) + 1)) * ((32 * d.U / d.eps : ℕ) + 1 : ℝ) ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa [Nat.cast_add, Nat.cast_one] using hsq
  exact h2.trans h3

/-- Witness returned on Outcome 1 of a single MMWU feasibility call at threshold `σ`. -/
structure MMWUWitness {n m : ℕ} (G : MathDigraph n m) (π : ProbMeasure n) (c : Capacities G)
    (σ ε₀ κ : ℝ) where
  k : ℕ
  hk : 1 ≤ k
  fTilde : Fin n → Fin k → ℝ
  centred : IsCentred π fTilde
  norm_pos : 0 < normSq π fTilde
  balanced : IsBalanced π (8 * κ / ε₀) (normalizeEmbed π fTilde)
  cost_le : embedCost G c (normalizeEmbed π fTilde) ≤ (1 + 11 * ε₀) * σ

/-- Combining `SketchMath`'s payoff guarantee (`|(M̃_{x,d} (X_B - Q_t)).trace| ≤ 4 ζ`, `ζ ≤ ε₀/32`)
with `QOLReduction.qol_two_outcome_decoding` produces either:
- **Outcome 1 (`E > 1/2 - (3/2) ε₀`)**: a valid `MMWUWitness G π c σ ε₀ κ`, or
- **Outcome 2 (`E ≤ 1/2 - (3/2) ε₀`)**: a feasible pair `(x, d) ∈ D` with projected Gibbs payoff
  `1/2 + (5/8) ε₀ ≤ (regLossMatrix G π σ ε₀ κ x d * Q_t).trace`. -/
theorem qol_sketch_to_roundStep {n m k : ℕ}
    (G : MathDigraph n m) (π : ProbMeasure n) (c : Capacities G)
    {σ ε₀ ζ κ E : ℝ} (hσ : 0 < σ) (hε₀_pos : 0 < ε₀) (hε₀_le : ε₀ ≤ 1 / 32)
    (hζ_nn : 0 ≤ ζ) (hζ_le : ζ ≤ ε₀ / 32) (hκ : 0 < κ)
    {fHat z : Fin n → Fin k → ℝ} (hfHat_cent : IsCentred π fHat)
    (hfHat_norm : normSq π fHat = 1)
    {x : Fin m → ℝ} {d : Fin n → ℝ} (hxd : IsInDomainD G c x d)
    (Q_g : (Fin n → Fin k → ℝ) → ℝ)
    (hQ_g_upper : ∀ z' : Fin n → Fin k → ℝ,
      Q_g z' ≤ (1 + ε₀ / 4) * embedQuadForm G π σ ε₀ κ x d z')
    (hprimal_weak : ∀ z' : Fin n → Fin k → ℝ,
      (∑ v : Fin n, π v * ∑ j : Fin k, fHat v j * z' v j) - (1 / 2 : ℝ) * Q_g z' ≤
        (1 / 2 : ℝ) * E)
    (hdual_qol : ∀ (x' : Fin m → ℝ) (d' : Fin n → ℝ), IsInDomainD G c x' d' →
      (1 / 2 : ℝ) * E ≤
        (1 + ε₀ / 4) *
          ((∑ v : Fin n, π v * ∑ j : Fin k, fHat v j * z v j) -
            (1 / 2 : ℝ) *
              (normSq π z +
                (1 - ε₀ / 4) * (embedQuadForm G π σ ε₀ κ x' d' z - normSq π z))) +
        ε₀ / 64)
    {Q_t : Matrix (Fin n) (Fin n) ℝ}
    (hsketch : |(regLossMatrix G π σ ε₀ κ x d *
        (piSqrt π * gramMatrix fHat * piSqrt π - Q_t)).trace| ≤ 4 * ζ) :
    (E ≤ 1 / 2 - (3 / 2 : ℝ) * ε₀ →
      1 / 2 + (5 / 8 : ℝ) * ε₀ ≤ (regLossMatrix G π σ ε₀ κ x d * Q_t).trace) ∧
    (1 / 2 - (3 / 2 : ℝ) * ε₀ < E →
      let fTilde : Fin n → Fin k → ℝ := fun v j => z v j - ∑ u : Fin n, π u * z u j
      IsCentred π fTilde ∧ 0 < normSq π fTilde ∧
      IsBalanced π (8 * κ / ε₀) (normalizeEmbed π fTilde) ∧
      embedCost G c (normalizeEmbed π fTilde) ≤ (1 + 11 * ε₀) * σ) := by
  have hqol := qol_two_outcome_decoding G π c hσ hε₀_pos hε₀_le (by linarith : ζ ≤ ε₀ / 4) hκ
    hfHat_cent (by linarith : 1 - ζ ≤ normSq π fHat) (by linarith : normSq π fHat ≤ 1 + ζ)
    hxd Q_g hQ_g_upper hprimal_weak hdual_qol
  constructor
  · intro hE_le
    have hH := hqol.1 hE_le
    set XF := piSqrt π * gramMatrix fHat * piSqrt π
    have hPXP : projU π * XF * projU π = XF := by
      rw [projU_mul_piSqrt_gram_eq π hfHat_cent, piSqrt_gram_mul_projU_eq π hfHat_cent]
    have htr_eq : (regLossMatrix G π σ ε₀ κ x d * XF).trace =
        (compressedLoss G π σ ε₀ κ x d * gramMatrix fHat).trace := by
      unfold regLossMatrix rawLossMatrix
      calc (projU π * (piInvSqrt π * compressedLoss G π σ ε₀ κ x d * piInvSqrt π) *
              projU π * XF).trace
          = (projU π * ((piInvSqrt π * compressedLoss G π σ ε₀ κ x d * piInvSqrt π) *
              projU π * XF)).trace := by simp only [Matrix.mul_assoc]
        _ = (((piInvSqrt π * compressedLoss G π σ ε₀ κ x d * piInvSqrt π) *
              projU π * XF) * projU π).trace := Matrix.trace_mul_comm _ _
        _ = (piInvSqrt π * compressedLoss G π σ ε₀ κ x d * piInvSqrt π *
              (projU π * XF * projU π)).trace := by simp only [Matrix.mul_assoc]
        _ = (piInvSqrt π * compressedLoss G π σ ε₀ κ x d * piInvSqrt π * XF).trace := by
              rw [hPXP]
        _ = (piInvSqrt π * (compressedLoss G π σ ε₀ κ x d * piInvSqrt π * XF)).trace := by
              simp only [Matrix.mul_assoc]
        _ = ((compressedLoss G π σ ε₀ κ x d * piInvSqrt π * XF) * piInvSqrt π).trace :=
              Matrix.trace_mul_comm _ _
        _ = (compressedLoss G π σ ε₀ κ x d * (piInvSqrt π * XF * piInvSqrt π)).trace := by
              simp only [Matrix.mul_assoc]
        _ = (compressedLoss G π σ ε₀ κ x d * gramMatrix fHat).trace := by
              congr 2
              simp only [XF, ← Matrix.mul_assoc, piInvSqrt_mul_piSqrt, Matrix.one_mul]
              rw [Matrix.mul_assoc, piSqrt_mul_piInvSqrt, Matrix.mul_one]
    have hdiff : (regLossMatrix G π σ ε₀ κ x d * (XF - Q_t)).trace =
        (regLossMatrix G π σ ε₀ κ x d * XF).trace - (regLossMatrix G π σ ε₀ κ x d * Q_t).trace := by
      rw [Matrix.mul_sub, Matrix.trace_sub]
    rw [hdiff, htr_eq] at hsketch
    have hab := abs_le.mp hsketch
    linarith
  · intro hE_gt
    exact hqol.2 hE_gt

/-- Abstract per-round MMWU feasibility oracle outcome at round `t` with history `(xs, ds)`. -/
inductive MMWURoundOutcome {n m : ℕ} (G : MathDigraph n m) (π : ProbMeasure n) (c : Capacities G)
    (σ ε₀ κ : ℝ) (t : ℕ) (xs : Fin t → Fin m → ℝ) (ds : Fin t → Fin n → ℝ) where
  | witness (w : MMWUWitness G π c σ ε₀ κ)
  | loss (x : Fin m → ℝ) (d : Fin n → ℝ)
      (hdom : IsInDomainD G c x d)
      (hpay :
        let M : Fin t → Matrix (Fin n) (Fin n) ℝ :=
          fun s => regLossMatrix G π σ ε₀ κ (xs s) (ds s)
        let W := projU π * NormedSpace.exp ((-(ε₀ / 4)) • ∑ s : Fin t, M s) * projU π
        let Q := (W.trace)⁻¹ • W
        1 / 2 + (5 / 8 : ℝ) * ε₀ ≤ (regLossMatrix G π σ ε₀ κ x d * Q).trace)

/-- Overall outcome of running `T` rounds of the MMWU feasibility loop at threshold `σ`. -/
inductive MMWUFeasResult {n m : ℕ} (G : MathDigraph n m) (π : ProbMeasure n) (c : Capacities G)
    (σ ε₀ κ : ℝ) where
  | feasible (w : MMWUWitness G π c σ ε₀ κ)
  | infeasible (hcert : σ ≤ gammaKappa G π c κ)

/-- Execute `t` rounds of an abstract MMWU round oracle, accumulating history `(xs, ds)` until
either an `Outcome 1` witness is found or all `t` rounds return `Outcome 2` losses. -/
noncomputable def runMMWURounds {n m : ℕ} (G : MathDigraph n m) (π : ProbMeasure n)
    (c : Capacities G) (σ ε₀ κ : ℝ)
    (step : ∀ (t : ℕ) (xs : Fin t → Fin m → ℝ) (ds : Fin t → Fin n → ℝ),
      MMWURoundOutcome G π c σ ε₀ κ t xs ds) :
    ∀ t : ℕ,
      MMWUWitness G π c σ ε₀ κ ⊕
        { p : (Fin t → Fin m → ℝ) × (Fin t → Fin n → ℝ) //
          (∀ s : Fin t, IsInDomainD G c (p.1 s) (p.2 s)) ∧
          (∀ s : Fin t,
            let M : Fin t → Matrix (Fin n) (Fin n) ℝ :=
              fun r => regLossMatrix G π σ ε₀ κ (p.1 r) (p.2 r)
            let W := projU π * NormedSpace.exp ((-(ε₀ / 4)) •
              ∑ r ∈ Finset.univ.filter (fun r : Fin t => r.val < s.val), M r) * projU π
            let Q := (W.trace)⁻¹ • W
            1 / 2 + (5 / 8 : ℝ) * ε₀ ≤ (M s * Q).trace) }
  | 0 => Sum.inr ⟨⟨Fin.elim0, Fin.elim0⟩, fun s => Fin.elim0 s, fun s => Fin.elim0 s⟩
  | t + 1 =>
    match runMMWURounds G π c σ ε₀ κ step t with
    | Sum.inl w => Sum.inl w
    | Sum.inr ⟨⟨xs, ds⟩, hdom, hpay⟩ =>
      match step t xs ds with
      | .witness w => Sum.inl w
      | .loss x d hx hpx =>
        let xs' : Fin (t + 1) → Fin m → ℝ := Fin.snoc xs x
        let ds' : Fin (t + 1) → Fin n → ℝ := Fin.snoc ds d
        Sum.inr ⟨⟨xs', ds'⟩,
          fun s => Fin.lastCases (by simpa [xs', ds'] using hx)
            (fun r => by simpa [xs', ds'] using hdom r) s,
          fun s => by
            refine Fin.lastCases ?_ ?_ s
            · -- `s = Fin.last t`: prefix sum equals `∑ r : Fin t, M r`.
              have hsum :
                  (∑ r ∈ Finset.univ.filter (fun r : Fin (t + 1) => r.val < (Fin.last t).val),
                    regLossMatrix G π σ ε₀ κ (xs' r) (ds' r)) =
                  ∑ r : Fin t, regLossMatrix G π σ ε₀ κ (xs r) (ds r) := by
                refine Finset.sum_bij (fun r hr => ⟨r.val, (Finset.mem_filter.mp hr).2⟩)
                  (fun _ _ => Finset.mem_univ _)
                  (fun a _ b _ hab => Fin.ext (by simpa [Fin.ext_iff] using hab))
                  (fun r _ => ⟨r.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩,
                    Fin.ext rfl⟩)
                  (fun r hr => by
                    have hlt : r.val < t := (Finset.mem_filter.mp hr).2
                    have heq : r = (⟨r.val, hlt⟩ : Fin t).castSucc := Fin.ext rfl
                    dsimp only [xs', ds']
                    conv_lhs => rw [heq, Fin.snoc_castSucc, Fin.snoc_castSucc])
              dsimp only
              rw [hsum]
              dsimp only [xs', ds']
              rw [Fin.snoc_last, Fin.snoc_last]
              exact hpx
            · -- `s = r.castSucc`: prefix sum matches round `r` of history of length `t`.
              intro r
              have hsum :
                  (∑ u ∈ Finset.univ.filter (fun u : Fin (t + 1) => u.val < r.castSucc.val),
                    regLossMatrix G π σ ε₀ κ (xs' u) (ds' u)) =
                  ∑ u ∈ Finset.univ.filter (fun u : Fin t => u.val < r.val),
                    regLossMatrix G π σ ε₀ κ (xs u) (ds u) := by
                refine Finset.sum_bij
                  (fun u hu => ⟨u.val, lt_trans (Finset.mem_filter.mp hu).2 r.isLt⟩)
                  (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    (Finset.mem_filter.mp hu).2⟩)
                  (fun a _ b _ hab => Fin.ext (by simpa [Fin.ext_iff] using hab))
                  (fun u hu => ⟨u.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    (Finset.mem_filter.mp hu).2⟩, Fin.ext rfl⟩)
                  (fun u hu => by
                    have hlt : u.val < t := lt_trans (Finset.mem_filter.mp hu).2 r.isLt
                    have heq : u = (⟨u.val, hlt⟩ : Fin t).castSucc := Fin.ext rfl
                    dsimp only [xs', ds']
                    conv_lhs => rw [heq, Fin.snoc_castSucc, Fin.snoc_castSucc])
              dsimp only
              rw [hsum]
              dsimp only [xs', ds']
              rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
              exact hpay r⟩

/-- **Abstract MMWU Feasibility Specification (`mmwuFeasible_spec`)**:
Running `T ≥ 32 ln n / ε₀²` rounds either produces a valid `MMWUWitness G π c σ ε₀ κ`
(`embedCost ≤ (1 + 11 ε₀) σ`, `(8 κ / ε₀)`-balanced) or certifies `σ ≤ gammaKappa G π c κ`. -/
noncomputable def mmwuFeasible_spec {n m T : ℕ} (hn : 2 ≤ n) (hT : 0 < T)
    (G : MathDigraph n m) (π : ProbMeasure n) (c : Capacities G)
    {σ ε₀ κ : ℝ} (hσ : 0 < σ) (hε₀ : 0 < ε₀) (hκ : 1 ≤ κ)
    (hfeas : ∀ v : Fin n, π v ≤ κ / (1 + κ))
    (hT_ge : 32 * Real.log (n : ℝ) / ε₀ ^ 2 ≤ (T : ℝ))
    (step : ∀ (t : ℕ) (xs : Fin t → Fin m → ℝ) (ds : Fin t → Fin n → ℝ),
      MMWURoundOutcome G π c σ ε₀ κ t xs ds) :
    MMWUFeasResult G π c σ ε₀ κ :=
  match runMMWURounds G π c σ ε₀ κ step T with
  | Sum.inl w => .feasible w
  | Sum.inr ⟨⟨xs, ds⟩, hdom, hpay⟩ =>
    .infeasible (mmwu_infeasible_of_all_high_payoff hn hT G π c hσ hε₀ hκ hfeas hT_ge xs ds
      hdom hpay)

/-! ## 4. Word-RAM Dyadic-Mantissa Geometric Binary Search (`binarySearch_spec`) -/

/-- Linear mantissa subdivision `B = ⌊16 U / eps⌋ + 1` (so `1 / B ≤ ε / 16`). -/
def sigmaGridB (d : DirectedSpectralData) : ℕ :=
  16 * d.U / d.eps + 1

/-- Exponent cap `P_max = 10 * (⌈log₂ R⌉ + 1)` guaranteeing `(δ / 4) · 2^{P_max} ≥ Upper`. -/
def sigmaGridPMax (d : DirectedSpectralData) : ℕ :=
  10 * (Nat.clog 2 d.R + 1)

/-- Maximum grid index `J_max = P_max * B`. -/
def sigmaGridJMax (d : DirectedSpectralData) : ℕ :=
  sigmaGridPMax d * sigmaGridB d

/-- Exact `ℕ` numerator of grid point `j = e · B + m`: `delta · 2^e · (B + m)`. -/
def sigmaGridNum (d : DirectedSpectralData) (j : ℕ) : ℕ :=
  let B := sigmaGridB d
  d.delta * 2 ^ (j / B) * (B + j % B)

/-- Exact `ℕ` common denominator of grid points: `4 · U · B`. -/
def sigmaGridDen (d : DirectedSpectralData) : ℕ :=
  4 * d.U * sigmaGridB d

/-- Real value of grid point `j`: `σ_j = (δ / 4) · 2^e · (B + m) / B`. -/
noncomputable def sigmaGrid (d : DirectedSpectralData) (j : ℕ) : ℝ :=
  (sigmaGridNum d j : ℝ) / (sigmaGridDen d : ℝ)

/-- Exact `ℕ` numerator for final estimate `γHat = (1 + 11 ε₀) σ_j`. -/
def gammaHatNum (d : DirectedSpectralData) (j : ℕ) : ℕ :=
  (32 * d.U + 11 * d.eps) * sigmaGridNum d j

/-- Exact `ℕ` denominator for final estimate `γHat = (1 + 11 ε₀) σ_j`. -/
def gammaHatDen (d : DirectedSpectralData) : ℕ :=
  32 * d.U * sigmaGridDen d

theorem sigmaGridB_pos (d : DirectedSpectralData) : 0 < sigmaGridB d := by
  unfold sigmaGridB; exact Nat.succ_pos _

theorem sigmaGridJMax_pos (d : DirectedSpectralData) : 0 < sigmaGridJMax d := by
  unfold sigmaGridJMax sigmaGridPMax sigmaGridB
  positivity

theorem sigmaGridDen_pos {d : DirectedSpectralData} (h : d.Valid) : 0 < sigmaGridDen d := by
  unfold sigmaGridDen
  have := h.U_pos; have := sigmaGridB_pos d; positivity

theorem gammaHatDen_pos {d : DirectedSpectralData} (h : d.Valid) : 0 < gammaHatDen d := by
  unfold gammaHatDen
  have := h.U_pos; have := sigmaGridDen_pos h; positivity

theorem sigmaGrid_pos {d : DirectedSpectralData} (h : d.Valid) (j : ℕ) :
    0 < sigmaGrid d j := by
  unfold sigmaGrid sigmaGridNum
  have h1 : 0 < d.delta := h.delta_pos
  have h2 : 0 < sigmaGridB d := sigmaGridB_pos d
  have h3 : 0 < sigmaGridDen d := sigmaGridDen_pos h
  exact div_pos (by exact_mod_cast (by positivity : 0 < d.delta * 2 ^ (j / sigmaGridB d) *
    (sigmaGridB d + j % sigmaGridB d))) (by exact_mod_cast h3)

theorem sigmaGrid_zero {d : DirectedSpectralData} (h : d.Valid) :
    sigmaGrid d 0 = d.δ / 4 := by
  unfold sigmaGrid sigmaGridNum sigmaGridDen DirectedSpectralData.δ
  have hB : (sigmaGridB d : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt (sigmaGridB_pos d)
  have hU : (d.U : ℝ) ≠ 0 := ne_of_gt h.U_pos_real
  simp only [Nat.zero_div, pow_zero, Nat.zero_mod, add_zero, mul_one]
  push_cast
  field_simp [hB, hU]

theorem gammaHat_eq {d : DirectedSpectralData} (h : d.Valid) (j : ℕ) :
    (gammaHatNum d j : ℝ) / (gammaHatDen d : ℝ) = (1 + 11 * (d.ε / 32)) * sigmaGrid d j := by
  unfold gammaHatNum gammaHatDen sigmaGrid DirectedSpectralData.ε
  have hU : (d.U : ℝ) ≠ 0 := ne_of_gt h.U_pos_real
  have hD : (sigmaGridDen d : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt (sigmaGridDen_pos h)
  push_cast
  field_simp [hU, hD]

/-- Step-ratio bound: `sigmaGrid d (j + 1) ≤ (1 + d.ε / 16) * sigmaGrid d j`. -/
theorem sigmaGrid_succ_le {d : DirectedSpectralData} (h : d.Valid) (j : ℕ) :
    sigmaGrid d (j + 1) ≤ (1 + d.ε / 16) * sigmaGrid d j := by
  set B := sigmaGridB d
  have hB_pos : 0 < B := sigmaGridB_pos d
  have hB_r : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
  have hD_pos : (0 : ℝ) < (sigmaGridDen d : ℝ) := by exact_mod_cast sigmaGridDen_pos h
  have hinvB : (1 : ℝ) / (B : ℝ) ≤ d.ε / 16 := by
    have hnat : 16 * d.U < d.eps * B := by
      have := Nat.div_add_mod (16 * d.U) d.eps
      have := Nat.mod_lt (16 * d.U) h.eps_pos
      dsimp only [B, sigmaGridB]
      nlinarith
    have hreal : (16 * d.U : ℝ) ≤ (d.eps : ℝ) * (B : ℝ) := by exact_mod_cast le_of_lt hnat
    unfold DirectedSpectralData.ε
    have hU_rpos := h.U_pos_real
    rw [div_div, div_le_div_iff₀ hB_r (by positivity : (0 : ℝ) < (d.U : ℝ) * 16)]
    linarith
  set e := j / B
  set m := j % B
  have hm_lt : m < B := Nat.mod_lt j hB_pos
  have hj_eq : j = B * e + m := (Nat.div_add_mod j B).symm
  unfold sigmaGrid sigmaGridNum
  dsimp only
  rw [mul_div_assoc', div_le_div_iff_of_pos_right hD_pos]
  by_cases hwrap : m + 1 < B
  · have hdiv1 : (j + 1) / B = e := by
      rw [hj_eq, add_assoc, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt hwrap, add_zero]
    have hmod1 : (j + 1) % B = m + 1 := by
      rw [hj_eq, add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hwrap]
    change ((d.delta * 2 ^ ((j + 1) / B) * (B + (j + 1) % B) : ℕ) : ℝ) ≤
      (1 + d.ε / 16) * ((d.delta * 2 ^ e * (B + m) : ℕ) : ℝ)
    rw [hdiv1, hmod1]
    push_cast
    have hcoeff : (0 : ℝ) ≤ (d.delta : ℝ) * (2 : ℝ) ^ e := by positivity
    have hBm_ge : (B : ℝ) ≤ (B : ℝ) + (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hstep : (B : ℝ) + ((m : ℝ) + 1) ≤ (1 + d.ε / 16) * ((B : ℝ) + (m : ℝ)) := by
      have h1 : 1 ≤ (d.ε / 16) * (B : ℝ) := by rwa [div_le_iff₀ hB_r] at hinvB
      have heps_nn : 0 ≤ d.ε / 16 := by linarith [h.eps_pos_real]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hstep hcoeff
    linarith
  · have hm_eq : m + 1 = B := by omega
    have hj1 : j + 1 = B * (e + 1) := by rw [hj_eq, mul_add, mul_one]; omega
    have hdiv1 : (j + 1) / B = e + 1 := by rw [hj1, Nat.mul_div_cancel_left _ hB_pos]
    have hmod1 : (j + 1) % B = 0 := by rw [hj1, Nat.mul_mod_right]
    change ((d.delta * 2 ^ ((j + 1) / B) * (B + (j + 1) % B) : ℕ) : ℝ) ≤
      (1 + d.ε / 16) * ((d.delta * 2 ^ e * (B + m) : ℕ) : ℝ)
    rw [hdiv1, hmod1]
    push_cast
    have hcoeff : (0 : ℝ) ≤ (d.delta : ℝ) * (2 : ℝ) ^ e := by positivity
    have hm_r : (m : ℝ) = (B : ℝ) - 1 := by
      have : ((m + 1 : ℕ) : ℝ) = (B : ℝ) := by exact_mod_cast hm_eq
      push_cast at this; linarith
    have h1 : 1 ≤ (d.ε / 16) * (B : ℝ) := by rwa [div_le_iff₀ hB_r] at hinvB
    have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_pos
    have heps_nn : 0 ≤ d.ε / 16 := by linarith [h.eps_pos_real]
    have hstep : 2 * (B : ℝ) ≤ (1 + d.ε / 16) * ((B : ℝ) + (m : ℝ)) := by
      rw [hm_r]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hstep hcoeff
    rw [pow_succ]
    linarith

/-- Upper-bracket bound: `sigmaGrid d (sigmaGridJMax d)` exceeds the trivial embedding's
`embedCost` upper bound `12 · effKappa · m · (n + m) · U`. -/
theorem sigmaGrid_JMax_ge {d : DirectedSpectralData} (h : d.Valid) :
    12 * d.effKappa * (d.m : ℝ) * ((d.n + d.m : ℕ) : ℝ) * (d.U : ℝ) ≤
      sigmaGrid d (sigmaGridJMax d) := by
  let B := sigmaGridB d
  let P := sigmaGridPMax d
  have hB_pos : 0 < B := sigmaGridB_pos d
  have hB_r : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
  have hU_r : (0 : ℝ) < (d.U : ℝ) := h.U_pos_real
  have hval : sigmaGrid d (sigmaGridJMax d) = (d.δ / 4) * (2 : ℝ) ^ P := by
    unfold sigmaGrid sigmaGridNum sigmaGridDen sigmaGridJMax DirectedSpectralData.δ
    dsimp only [B, P]
    rw [Nat.mul_div_cancel _ hB_pos, Nat.mul_mod_left]
    push_cast
    have hB_ne : ((sigmaGridB d : ℕ) : ℝ) ≠ 0 := ne_of_gt hB_r
    field_simp [hB_ne, ne_of_gt hU_r]
    ring
  rw [hval]
  have hR_ge4 : 4 ≤ d.R := by unfold DirectedSpectralData.R; omega
  have hR_pow : (d.R : ℝ) ^ 10 ≤ (2 : ℝ) ^ P := by
    have h1 : d.R ≤ 2 ^ (Nat.clog 2 d.R + 1) :=
      (Nat.le_pow_clog (by decide : 1 < 2) d.R).trans
        (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_succ _))
    have h2 : d.R ^ 10 ≤ (2 ^ (Nat.clog 2 d.R + 1)) ^ 10 := Nat.pow_le_pow_left h1 10
    have h3 : (2 ^ (Nat.clog 2 d.R + 1)) ^ 10 = 2 ^ P := by
      unfold P sigmaGridPMax; rw [← pow_mul, mul_comm]
    exact_mod_cast h2.trans_eq h3
  have hnR : (d.n : ℝ) ≤ (d.R : ℝ) := by exact_mod_cast (by unfold DirectedSpectralData.R; omega : d.n ≤ d.R)
  have hmR : (d.m : ℝ) ≤ (d.R : ℝ) := by exact_mod_cast (by unfold DirectedSpectralData.R; omega : d.m ≤ d.R)
  have hnmR : ((d.n + d.m : ℕ) : ℝ) ≤ (d.R : ℝ) := by
    exact_mod_cast (by unfold DirectedSpectralData.R; omega : d.n + d.m ≤ d.R)
  have hUR : (d.U : ℝ) ≤ (d.R : ℝ) := by exact_mod_cast (by unfold DirectedSpectralData.R; omega : d.U ≤ d.R)
  have hR_r4 : (4 : ℝ) ≤ (d.R : ℝ) := by exact_mod_cast hR_ge4
  have hR_nn : (0 : ℝ) ≤ (d.R : ℝ) := by linarith
  have heff : d.effKappa ≤ (d.R : ℝ) ^ 3 := by
    calc d.effKappa ≤ (d.n : ℝ) * (d.U : ℝ) ^ 2 := dsd_effKappa_le h
      _ ≤ (d.R : ℝ) * (d.R : ℝ) ^ 2 :=
          mul_le_mul hnR (pow_le_pow_left₀ (le_of_lt hU_r) hUR 2) (sq_nonneg _) hR_nn
      _ = (d.R : ℝ) ^ 3 := by ring
  have h48 : (48 : ℝ) ≤ (d.R : ℝ) ^ 3 := by
    have : (4 : ℝ) ^ 3 ≤ (d.R : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hR_r4 3
    linarith
  have hdel : 1 / (4 * (d.U : ℝ)) ≤ d.δ / 4 := by
    unfold DirectedSpectralData.δ
    rw [div_div, mul_comm (d.U : ℝ) 4, div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 4 * (d.U : ℝ))]
    exact_mod_cast h.delta_pos
  have hprod : 48 * d.effKappa * (d.m : ℝ) * ((d.n + d.m : ℕ) : ℝ) * (d.U : ℝ) ^ 2 ≤
      (d.R : ℝ) ^ 10 := by
    have hm_nn : (0 : ℝ) ≤ (d.m : ℝ) := Nat.cast_nonneg _
    have hnm_nn : (0 : ℝ) ≤ ((d.n + d.m : ℕ) : ℝ) := Nat.cast_nonneg _
    have heff_nn : 0 ≤ d.effKappa := le_of_lt (dsd_effKappa_pos h)
    have h1 : 48 * d.effKappa ≤ (d.R : ℝ) ^ 6 := by
      calc 48 * d.effKappa ≤ (d.R : ℝ) ^ 3 * (d.R : ℝ) ^ 3 :=
            mul_le_mul h48 heff heff_nn (by positivity)
        _ = (d.R : ℝ) ^ 6 := by ring
    have h2 : (d.m : ℝ) * ((d.n + d.m : ℕ) : ℝ) ≤ (d.R : ℝ) ^ 2 := by
      calc (d.m : ℝ) * ((d.n + d.m : ℕ) : ℝ) ≤ (d.R : ℝ) * (d.R : ℝ) :=
            mul_le_mul hmR hnmR hnm_nn hR_nn
        _ = (d.R : ℝ) ^ 2 := by ring
    have h3 : (d.U : ℝ) ^ 2 ≤ (d.R : ℝ) ^ 2 := pow_le_pow_left₀ (le_of_lt hU_r) hUR 2
    calc 48 * d.effKappa * (d.m : ℝ) * ((d.n + d.m : ℕ) : ℝ) * (d.U : ℝ) ^ 2
        = (48 * d.effKappa) * ((d.m : ℝ) * ((d.n + d.m : ℕ) : ℝ)) * (d.U : ℝ) ^ 2 := by ring
      _ ≤ (d.R : ℝ) ^ 6 * (d.R : ℝ) ^ 2 * (d.R : ℝ) ^ 2 := by
          refine mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (sq_nonneg _)
            (by positivity)
      _ = (d.R : ℝ) ^ 10 := by ring
  calc 12 * d.effKappa * (d.m : ℝ) * ((d.n + d.m : ℕ) : ℝ) * (d.U : ℝ)
      = (48 * d.effKappa * (d.m : ℝ) * ((d.n + d.m : ℕ) : ℝ) * (d.U : ℝ) ^ 2) /
          (4 * (d.U : ℝ)) := by field_simp [ne_of_gt hU_r]; ring
    _ ≤ (d.R : ℝ) ^ 10 / (4 * (d.U : ℝ)) :=
        div_le_div_of_nonneg_right hprod (by positivity)
    _ ≤ (2 : ℝ) ^ P / (4 * (d.U : ℝ)) :=
        div_le_div_of_nonneg_right hR_pow (by positivity)
    _ = (1 / (4 * (d.U : ℝ))) * (2 : ℝ) ^ P := by ring
    _ ≤ (d.δ / 4) * (2 : ℝ) ^ P := mul_le_mul_of_nonneg_right hdel (by positivity)

/-- Word-width polynomial bound for `gammaHatNum`, `gammaHatDen`, `sigmaGridNum`, `sigmaGridDen`. -/
theorem sigmaGrid_poly_bounds {d : DirectedSpectralData} (h : d.Valid)
    {j : ℕ} (hj : j ≤ sigmaGridJMax d) :
    sigmaGridB d ≤ 17 * d.R ∧
    sigmaGridDen d ≤ 68 * d.R ^ 2 ∧
    gammaHatDen d ≤ 2176 * d.R ^ 3 ∧
    sigmaGridNum d j ≤ 34 * d.R ^ 2 * 2 ^ (sigmaGridPMax d) ∧
    gammaHatNum d j ≤ 1462 * d.R ^ 3 * 2 ^ (sigmaGridPMax d) := by
  have hUR : d.U ≤ d.R := by unfold DirectedSpectralData.R; omega
  have hR4 : 4 ≤ d.R := by unfold DirectedSpectralData.R; omega
  have hB : sigmaGridB d ≤ 17 * d.R := by
    unfold sigmaGridB
    have hdiv : 16 * d.U / d.eps ≤ 16 * d.U := Nat.div_le_self _ _
    omega
  have hDen : sigmaGridDen d ≤ 68 * d.R ^ 2 := by
    unfold sigmaGridDen
    calc 4 * d.U * sigmaGridB d ≤ 4 * d.R * (17 * d.R) := by
          exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 hUR) hB
      _ = 68 * d.R ^ 2 := by ring
  have hgDen : gammaHatDen d ≤ 2176 * d.R ^ 3 := by
    unfold gammaHatDen
    calc 32 * d.U * sigmaGridDen d ≤ 32 * d.R * (68 * d.R ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 32 hUR) hDen
      _ = 2176 * d.R ^ 3 := by ring
  have hdivP : j / sigmaGridB d ≤ sigmaGridPMax d := by
    have h1 := Nat.div_le_div_right (c := sigmaGridB d) hj
    simpa [sigmaGridJMax, Nat.mul_div_cancel _ (sigmaGridB_pos d)] using h1
  have hNum : sigmaGridNum d j ≤ 34 * d.R ^ 2 * 2 ^ (sigmaGridPMax d) := by
    unfold sigmaGridNum
    have hdel : d.delta ≤ d.R := le_trans h.delta_le hUR
    have hpow : 2 ^ (j / sigmaGridB d) ≤ 2 ^ (sigmaGridPMax d) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) hdivP
    have hbm : sigmaGridB d + j % sigmaGridB d ≤ 34 * d.R := by
      have hmod := Nat.mod_lt j (sigmaGridB_pos d)
      omega
    calc d.delta * 2 ^ (j / sigmaGridB d) * (sigmaGridB d + j % sigmaGridB d)
        = d.delta * (sigmaGridB d + j % sigmaGridB d) * 2 ^ (j / sigmaGridB d) := by ring
      _ ≤ d.R * (34 * d.R) * 2 ^ (sigmaGridPMax d) :=
          Nat.mul_le_mul (Nat.mul_le_mul hdel hbm) hpow
      _ = 34 * d.R ^ 2 * 2 ^ (sigmaGridPMax d) := by ring
  have hgNum : gammaHatNum d j ≤ 1462 * d.R ^ 3 * 2 ^ (sigmaGridPMax d) := by
    unfold gammaHatNum
    have hcoef : 32 * d.U + 11 * d.eps ≤ 43 * d.R := by
      have := h.eps_le; omega
    calc (32 * d.U + 11 * d.eps) * sigmaGridNum d j
        ≤ (43 * d.R) * (34 * d.R ^ 2 * 2 ^ (sigmaGridPMax d)) :=
          Nat.mul_le_mul hcoef hNum
      _ = 1462 * d.R ^ 3 * 2 ^ (sigmaGridPMax d) := by ring
  exact ⟨hB, hDen, hgDen, hNum, hgNum⟩

/-- Number of binary search iterations `Nat.clog 2 (J_max + 1) + 1 = O(log R)`. -/
def binarySearchSteps (d : DirectedSpectralData) : ℕ :=
  Nat.clog 2 (sigmaGridJMax d + 1) + 1

/-- Binary search bracket invariant at index pair `(lo, hi)` with witnessing `w_hi`. -/
structure BinarySearchState (d : DirectedSpectralData) (h : d.Valid) where
  lo : ℕ
  hi : ℕ
  hlo_lt : lo < hi
  hhi_le : hi ≤ sigmaGridJMax d
  hlo_inv : lo = 0 ∨ sigmaGrid d lo ≤ d.targetGamma h
  wHi : MMWUWitness d.toDigraph (d.toMeasure h) (d.toCapacities h)
    (sigmaGrid d hi) (d.ε / 32) d.effKappa

/-- Initial bracket `(0, J_max)` witnessed by `trivialSolveOutput` (zero MMWU calls!). -/
noncomputable def binarySearchInit (d : DirectedSpectralData) (h : d.Valid) :
    BinarySearchState d h :=
  { lo := 0
    hi := sigmaGridJMax d
    hlo_lt := sigmaGridJMax_pos d
    hhi_le := le_rfl
    hlo_inv := Or.inl rfl
    wHi := by
      let y := trivialSolveOutput d.n d.piTotal 0 1 (List.ofFn d.piNum)
      have hsp := trivialSolveOutput_spec h 0 1 Nat.one_pos
      obtain ⟨_, _, hk1, _, _, hcent, hnorm, _, hbal, hcost⟩ := hsp
      have hcost_grid : embedCost d.toDigraph (d.toCapacities h)
          (normalizeEmbed (d.toMeasure h)
            (Output.embedding (n := d.n) (k := Output.embedDim y) y)) ≤
          (1 + 11 * (d.ε / 32)) * sigmaGrid d (sigmaGridJMax d) := by
        have h1 : 12 * d.effKappa * (d.m : ℝ) * cBar d.toDigraph (d.toCapacities h) ≤
            12 * d.effKappa * (d.m : ℝ) * (((d.n + d.m : ℕ) : ℝ) * (d.U : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (dsd_cBar_le h) ?_
          have := dsd_effKappa_pos h; positivity
        have h2 := sigmaGrid_JMax_ge h
        have h3 : sigmaGrid d (sigmaGridJMax d) ≤
            (1 + 11 * (d.ε / 32)) * sigmaGrid d (sigmaGridJMax d) := by
          have := sigmaGrid_pos h (sigmaGridJMax d)
          have := h.eps_pos_real
          nlinarith
        linarith
      exact ⟨Output.embedDim y, by rw [hk1],
        Output.embedding (n := d.n) (k := Output.embedDim y) y,
        hcent, hnorm, hbal, hcost_grid⟩ }

/-- One step of binary search using a feasibility oracle at `sigmaGrid d mid`. -/
noncomputable def binarySearchStep (d : DirectedSpectralData) (h : d.Valid)
    (oracle : ∀ j : ℕ,
      MMWUFeasResult d.toDigraph (d.toMeasure h) (d.toCapacities h)
        (sigmaGrid d j) (d.ε / 32) d.effKappa)
    (st : BinarySearchState d h) : BinarySearchState d h :=
  if hgap : st.lo + 1 < st.hi then
    let mid := (st.lo + st.hi) / 2
    have hlo_mid : st.lo < mid := by omega
    have hmid_hi : mid < st.hi := by omega
    match oracle mid with
    | .feasible w =>
      { lo := st.lo
        hi := mid
        hlo_lt := hlo_mid
        hhi_le := le_trans (le_of_lt hmid_hi) st.hhi_le
        hlo_inv := st.hlo_inv
        wHi := w }
    | .infeasible hcert =>
      { lo := mid
        hi := st.hi
        hlo_lt := hmid_hi
        hhi_le := st.hhi_le
        hlo_inv := Or.inr (by rwa [dsd_targetGamma_eq_gammaKappa h])
        wHi := st.wHi }
  else st

private theorem binarySearchStep_gap (d : DirectedSpectralData) (h : d.Valid)
    (oracle : ∀ j : ℕ,
      MMWUFeasResult d.toDigraph (d.toMeasure h) (d.toCapacities h)
        (sigmaGrid d j) (d.ε / 32) d.effKappa)
    (st : BinarySearchState d h) :
    2 * ((binarySearchStep d h oracle st).hi - (binarySearchStep d h oracle st).lo - 1) ≤
      st.hi - st.lo - 1 := by
  unfold binarySearchStep
  split_ifs with hgap
  · dsimp only
    cases oracle ((st.lo + st.hi) / 2) <;> dsimp only <;> omega
  · have := st.hlo_lt; omega

/-- Iterate `binarySearchStep` for `s` steps. -/
noncomputable def binarySearchRun (d : DirectedSpectralData) (h : d.Valid)
    (oracle : ∀ j : ℕ,
      MMWUFeasResult d.toDigraph (d.toMeasure h) (d.toCapacities h)
        (sigmaGrid d j) (d.ε / 32) d.effKappa) :
    ℕ → BinarySearchState d h
  | 0 => binarySearchInit d h
  | s + 1 => binarySearchStep d h oracle (binarySearchRun d h oracle s)

theorem binarySearchRun_gap (d : DirectedSpectralData) (h : d.Valid)
    (oracle : ∀ j : ℕ,
      MMWUFeasResult d.toDigraph (d.toMeasure h) (d.toCapacities h)
        (sigmaGrid d j) (d.ε / 32) d.effKappa) :
    ∀ s : ℕ,
      2 ^ s * ((binarySearchRun d h oracle s).hi - (binarySearchRun d h oracle s).lo - 1) ≤
        sigmaGridJMax d - 1
  | 0 => by simp [binarySearchRun, binarySearchInit]
  | s + 1 => by
    have ih := binarySearchRun_gap d h oracle s
    have hstep := binarySearchStep_gap d h oracle (binarySearchRun d h oracle s)
    have hmul := Nat.mul_le_mul_left (2 ^ s) hstep
    calc 2 ^ (s + 1) *
            ((binarySearchRun d h oracle (s + 1)).hi - (binarySearchRun d h oracle (s + 1)).lo - 1)
        = 2 ^ s * (2 * ((binarySearchStep d h oracle (binarySearchRun d h oracle s)).hi -
            (binarySearchStep d h oracle (binarySearchRun d h oracle s)).lo - 1)) := by
          rw [pow_succ, mul_assoc]; rfl
      _ ≤ 2 ^ s * ((binarySearchRun d h oracle s).hi - (binarySearchRun d h oracle s).lo - 1) :=
            hmul
      _ ≤ sigmaGridJMax d - 1 := ih

/-- **Outer Geometric Binary Search Theorem (`binarySearch_spec`)**:
After `binarySearchSteps d = O(log R)` calls to the MMWU feasibility oracle, the final bracket
satisfies `hi = lo + 1`, and the rational estimate `γHat = (1 + 11 ε₀) σ_{hi}` with witness `wHi`
satisfies the exact `SpectralSolveInput.accepts` guarantee:
`embedCost G c f ≤ γHat ≤ (1 + ε) · targetGamma + δ`! -/
theorem binarySearch_spec (d : DirectedSpectralData) (h : d.Valid)
    (oracle : ∀ j : ℕ,
      MMWUFeasResult d.toDigraph (d.toMeasure h) (d.toCapacities h)
        (sigmaGrid d j) (d.ε / 32) d.effKappa) :
    let st := binarySearchRun d h oracle (binarySearchSteps d)
    let γHat := (gammaHatNum d st.hi : ℝ) / (gammaHatDen d : ℝ)
    st.hi = st.lo + 1 ∧
    embedCost d.toDigraph (d.toCapacities h) (normalizeEmbed (d.toMeasure h) st.wHi.fTilde) ≤
      γHat ∧
    γHat ≤ (1 + d.ε) * d.targetGamma h + d.δ := by
  intro st γHat
  have hgap_pow := binarySearchRun_gap d h oracle (binarySearchSteps d)
  have hpow_gt : sigmaGridJMax d < 2 ^ (binarySearchSteps d) := by
    unfold binarySearchSteps
    have h1 : sigmaGridJMax d + 1 ≤ 2 ^ Nat.clog 2 (sigmaGridJMax d + 1) :=
      Nat.le_pow_clog (by decide : 1 < 2) (sigmaGridJMax d + 1)
    have h2 : 2 ^ Nat.clog 2 (sigmaGridJMax d + 1) ≤
        2 ^ (Nat.clog 2 (sigmaGridJMax d + 1) + 1) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_succ _)
    omega
  have hgap0 : st.hi - st.lo - 1 = 0 := by
    by_contra hne
    have hpos : 1 ≤ st.hi - st.lo - 1 := Nat.pos_of_ne_zero hne
    have hge : 2 ^ binarySearchSteps d ≤ 2 ^ binarySearchSteps d * (st.hi - st.lo - 1) :=
      Nat.le_mul_of_pos_right _ hpos
    have hgp : 2 ^ binarySearchSteps d * (st.hi - st.lo - 1) ≤ sigmaGridJMax d - 1 := hgap_pow
    omega
  have hhi_eq : st.hi = st.lo + 1 := by have := st.hlo_lt; omega
  have hgam_eq : γHat = (1 + 11 * (d.ε / 32)) * sigmaGrid d st.hi := gammaHat_eq h st.hi
  have hcost : embedCost d.toDigraph (d.toCapacities h)
      (normalizeEmbed (d.toMeasure h) st.wHi.fTilde) ≤ γHat := by
    rw [hgam_eq]; exact st.wHi.cost_le
  have hstep : sigmaGrid d st.hi ≤ (1 + d.ε / 16) * sigmaGrid d st.lo := by
    rw [hhi_eq]; exact sigmaGrid_succ_le h st.lo
  have hupper : γHat ≤ (1 + d.ε) * d.targetGamma h + d.δ := by
    rw [hgam_eq]
    have heps_pos : 0 < d.ε := h.eps_pos_real
    have heps_le : d.ε ≤ 1 := dsd_eps_le_one h
    have hdel_pos : 0 < d.δ := h.delta_pos_real
    have hgam_nn : 0 ≤ d.targetGamma h := h.targetGamma_nonneg
    rcases st.hlo_inv with hlo0 | hlo_le
    · rw [hlo0, sigmaGrid_zero h] at hstep
      have h1 : (1 + 11 * (d.ε / 32)) * sigmaGrid d st.hi ≤
          (1 + 11 * (d.ε / 32)) * ((1 + d.ε / 16) * (d.δ / 4)) :=
        mul_le_mul_of_nonneg_left hstep (by linarith only [heps_pos])
      have hcoef : (1 + 11 * (d.ε / 32)) * (1 + d.ε / 16) ≤ 4 := by
        nlinarith only [heps_pos, heps_le]
      have h2 : (1 + 11 * (d.ε / 32)) * ((1 + d.ε / 16) * (d.δ / 4)) ≤ d.δ := by
        nlinarith only [hcoef, hdel_pos]
      nlinarith only [h1, h2, heps_pos, hgam_nn]
    · have h1 : (1 + 11 * (d.ε / 32)) * sigmaGrid d st.hi ≤
          (1 + 11 * (d.ε / 32)) * ((1 + d.ε / 16) * d.targetGamma h) := by
        have hlo' : sigmaGrid d st.hi ≤ (1 + d.ε / 16) * d.targetGamma h :=
          hstep.trans (mul_le_mul_of_nonneg_left hlo_le (by linarith only [heps_pos]))
        exact mul_le_mul_of_nonneg_left hlo' (by linarith only [heps_pos])
      have h2 : (1 + 11 * (d.ε / 32)) * (1 + d.ε / 16) ≤ 1 + d.ε := by
        nlinarith only [heps_pos, heps_le]
      have h3 : (1 + 11 * (d.ε / 32)) * ((1 + d.ε / 16) * d.targetGamma h) ≤
          (1 + d.ε) * d.targetGamma h := by
        nlinarith only [h2, hgam_nn]
      linarith only [h1, h3, hdel_pos]
  exact ⟨hhi_eq, hcost, hupper⟩

/-! ## 5. `DirectedCutData` → `DirectedSpectralData` Specialization (Theorem 2) -/

/-- Half capacity-scaling factor `halfScale = (m + 1) · n · (n + 2) · U⁴` for `cutToSpectral`. -/
def cutToSpectralHalfScale (d : DirectedCutData) : ℕ :=
  (d.m + 1) * d.n * (d.n + 2) * d.U ^ 4

/-- Full even scaling factor `scale = 2 · halfScale` ensuring `ε = 1/2` identically and
`δ_solve ≤ δ² / (M_{c/π} · Ξ_π(Γ_c))`. -/
def cutToSpectralScale (d : DirectedCutData) : ℕ :=
  2 * cutToSpectralHalfScale d

/-- Capacity-preserving lift from `DirectedCutData` (Theorem 2) to `DirectedSpectralData`
(Theorem 5.1) at exact constant accuracy `ε = 1/2` and `δ_solve = 1 / (U · scale)`. -/
def cutToSpectral (d : DirectedCutData) : DirectedSpectralData where
  n := d.n
  m := d.m
  U := d.U * cutToSpectralScale d
  eps := d.U * cutToSpectralHalfScale d
  delta := 1
  kappaNum := d.kappaNum
  kappaDen := d.kappaDen
  tail := d.tail
  head := d.head
  piNum := d.piNum
  cVNum v := d.cVNum v * cutToSpectralScale d
  cENum e := d.cENum e * cutToSpectralScale d

theorem cutToSpectralScale_ge_two {d : DirectedCutData} (h : d.Valid) :
    2 ≤ cutToSpectralScale d := by
  unfold cutToSpectralScale cutToSpectralHalfScale
  have hn := h.n_ge_two
  have hU := h.U_pos
  have h1 : 0 < (d.m + 1) * d.n := Nat.mul_pos (Nat.succ_pos _) (by omega)
  have h2 : 0 < (d.m + 1) * d.n * (d.n + 2) := Nat.mul_pos h1 (Nat.succ_pos _)
  have h3 : 0 < (d.m + 1) * d.n * (d.n + 2) * d.U ^ 4 := Nat.mul_pos h2 (Nat.pow_pos hU)
  omega

theorem cutToSpectral_valid {d : DirectedCutData} (h : d.Valid) :
    (cutToSpectral d).Valid := by
  have hs2 : 2 ≤ cutToSpectralScale d := cutToSpectralScale_ge_two h
  have hs1 : 1 ≤ cutToSpectralScale d := by omega
  have hhalf1 : 1 ≤ cutToSpectralHalfScale d := by unfold cutToSpectralScale at hs2; omega
  have hU1 : 1 ≤ d.U := h.U_pos
  have hU_le : d.U ≤ d.U * cutToSpectralScale d := Nat.le_mul_of_pos_right _ (by omega)
  have hU2_le : d.U ^ 2 ≤ (d.U * cutToSpectralScale d) ^ 2 := Nat.pow_le_pow_left hU_le 2
  refine
    { n_ge_two := h.n_ge_two
      U_pos := by dsimp [cutToSpectral]; exact le_trans hU1 hU_le
      eps_pos := by dsimp [cutToSpectral]; exact Nat.mul_pos hU1 hhalf1
      eps_le := by
        dsimp [cutToSpectral]
        unfold cutToSpectralScale
        exact Nat.mul_le_mul_left d.U (by omega)
      delta_pos := le_rfl
      delta_le := by dsimp [cutToSpectral]; exact le_trans hU1 hU_le
      kappaDen_pos := h.kappaDen_pos
      kappaDen_le := le_trans h.kappaDen_le hU_le
      kappaNum_le := le_trans h.kappaNum_le hU2_le
      kappa_ge_one := h.kappa_ge_one
      pi_pos := h.pi_pos
      pi_le := fun v => le_trans (h.pi_le v) hU2_le
      cV_le := fun v => by
        dsimp [cutToSpectral]
        calc d.cVNum v * cutToSpectralScale d
            ≤ d.U ^ 2 * cutToSpectralScale d := Nat.mul_le_mul_right _ (h.cV_le v)
          _ ≤ d.U ^ 2 * (cutToSpectralScale d) ^ 2 :=
              Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2 ≠ 0) _)
          _ = (d.U * cutToSpectralScale d) ^ 2 := by ring
      cE_le := fun e => by
        dsimp [cutToSpectral]
        calc d.cENum e * cutToSpectralScale d
            ≤ d.U ^ 2 * cutToSpectralScale d := Nat.mul_le_mul_right _ (h.cE_le e)
          _ ≤ d.U ^ 2 * (cutToSpectralScale d) ^ 2 :=
              Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2 ≠ 0) _)
          _ = (d.U * cutToSpectralScale d) ^ 2 := by ring
      arc_finite := fun e => by
        dsimp [cutToSpectral]
        rcases h.arc_finite e with hv | he
        · exact Or.inl (Nat.mul_ne_zero hv (by omega))
        · exact Or.inr (Nat.mul_ne_zero he (by omega))
      kappa_feasible := h.kappa_feasible }

theorem cutToSpectral_eps_eq {d : DirectedCutData} (h : d.Valid) :
    (cutToSpectral d).ε = 1 / 2 := by
  unfold DirectedSpectralData.ε cutToSpectral cutToSpectralScale
  dsimp only
  have hU : (d.U : ℝ) ≠ 0 := ne_of_gt h.U_pos_real
  have hhalf : (cutToSpectralHalfScale d : ℝ) ≠ 0 := by
    have := cutToSpectralScale_ge_two h
    unfold cutToSpectralScale at this
    exact_mod_cast (by omega : cutToSpectralHalfScale d ≠ 0)
  push_cast
  field_simp [hU, hhalf]

private theorem capacities_ext' {n m : ℕ} {G : MathDigraph n m} {c₁ c₂ : Capacities G}
    (hV : c₁.cV = c₂.cV) (hE : c₁.cE = c₂.cE) : c₁ = c₂ := by
  cases c₁; cases c₂
  simp only [Capacities.mk.injEq]
  exact ⟨hV, hE⟩

theorem cutToSpectral_measure_eq {d : DirectedCutData} (h : d.Valid) :
    (cutToSpectral d).toMeasure (cutToSpectral_valid h) = d.toMeasure h := rfl

theorem cutToSpectral_capacities_eq {d : DirectedCutData} (h : d.Valid) :
    (cutToSpectral d).toCapacities (cutToSpectral_valid h) = d.toCapacities h := by
  have hs_ne : cutToSpectralScale d ≠ 0 := by have := cutToSpectralScale_ge_two h; omega
  have hs_r : (cutToSpectralScale d : ℝ) ≠ 0 := by exact_mod_cast hs_ne
  have hU_r : (d.U : ℝ) ≠ 0 := ne_of_gt h.U_pos_real
  refine capacities_ext' ?_ ?_
  · funext v
    change (if d.cVNum v * cutToSpectralScale d = 0 then none
        else some (((d.cVNum v * cutToSpectralScale d : ℕ) : ℝ) /
          ((d.U * cutToSpectralScale d : ℕ) : ℝ))) =
      (if d.cVNum v = 0 then none else some ((d.cVNum v : ℝ) / (d.U : ℝ)))
    by_cases hv : d.cVNum v = 0
    · simp [hv]
    · have hmul : d.cVNum v * cutToSpectralScale d ≠ 0 := Nat.mul_ne_zero hv hs_ne
      rw [if_neg hmul, if_neg hv]
      congr 1; push_cast; field_simp [hU_r, hs_r]
  · funext e
    change (if d.cENum e * cutToSpectralScale d = 0 then none
        else some (((d.cENum e * cutToSpectralScale d : ℕ) : ℝ) /
          ((d.U * cutToSpectralScale d : ℕ) : ℝ))) =
      (if d.cENum e = 0 then none else some ((d.cENum e : ℝ) / (d.U : ℝ)))
    by_cases he : d.cENum e = 0
    · simp [he]
    · have hmul : d.cENum e * cutToSpectralScale d ≠ 0 := Nat.mul_ne_zero he hs_ne
      rw [if_neg hmul, if_neg he]
      congr 1; push_cast; field_simp [hU_r, hs_r]

theorem cutToSpectral_effKappa_eq (d : DirectedCutData) :
    (cutToSpectral d).effKappa = d.effKappa := rfl

theorem cutToSpectral_targetGamma_eq {d : DirectedCutData} (h : d.Valid) :
    (cutToSpectral d).targetGamma (cutToSpectral_valid h) = d.targetGamma h := by
  unfold DirectedSpectralData.targetGamma DirectedCutData.targetGamma
  rw [cutToSpectral_measure_eq h, cutToSpectral_capacities_eq h]
  rfl

theorem cutToSpectral_size_eq {d : DirectedCutData} (h : d.Valid) :
    PublicInput.size (⟨cutToSpectral d, cutToSpectral_valid h⟩ : SpectralSolveInput) =
      2187 * PublicInput.size (⟨d, h⟩ : DirectedCutInput) := by
  change (d.n + d.m + 1) * ((d.U * (2 * cutToSpectralHalfScale d)) /
    (d.U * cutToSpectralHalfScale d) + 1) ^ 7 = 2187 * (d.n + d.m + 1)
  have hpos : 0 < d.U * cutToSpectralHalfScale d :=
    Nat.mul_pos h.U_pos
      (by have := cutToSpectralScale_ge_two h; unfold cutToSpectralScale at this; omega)
  have hdiv : (d.U * (2 * cutToSpectralHalfScale d)) / (d.U * cutToSpectralHalfScale d) = 2 := by
    rw [show d.U * (2 * cutToSpectralHalfScale d) = 2 * (d.U * cutToSpectralHalfScale d) by ring,
      Nat.mul_div_cancel _ hpos]
  rw [hdiv]
  ring

theorem cutToSpectral_R_le {d : DirectedCutData} (_h : d.Valid) :
    (cutToSpectral d).R ≤ 6 * d.R ^ 8 := by
  have hR4 : 4 ≤ d.R := by unfold DirectedCutData.R; omega
  have hnR : d.n ≤ d.R := by unfold DirectedCutData.R; omega
  have hm1R : d.m + 1 ≤ d.R := by unfold DirectedCutData.R; omega
  have hn2R : d.n + 2 ≤ d.R := by unfold DirectedCutData.R; omega
  have hUR : d.U ≤ d.R := by unfold DirectedCutData.R; omega
  have hhalf : cutToSpectralHalfScale d ≤ d.R ^ 7 := by
    unfold cutToSpectralHalfScale
    calc (d.m + 1) * d.n * (d.n + 2) * d.U ^ 4
        ≤ d.R * d.R * d.R * d.R ^ 4 := by
          refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm1R hnR) hn2R)
            (Nat.pow_le_pow_left hUR 4)
      _ = d.R ^ 7 := by ring
  have hUsc : d.U * cutToSpectralScale d ≤ 2 * d.R ^ 8 := by
    unfold cutToSpectralScale
    calc d.U * (2 * cutToSpectralHalfScale d) = 2 * (d.U * cutToSpectralHalfScale d) := by ring
      _ ≤ 2 * (d.R * d.R ^ 7) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hUR hhalf)
      _ = 2 * d.R ^ 8 := by ring
  have hbase : 2 + d.n + d.m ≤ d.R ^ 8 := by
    have h1 : 2 + d.n + d.m ≤ d.R := by unfold DirectedCutData.R; omega
    exact le_trans h1 (Nat.le_self_pow (by decide : 8 ≠ 0) d.R)
  unfold DirectedSpectralData.R cutToSpectral
  dsimp only
  omega

/-- Upper bound `capRatioMax G π c ≤ (m + 1) · n · U³` for any valid `DirectedCutData`. -/
theorem dcd_capRatioMax_le {d : DirectedCutData} (h : d.Valid) :
    capRatioMax d.toDigraph (d.toMeasure h) (d.toCapacities h) ≤
      ((d.m + 1 : ℕ) : ℝ) * (d.n : ℝ) * (d.U : ℝ) ^ 3 := by
  refine capRatioMax_le _ _ _ fun v => ?_
  have hU_pos : (0 : ℝ) < d.U := h.U_pos_real
  have hbcap : bCap d.toDigraph (d.toCapacities h) v ≤ ((d.m + 1 : ℕ) : ℝ) * (d.U : ℝ) := by
    unfold bCap
    cases hv : (d.toCapacities h).cV v with
    | some r =>
      have h1 : (Cap.min (some r) (Cap.sum (d.toDigraph.inArcs v)
          (d.toCapacities h).cE)).toReal ≤ r := by
        cases Cap.sum (d.toDigraph.inArcs v) (d.toCapacities h).cE with
        | none => simp [Cap.min]
        | some s => simp [Cap.min]
      have hr : r ≤ (d.U : ℝ) := by
        unfold DirectedCutData.toCapacities DirectedSpectralData.toCapacities
          DirectedCutData.toSpectralData at hv
        dsimp only at hv
        by_cases h0 : d.cVNum v = 0
        · simp [h0] at hv
        · simp only [h0, ↓reduceIte, Option.some.injEq] at hv
          rw [← hv, div_le_iff₀ hU_pos]
          have : (d.cVNum v : ℝ) ≤ (d.U : ℝ) ^ 2 := by exact_mod_cast h.cV_le v
          nlinarith
      have hm1 : (1 : ℝ) ≤ ((d.m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d.m
      nlinarith
    | none =>
      have hall : ∀ e ∈ d.toDigraph.inArcs v, ((d.toCapacities h).cE e).isSome = true := by
        intro e he
        have hhd : d.toDigraph.head e = v := (Finset.mem_filter.mp he).2
        rcases (d.toCapacities h).arc_finite e with hce | hcv
        · exact hce
        · rw [hhd, hv] at hcv; simp at hcv
      rw [Cap.sum_eq_some hall]
      simp only [Cap.min, Cap.toReal_some]
      calc ∑ e ∈ d.toDigraph.inArcs v, ((d.toCapacities h).cE e).toReal
          ≤ ∑ e ∈ d.toDigraph.inArcs v, (d.U : ℝ) := by
            refine Finset.sum_le_sum fun e _ => ?_
            unfold DirectedCutData.toCapacities DirectedSpectralData.toCapacities
              DirectedCutData.toSpectralData
            dsimp only
            split_ifs with h0
            · simp
            · simp only [Cap.toReal_some]
              rw [div_le_iff₀ hU_pos]
              have : (d.cENum e : ℝ) ≤ (d.U : ℝ) ^ 2 := by exact_mod_cast h.cE_le e
              nlinarith
        _ = ((d.toDigraph.inArcs v).card : ℝ) * (d.U : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((d.m + 1 : ℕ) : ℝ) * (d.U : ℝ) := by
            have hcard : (d.toDigraph.inArcs v).card ≤ d.m + 1 := by
              have hle : (d.toDigraph.inArcs v).card ≤ Fintype.card (Fin d.m) :=
                Finset.card_le_univ _
              rw [Fintype.card_fin] at hle; omega
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (le_of_lt hU_pos)
  have hpi_inv : 1 / (d.toMeasure h) v ≤ (d.n : ℝ) * (d.U : ℝ) ^ 2 := by
    change 1 / ((d.piNum v : ℝ) / (d.piTotal : ℝ)) ≤ _
    rw [one_div_div]
    have h1 : (d.piTotal : ℝ) / (d.piNum v : ℝ) ≤ (d.piTotal : ℝ) :=
      div_le_self (Nat.cast_nonneg _) (by exact_mod_cast h.pi_pos v)
    have h2 : (d.piTotal : ℝ) ≤ (d.n : ℝ) * (d.U : ℝ) ^ 2 := by
      exact_mod_cast dsd_piTotal_le (h.toSpectralData_valid h.U_pos le_rfl)
    exact h1.trans h2
  rw [div_eq_mul_one_div]
  calc bCap d.toDigraph (d.toCapacities h) v * (1 / (d.toMeasure h) v)
      ≤ (((d.m + 1 : ℕ) : ℝ) * (d.U : ℝ)) * ((d.n : ℝ) * (d.U : ℝ) ^ 2) :=
        mul_le_mul hbcap hpi_inv (div_nonneg zero_le_one (le_of_lt ((d.toMeasure h).pos v)))
          (by positivity)
    _ = ((d.m + 1 : ℕ) : ℝ) * (d.n : ℝ) * (d.U : ℝ) ^ 3 := by ring

/-- Upper bound `ballEntropyProfile π Γ ≤ n + 2` for any simple graph `Γ` on `Fin n`. -/
theorem ballEntropyProfile_le_n_add_two {n : ℕ} (π : ProbMeasure n) (Γ : SimpleGraph (Fin n)) :
    ballEntropyProfile π Γ ≤ (n : ℝ) + 2 := by
  classical
  have h1 := ballEntropyProfile_le_r1 π Γ
  have h2 := ballEntropy_one_le_log_avgDeg π Γ
  have hdeg : ∑ v : Fin n, π v * (deg Γ v : ℝ) ≤ (n : ℝ) := by
    calc ∑ v : Fin n, π v * (deg Γ v : ℝ)
        ≤ ∑ v : Fin n, π v * (n : ℝ) := by
          refine Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_left ?_ (le_of_lt (π.pos v))
          have hc : deg Γ v ≤ n := by
            unfold deg
            have := Finset.card_le_univ (Finset.univ.filter fun u : Fin n => Γ.Adj v u)
            rwa [Fintype.card_fin] at this
          exact_mod_cast hc
      _ = (n : ℝ) := by rw [← Finset.sum_mul, π.sum_eq_one, one_mul]
  have hlog : Real.log (1 + ∑ v : Fin n, π v * (deg Γ v : ℝ)) ≤ (n : ℝ) := by
    have hpos : 0 < 1 + ∑ v : Fin n, π v * (deg Γ v : ℝ) := by
      have : 0 ≤ ∑ v : Fin n, π v * (deg Γ v : ℝ) :=
        Finset.sum_nonneg fun v _ => mul_nonneg (le_of_lt (π.pos v)) (Nat.cast_nonneg _)
      linarith
    linarith [Real.log_le_sub_one_of_pos hpos, hdeg]
  have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  linarith

private theorem sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have hsq : (Real.sqrt (a + b)) ^ 2 ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    rw [Real.sq_sqrt (add_nonneg ha hb)]
    have h1 : (Real.sqrt a + Real.sqrt b) ^ 2 =
        a + b + 2 * Real.sqrt a * Real.sqrt b := by
      have ha' := Real.sq_sqrt ha
      have hb' := Real.sq_sqrt hb
      nlinarith
    rw [h1]
    have : 0 ≤ 2 * Real.sqrt a * Real.sqrt b := by positivity
    linarith
  nlinarith [Real.sqrt_nonneg (a + b), Real.sqrt_nonneg a, Real.sqrt_nonneg b]

/-- **End-to-End Theorem 2 Composition (`cutToSpectral_round_accepts`)**:
Composing `TSpectralSolve` on `cutToSpectral d` (`ε = 1/2`, giving a `512 · effKappa`-balanced
embedding `f` with `embedCost G c f ≤ (3/2) · targetGamma + δ_solve`) with `ROUND` (at
`kap = 512 · effKappa` and `delta = d.δ`) yields a cut `S` satisfying `DirectedCutInput.accepts`! -/
theorem cutToSpectral_round_accepts (x : DirectedCutInput)
    {ySolve yCut : Output}
    (hsolve : SpectralSolveInput.accepts ⟨cutToSpectral x.1, cutToSpectral_valid x.2⟩ ySolve)
    (hlen : yCut.2.2.1.length = x.1.n)
    (hbal : 1 / (65536 * (512 * x.1.effKappa)) ≤
      min ((x.1.toMeasure x.2).measure (Output.cutSet yCut))
          ((x.1.toMeasure x.2).measure (Output.cutSet yCut)ᶜ))
    (hexp :
      let f := normalizeEmbed (x.1.toMeasure x.2)
        (Output.embedding (n := x.1.n) (k := Output.embedDim ySolve) ySolve)
      expansion x.1.toDigraph (x.1.toMeasure x.2) (x.1.toCapacities x.2) (Output.cutSet yCut) ≤
        896 * Real.sqrt (embedCost x.1.toDigraph (x.1.toCapacities x.2) f *
          capRatioMax x.1.toDigraph (x.1.toMeasure x.2) (x.1.toCapacities x.2) *
          ballEntropyProfile (x.1.toMeasure x.2)
            (shadowGraph x.1.toDigraph (x.1.toCapacities x.2))) +
        64 * x.1.δ) :
    DirectedCutInput.accepts x yCut := by
  set d := x.1
  have h := x.2
  set G := d.toDigraph
  set π := d.toMeasure h
  set c := d.toCapacities h
  set M := capRatioMax G π c
  set Ξ := ballEntropyProfile π (shadowGraph G c)
  have hbal' : 1 / (cutBalanceConst * d.effKappa) ≤
      min (π.measure (Output.cutSet yCut)) (π.measure (Output.cutSet yCut)ᶜ) := by
    have hc : cutBalanceConst * d.effKappa = 65536 * (512 * d.effKappa) := by
      unfold cutBalanceConst; ring
    rwa [hc]
  -- Extract `embedCost G c f ≤ (3/2) * d.targetGamma h + (cutToSpectral d).δ` from `hsolve`.
  obtain ⟨_, _, _, _, _, _, _, hcost_le, hgam_le⟩ := hsolve
  have hcost_f : embedCost G c (normalizeEmbed π
      (Output.embedding (n := d.n) (k := Output.embedDim ySolve) ySolve)) ≤
      (3 / 2 : ℝ) * d.targetGamma h + (cutToSpectral d).δ := by
    have h1 := hcost_le.trans hgam_le
    rw [cutToSpectral_measure_eq h, cutToSpectral_capacities_eq h,
      cutToSpectral_eps_eq h, cutToSpectral_targetGamma_eq h] at h1
    change embedCost G c (normalizeEmbed π
      (Output.embedding (n := d.n) (k := Output.embedDim ySolve) ySolve)) ≤
      (1 + 1 / 2) * d.targetGamma h + (cutToSpectral d).δ at h1
    linarith
  have hM_nn : 0 ≤ M := capRatioMax_nonneg G π c
  have hXi_nn : 0 ≤ Ξ := le_of_lt (lt_trans zero_lt_one (one_lt_ballEntropyProfile π _))
  have hMXi_nn : 0 ≤ M * Ξ := mul_nonneg hM_nn hXi_nn
  have hgam_nn : 0 ≤ d.targetGamma h := h.targetGamma_nonneg
  have hdelS_pos : 0 < (cutToSpectral d).δ := (cutToSpectral_valid h).delta_pos_real
  -- Bound `(cutToSpectral d).δ * M * Ξ ≤ d.δ ^ 2`.
  have hMXi_le : M * Ξ ≤
      ((d.m + 1 : ℕ) : ℝ) * (d.n : ℝ) * ((d.n + 2 : ℕ) : ℝ) * (d.U : ℝ) ^ 3 := by
    have hM := dcd_capRatioMax_le h
    have hXi : Ξ ≤ ((d.n + 2 : ℕ) : ℝ) := by
      simpa [Nat.cast_add] using ballEntropyProfile_le_n_add_two π (shadowGraph G c)
    calc M * Ξ
        ≤ (((d.m + 1 : ℕ) : ℝ) * (d.n : ℝ) * (d.U : ℝ) ^ 3) * ((d.n + 2 : ℕ) : ℝ) :=
          mul_le_mul hM hXi hXi_nn (by positivity)
      _ = ((d.m + 1 : ℕ) : ℝ) * (d.n : ℝ) * ((d.n + 2 : ℕ) : ℝ) * (d.U : ℝ) ^ 3 := by ring
  have hdelS_eq : (cutToSpectral d).δ =
      1 / (2 * ((d.m + 1 : ℕ) : ℝ) * (d.n : ℝ) * ((d.n + 2 : ℕ) : ℝ) * (d.U : ℝ) ^ 5) := by
    unfold DirectedSpectralData.δ cutToSpectral cutToSpectralScale cutToSpectralHalfScale
    dsimp only
    push_cast; ring
  have hdel_term : (cutToSpectral d).δ * (M * Ξ) ≤ d.δ ^ 2 := by
    have hn : 0 < d.n := by change 0 < x.1.n; have := h.n_ge_two; omega
    have hU : 0 < d.U := h.U_pos
    have hU_rpos : (0 : ℝ) < (d.U : ℝ) := h.U_pos_real
    have h1 : (cutToSpectral d).δ * (M * Ξ) ≤ 1 / (2 * (d.U : ℝ) ^ 2) := by
      rw [hdelS_eq]
      have hmul := mul_le_mul_of_nonneg_left hMXi_le (by positivity :
        (0 : ℝ) ≤ 1 / (2 * ((d.m + 1 : ℕ) : ℝ) * (d.n : ℝ) * ((d.n + 2 : ℕ) : ℝ) * (d.U : ℝ) ^ 5))
      refine hmul.trans_eq ?_
      have hn_ne : (d.n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
      have hm1_ne : ((d.m + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d.m
      have hn2_ne : ((d.n + 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (d.n + 1)
      have hU_ne : (d.U : ℝ) ≠ 0 := ne_of_gt hU_rpos
      field_simp [hn_ne, hm1_ne, hn2_ne, hU_ne]
    have h2 : 1 / (2 * (d.U : ℝ) ^ 2) ≤ d.δ ^ 2 := by
      unfold DirectedCutData.δ
      rw [div_pow, div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (d.U : ℝ) ^ 2)
        (by positivity : (0 : ℝ) < (d.U : ℝ) ^ 2)]
      have hdel1 : (1 : ℝ) ≤ (d.delta : ℝ) := by exact_mod_cast h.delta_pos
      have hdel_sq : (1 : ℝ) ≤ (d.delta : ℝ) ^ 2 := by nlinarith only [hdel1]
      have hU_nn : (0 : ℝ) ≤ (d.U : ℝ) ^ 2 := sq_nonneg _
      nlinarith only [hdel_sq, hU_nn]
    exact h1.trans h2
  have hsqrt_le : Real.sqrt (embedCost G c (normalizeEmbed π
        (Output.embedding (n := d.n) (k := Output.embedDim ySolve) ySolve)) * M * Ξ) ≤
      Real.sqrt ((3 / 2 : ℝ) * (d.targetGamma h * M * Ξ)) + d.δ := by
    have hprod : embedCost G c (normalizeEmbed π
        (Output.embedding (n := d.n) (k := Output.embedDim ySolve) ySolve)) * M * Ξ ≤
        (3 / 2 : ℝ) * (d.targetGamma h * M * Ξ) + (cutToSpectral d).δ * (M * Ξ) := by
      have hmul := mul_le_mul_of_nonneg_right hcost_f hMXi_nn
      linarith
    have hsq1 := Real.sqrt_le_sqrt hprod
    have hsq2 := sqrt_add_le_sqrt_add_sqrt
      (show 0 ≤ (3 / 2 : ℝ) * (d.targetGamma h * M * Ξ) by positivity)
      (mul_nonneg (le_of_lt hdelS_pos) hMXi_nn)
    have hsq3 : Real.sqrt ((cutToSpectral d).δ * (M * Ξ)) ≤ d.δ := by
      have := Real.sqrt_le_sqrt hdel_term
      rwa [Real.sqrt_sq (le_of_lt h.delta_pos_real)] at this
    linarith
  have hsqrt32 : Real.sqrt ((3 / 2 : ℝ) * (d.targetGamma h * M * Ξ)) ≤
      2 * Real.sqrt (d.targetGamma h * M * Ξ) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    have h32 : Real.sqrt (3 / 2 : ℝ) ≤ 2 := by
      have : (3 / 2 : ℝ) ≤ 2 ^ 2 := by norm_num
      simpa using Real.sqrt_le_sqrt this
    exact mul_le_mul_of_nonneg_right h32 (Real.sqrt_nonneg _)
  have hexp' : expansion G π c (Output.cutSet yCut) ≤
      cutExpansionConst * Real.sqrt (d.targetGamma h * M * Ξ) + cutExpansionConst * d.δ := by
    unfold cutExpansionConst
    have hdel_pos : 0 < d.δ := h.delta_pos_real
    have hsq_nn : 0 ≤ Real.sqrt (d.targetGamma h * M * Ξ) := Real.sqrt_nonneg _
    dsimp only at hexp
    linarith
  exact ⟨hlen, hbal', hexp'⟩

/-! ## 6. Closed-Form Flat Stream Parsers & Encoding Bounds -/

/-- Flat RAM representation of `DirectedSpectralData`:
`((n, m, U, eps, delta, kappaNum, kappaDen), (tail, head, cENum, piNum, cVNum))`. -/
abbrev DirectedSpectralFlat :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)

/-- Convert `DirectedSpectralData` to its flat RAM tuple. -/
def DirectedSpectralData.toFlat (d : DirectedSpectralData) : DirectedSpectralFlat :=
  ((d.n, d.m, d.U, d.eps, d.delta, d.kappaNum, d.kappaDen),
   (List.ofFn fun e => (d.tail e).val,
    List.ofFn fun e => (d.head e).val,
    List.ofFn d.cENum,
    List.ofFn d.piNum,
    List.ofFn d.cVNum))

/-- Closed-form parser for `Formalgo.Code.encode DirectedSpectralData.sections`. -/
def parseDirectedSpectral (raw : List ℕ) : DirectedSpectralFlat :=
  let n := raw.getD 3 0
  let m := raw.getD 4 0
  let U := raw.getD 5 0
  let eps := raw.getD 6 0
  let delta := raw.getD 7 0
  let kappaNum := raw.getD 8 0
  let kappaDen := raw.getD 9 0
  let off2 := 11 + 4 * m
  let tail := (List.range m).map fun e => raw.getD (11 + 4 * e + 1) 0
  let head := (List.range m).map fun e => raw.getD (11 + 4 * e + 2) 0
  let cENum := (List.range m).map fun e => raw.getD (11 + 4 * e + 3) 0
  let piNum := (List.range n).map fun v => raw.getD (off2 + 1 + 3 * v + 1) 0
  let cVNum := (List.range n).map fun v => raw.getD (off2 + 1 + 3 * v + 2) 0
  ((n, m, U, eps, delta, kappaNum, kappaDen), (tail, head, cENum, piNum, cVNum))

/-- Flat RAM representation of `DirectedCutData`:
`((n, m, U, delta, kappaNum, kappaDen), (tail, head, cENum, piNum, cVNum))`. -/
abbrev DirectedCutFlat :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)

/-- Convert `DirectedCutData` to its flat RAM tuple. -/
def DirectedCutData.toFlat (d : DirectedCutData) : DirectedCutFlat :=
  ((d.n, d.m, d.U, d.delta, d.kappaNum, d.kappaDen),
   (List.ofFn fun e => (d.tail e).val,
    List.ofFn fun e => (d.head e).val,
    List.ofFn d.cENum,
    List.ofFn d.piNum,
    List.ofFn d.cVNum))

/-- Closed-form parser for `Formalgo.Code.encode DirectedCutData.sections`. -/
def parseDirectedCut (raw : List ℕ) : DirectedCutFlat :=
  let n := raw.getD 3 0
  let m := raw.getD 4 0
  let U := raw.getD 5 0
  let delta := raw.getD 6 0
  let kappaNum := raw.getD 7 0
  let kappaDen := raw.getD 8 0
  let off2 := 10 + 4 * m
  let tail := (List.range m).map fun e => raw.getD (10 + 4 * e + 1) 0
  let head := (List.range m).map fun e => raw.getD (10 + 4 * e + 2) 0
  let cENum := (List.range m).map fun e => raw.getD (10 + 4 * e + 3) 0
  let piNum := (List.range n).map fun v => raw.getD (off2 + 1 + 3 * v + 1) 0
  let cVNum := (List.range n).map fun v => raw.getD (off2 + 1 + 3 * v + 2) 0
  ((n, m, U, delta, kappaNum, kappaDen), (tail, head, cENum, piNum, cVNum))

private theorem flatMap_ofFn_uniform_len {n w : ℕ} (f : Fin n → List ℕ)
    (hf : ∀ i, (f i).length = w) :
    ((List.ofFn f).flatMap fun r => r.length :: r).length = n * (w + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.flatMap_cons, List.length_append, List.length_cons, hf 0,
      ih (fun i => f i.succ) (fun i => hf i.succ)]
    ring

private theorem flatMap_ofFn_uniform_getD {n w : ℕ} (f : Fin n → List ℕ)
    (hf : ∀ i, (f i).length = w) (i : Fin n) (r : ℕ) (hr : r < w) :
    ((List.ofFn f).flatMap fun row => row.length :: row).getD (i.val * (w + 1) + 1 + r) 0 =
      (f i).getD r 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ, List.flatMap_cons]
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.val_zero, zero_mul, zero_add]
      have hlen : ((f 0).length :: f 0).length = w + 1 := by simp [hf 0]
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, hlen]; omega),
        List.getElem_append_left (by omega)]
      simp only [Nat.add_comm 1 r, List.getElem_cons_succ]
      rw [List.getD_eq_getElem _ _ (by rw [hf 0]; exact hr)]
    · intro j
      have hlen0 : ((f 0).length :: f 0).length = w + 1 := by simp [hf 0]
      have hidx : j.succ.val * (w + 1) + 1 + r = (w + 1) + (j.val * (w + 1) + 1 + r) := by
        simp [Fin.val_succ]; ring
      rw [hidx]
      have htail_len : ((List.ofFn fun k : Fin n => f k.succ).flatMap
          fun row => row.length :: row).length = n * (w + 1) :=
        flatMap_ofFn_uniform_len (fun k => f k.succ) (fun k => hf k.succ)
      have hjlt : j.val * (w + 1) + 1 + r < n * (w + 1) := by
        calc j.val * (w + 1) + 1 + r < j.val * (w + 1) + (w + 1) := by omega
          _ = (j.val + 1) * (w + 1) := by ring
          _ ≤ n * (w + 1) := Nat.mul_le_mul_right _ j.isLt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, hlen0, htail_len]; omega),
        List.getElem_append_right (by omega)]
      simp only [hlen0, Nat.add_sub_cancel_left]
      have hrec := ih (fun k => f k.succ) (fun k => hf k.succ) j
      rwa [List.getD_eq_getElem _ _ (by rw [htail_len]; exact hjlt)] at hrec

private theorem list_getD_append_left (A B : List ℕ) (i : ℕ) (hi : i < A.length) :
    (A ++ B).getD i 0 = A.getD i 0 := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hi,
    List.getD_eq_getElem _ _ hi]

private theorem list_getD_append_right (A B : List ℕ) (i : ℕ) (hi : A.length ≤ i) :
    (A ++ B).getD i 0 = B.getD (i - A.length) 0 := by
  by_cases hlt : i < (A ++ B).length
  · rw [List.getD_eq_getElem _ _ hlt, List.getElem_append_right hi,
      List.getD_eq_getElem _ _ (by simp at hlt; omega)]
  · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by simp at hlt; omega)]

/-- Exact parser round-trip for `DirectedSpectralData.sections`. -/
theorem parseDirectedSpectral_eq (d : DirectedSpectralData) :
    parseDirectedSpectral (Formalgo.Code.encode (Value := ℕ) d.sections) =
      DirectedSpectralData.toFlat d := by
  set raw := Formalgo.Code.encode (Value := ℕ) d.sections
  set sArc := (List.ofFn fun e : Fin d.m => [(d.tail e).val, (d.head e).val, d.cENum e]).flatMap
    fun r => r.length :: r
  set sVert := (List.ofFn fun v : Fin d.n => [d.piNum v, d.cVNum v]).flatMap
    fun r => r.length :: r
  have hlenA : sArc.length = 4 * d.m := by
    have := flatMap_ofFn_uniform_len (w := 3)
      (fun e : Fin d.m => [(d.tail e).val, (d.head e).val, d.cENum e]) (fun _ => rfl)
    linarith
  have hlenV : sVert.length = 3 * d.n := by
    have := flatMap_ofFn_uniform_len (w := 2)
      (fun v : Fin d.n => [d.piNum v, d.cVNum v]) (fun _ => rfl)
    linarith
  have hflat : raw =
      [3, 1, 7, d.n, d.m, d.U, d.eps, d.delta, d.kappaNum, d.kappaDen, d.m] ++
      sArc ++ [d.n] ++ sVert := by
    dsimp only [raw]
    rw [code_encode_sections]
    unfold DirectedSpectralData.sections encodeSec
    simp only [List.length_cons, List.length_nil, List.length_ofFn,
      List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append, List.append_assoc]
    rfl
  have hhdr : raw.getD 3 0 = d.n ∧ raw.getD 4 0 = d.m ∧ raw.getD 5 0 = d.U ∧
      raw.getD 6 0 = d.eps ∧ raw.getD 7 0 = d.delta ∧
      raw.getD 8 0 = d.kappaNum ∧ raw.getD 9 0 = d.kappaDen := by
    rw [hflat]
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.getD_cons_zero,
      List.getD_cons_succ, and_self]
  set off2 := 11 + 4 * d.m
  have harc : ∀ e : Fin d.m,
      raw.getD (11 + 4 * e.val + 1) 0 = (d.tail e).val ∧
      raw.getD (11 + 4 * e.val + 2) 0 = (d.head e).val ∧
      raw.getD (11 + 4 * e.val + 3) 0 = d.cENum e := by
    intro e
    have hstep : ∀ r : ℕ, r < 3 →
        raw.getD (11 + 4 * e.val + 1 + r) 0 = sArc.getD (e.val * 4 + 1 + r) 0 := by
      intro r hr
      rw [hflat]
      rw [list_getD_append_left _ _ _ (by simp [hlenA]; omega)]
      rw [list_getD_append_left _ _ _ (by simp [hlenA]; omega)]
      rw [list_getD_append_right _ _ _ (by simp; omega)]
      congr 1; simp; omega
    refine ⟨?_, ?_, ?_⟩
    · have := hstep 0 (by decide)
      have h1 := flatMap_ofFn_uniform_getD (w := 3)
        (fun e' : Fin d.m => [(d.tail e').val, (d.head e').val, d.cENum e'])
        (fun _ => rfl) e 0 (by decide)
      simpa using this.trans h1
    · have := hstep 1 (by decide)
      have h1 := flatMap_ofFn_uniform_getD (w := 3)
        (fun e' : Fin d.m => [(d.tail e').val, (d.head e').val, d.cENum e'])
        (fun _ => rfl) e 1 (by decide)
      simpa [show 11 + 4 * e.val + 1 + 1 = 11 + 4 * e.val + 2 by omega] using this.trans h1
    · have := hstep 2 (by decide)
      have h1 := flatMap_ofFn_uniform_getD (w := 3)
        (fun e' : Fin d.m => [(d.tail e').val, (d.head e').val, d.cENum e'])
        (fun _ => rfl) e 2 (by decide)
      simpa [show 11 + 4 * e.val + 1 + 2 = 11 + 4 * e.val + 3 by omega] using this.trans h1
  have hvert : ∀ v : Fin d.n,
      raw.getD (off2 + 1 + 3 * v.val + 1) 0 = d.piNum v ∧
      raw.getD (off2 + 1 + 3 * v.val + 2) 0 = d.cVNum v := by
    intro v
    have hpre : ([3, 1, 7, d.n, d.m, d.U, d.eps, d.delta, d.kappaNum, d.kappaDen, d.m] ++
        sArc ++ [d.n]).length = off2 + 1 := by simp [hlenA, off2]; omega
    have hstep : ∀ r : ℕ, r < 2 →
        raw.getD (off2 + 1 + 3 * v.val + 1 + r) 0 = sVert.getD (v.val * 3 + 1 + r) 0 := by
      intro r hr
      rw [hflat, list_getD_append_right _ _ _ (by rw [hpre]; omega), hpre]
      congr 1; omega
    refine ⟨?_, ?_⟩
    · have := hstep 0 (by decide)
      have h1 := flatMap_ofFn_uniform_getD (w := 2)
        (fun v' : Fin d.n => [d.piNum v', d.cVNum v']) (fun _ => rfl) v 0 (by decide)
      simpa using this.trans h1
    · have := hstep 1 (by decide)
      have h1 := flatMap_ofFn_uniform_getD (w := 2)
        (fun v' : Fin d.n => [d.piNum v', d.cVNum v']) (fun _ => rfl) v 1 (by decide)
      simpa [show off2 + 1 + 3 * v.val + 1 + 1 = off2 + 1 + 3 * v.val + 2 by omega] using
        this.trans h1
  unfold parseDirectedSpectral DirectedSpectralData.toFlat
  dsimp only
  rw [hhdr.1, hhdr.2.1, hhdr.2.2.1, hhdr.2.2.2.1, hhdr.2.2.2.2.1, hhdr.2.2.2.2.2.1,
    hhdr.2.2.2.2.2.2]
  refine Prod.ext rfl ?_
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · apply List.ext_getElem (by simp)
    intro i h1 _; simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact (harc ⟨i, by simpa using h1⟩).1
  · apply List.ext_getElem (by simp)
    intro i h1 _; simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact (harc ⟨i, by simpa using h1⟩).2.1
  · apply List.ext_getElem (by simp)
    intro i h1 _; simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact (harc ⟨i, by simpa using h1⟩).2.2
  · apply List.ext_getElem (by simp)
    intro i h1 _; simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact (hvert ⟨i, by simpa using h1⟩).1
  · apply List.ext_getElem (by simp)
    intro i h1 _; simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact (hvert ⟨i, by simpa using h1⟩).2

/-- Exact parser round-trip for `DirectedCutData.sections`. -/
theorem parseDirectedCut_eq (d : DirectedCutData) :
    parseDirectedCut (Formalgo.Code.encode (Value := ℕ) d.sections) =
      DirectedCutData.toFlat d := by
  set raw := Formalgo.Code.encode (Value := ℕ) d.sections
  set sArc := (List.ofFn fun e : Fin d.m => [(d.tail e).val, (d.head e).val, d.cENum e]).flatMap
    fun r => r.length :: r
  set sVert := (List.ofFn fun v : Fin d.n => [d.piNum v, d.cVNum v]).flatMap
    fun r => r.length :: r
  have hlenA : sArc.length = 4 * d.m := by
    have := flatMap_ofFn_uniform_len (w := 3)
      (fun e : Fin d.m => [(d.tail e).val, (d.head e).val, d.cENum e]) (fun _ => rfl)
    linarith
  have hlenV : sVert.length = 3 * d.n := by
    have := flatMap_ofFn_uniform_len (w := 2)
      (fun v : Fin d.n => [d.piNum v, d.cVNum v]) (fun _ => rfl)
    linarith
  have hflat : raw =
      [3, 1, 6, d.n, d.m, d.U, d.delta, d.kappaNum, d.kappaDen, d.m] ++
      sArc ++ [d.n] ++ sVert := by
    dsimp only [raw]
    rw [code_encode_sections]
    unfold DirectedCutData.sections encodeSec
    simp only [List.length_cons, List.length_nil, List.length_ofFn,
      List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append, List.append_assoc]
    rfl
  have hhdr : raw.getD 3 0 = d.n ∧ raw.getD 4 0 = d.m ∧ raw.getD 5 0 = d.U ∧
      raw.getD 6 0 = d.delta ∧ raw.getD 7 0 = d.kappaNum ∧ raw.getD 8 0 = d.kappaDen := by
    rw [hflat]
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.getD_cons_zero,
      List.getD_cons_succ, and_self]
  set off2 := 10 + 4 * d.m
  have harc : ∀ e : Fin d.m,
      raw.getD (10 + 4 * e.val + 1) 0 = (d.tail e).val ∧
      raw.getD (10 + 4 * e.val + 2) 0 = (d.head e).val ∧
      raw.getD (10 + 4 * e.val + 3) 0 = d.cENum e := by
    intro e
    have hstep : ∀ r : ℕ, r < 3 →
        raw.getD (10 + 4 * e.val + 1 + r) 0 = sArc.getD (e.val * 4 + 1 + r) 0 := by
      intro r hr
      rw [hflat]
      rw [list_getD_append_left _ _ _ (by simp [hlenA]; omega)]
      rw [list_getD_append_left _ _ _ (by simp [hlenA]; omega)]
      rw [list_getD_append_right _ _ _ (by simp; omega)]
      congr 1; simp; omega
    refine ⟨?_, ?_, ?_⟩
    · have := hstep 0 (by decide)
      have h1 := flatMap_ofFn_uniform_getD (w := 3)
        (fun e' : Fin d.m => [(d.tail e').val, (d.head e').val, d.cENum e'])
        (fun _ => rfl) e 0 (by decide)
      simpa using this.trans h1
    · have := hstep 1 (by decide)
      have h1 := flatMap_ofFn_uniform_getD (w := 3)
        (fun e' : Fin d.m => [(d.tail e').val, (d.head e').val, d.cENum e'])
        (fun _ => rfl) e 1 (by decide)
      simpa [show 10 + 4 * e.val + 1 + 1 = 10 + 4 * e.val + 2 by omega] using this.trans h1
    · have := hstep 2 (by decide)
      have h1 := flatMap_ofFn_uniform_getD (w := 3)
        (fun e' : Fin d.m => [(d.tail e').val, (d.head e').val, d.cENum e'])
        (fun _ => rfl) e 2 (by decide)
      simpa [show 10 + 4 * e.val + 1 + 2 = 10 + 4 * e.val + 3 by omega] using this.trans h1
  have hvert : ∀ v : Fin d.n,
      raw.getD (off2 + 1 + 3 * v.val + 1) 0 = d.piNum v ∧
      raw.getD (off2 + 1 + 3 * v.val + 2) 0 = d.cVNum v := by
    intro v
    have hpre : ([3, 1, 6, d.n, d.m, d.U, d.delta, d.kappaNum, d.kappaDen, d.m] ++
        sArc ++ [d.n]).length = off2 + 1 := by simp [hlenA, off2]; omega
    have hstep : ∀ r : ℕ, r < 2 →
        raw.getD (off2 + 1 + 3 * v.val + 1 + r) 0 = sVert.getD (v.val * 3 + 1 + r) 0 := by
      intro r hr
      rw [hflat, list_getD_append_right _ _ _ (by rw [hpre]; omega), hpre]
      congr 1; omega
    refine ⟨?_, ?_⟩
    · have := hstep 0 (by decide)
      have h1 := flatMap_ofFn_uniform_getD (w := 2)
        (fun v' : Fin d.n => [d.piNum v', d.cVNum v']) (fun _ => rfl) v 0 (by decide)
      simpa using this.trans h1
    · have := hstep 1 (by decide)
      have h1 := flatMap_ofFn_uniform_getD (w := 2)
        (fun v' : Fin d.n => [d.piNum v', d.cVNum v']) (fun _ => rfl) v 1 (by decide)
      simpa [show off2 + 1 + 3 * v.val + 1 + 1 = off2 + 1 + 3 * v.val + 2 by omega] using
        this.trans h1
  unfold parseDirectedCut DirectedCutData.toFlat
  dsimp only
  rw [hhdr.1, hhdr.2.1, hhdr.2.2.1, hhdr.2.2.2.1, hhdr.2.2.2.2.1, hhdr.2.2.2.2.2]
  refine Prod.ext rfl ?_
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · apply List.ext_getElem (by simp)
    intro i h1 _; simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact (harc ⟨i, by simpa using h1⟩).1
  · apply List.ext_getElem (by simp)
    intro i h1 _; simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact (harc ⟨i, by simpa using h1⟩).2.1
  · apply List.ext_getElem (by simp)
    intro i h1 _; simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact (harc ⟨i, by simpa using h1⟩).2.2
  · apply List.ext_getElem (by simp)
    intro i h1 _; simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact (hvert ⟨i, by simpa using h1⟩).1
  · apply List.ext_getElem (by simp)
    intro i h1 _; simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact (hvert ⟨i, by simpa using h1⟩).2

private theorem inputMetric_le_of_code_bounds {A : Type*} [Formalgo.Code A ℕ] (x : A) (M : ℕ)
    (hlen : (Formalgo.Code.encode (Value := ℕ) x).length ≤ M)
    (hwords : ∀ w ∈ Formalgo.Code.encode (Value := ℕ) x, w ≤ M) :
    inputMetric x ≤ M := by
  unfold inputMetric
  dsimp only
  have aux : ∀ (ws : List ℕ) (init : ℕ), init ≤ M → (∀ w ∈ ws, w ≤ M) → ws.foldr max init ≤ M := by
    intro ws
    induction ws with
    | nil => intro init h _; exact h
    | cons a rest ih =>
      intro init hinit hws
      simp only [List.foldr_cons]
      exact max_le (hws a List.mem_cons_self)
        (ih init hinit fun w hw => hws w (List.mem_cons_of_mem a hw))
  exact aux _ _ hlen hwords

/-- Flat stream length bound for `SpectralSolveInput`. -/
theorem spectralSolve_encode_len_le (x : SpectralSolveInput) :
    (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)).length ≤
      16 * (x.1.n + x.1.m + 1) := by
  let d := x.1
  change (Formalgo.Code.encode (Value := ℕ) d.sections).length ≤ 16 * (d.n + d.m + 1)
  rw [code_encode_sections]
  unfold DirectedSpectralData.sections encodeSec
  simp only [List.length_cons, List.length_nil, List.length_ofFn,
    List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.cons_append, List.nil_append, List.length_append]
  have h1 := flatMap_ofFn_uniform_len (w := 3)
    (fun e : Fin d.m => [(d.tail e).val, (d.head e).val, d.cENum e]) (fun _ => rfl)
  have h2 := flatMap_ofFn_uniform_len (w := 2)
    (fun v : Fin d.n => [d.piNum v, d.cVNum v]) (fun _ => rfl)
  omega

/-- Encoding `inputMetric` bound for `SpectralSolveInput`. -/
theorem spectralSolve_encode_metric_le (x : SpectralSolveInput) :
    inputMetric (PublicInput.encode x) ≤
      20 * (PublicInput.R x + 2) ^ 2 := by
  rcases x with ⟨d, h⟩
  have hlen := spectralSolve_encode_len_le ⟨d, h⟩
  dsimp only at hlen
  have hR4 : 4 ≤ PublicInput.R (⟨d, h⟩ : SpectralSolveInput) := by
    change 4 ≤ 2 * (2 + d.n + d.m + d.U); omega
  have hnm : d.n + d.m + 1 ≤ PublicInput.R (⟨d, h⟩ : SpectralSolveInput) := by
    change d.n + d.m + 1 ≤ 2 * (2 + d.n + d.m + d.U); omega
  have hRle : PublicInput.R (⟨d, h⟩ : SpectralSolveInput) ≤
      (PublicInput.R (⟨d, h⟩ : SpectralSolveInput) + 2) ^ 2 := by nlinarith
  refine inputMetric_le_of_code_bounds (PublicInput.encode (⟨d, h⟩ : SpectralSolveInput))
    (20 * (PublicInput.R (⟨d, h⟩ : SpectralSolveInput) + 2) ^ 2)
    (by omega) fun w hw => ?_
  change w ∈ Formalgo.Code.encode (Value := ℕ) d.sections at hw
  rw [code_encode_sections] at hw
  unfold DirectedSpectralData.sections encodeSec at hw
  simp only [List.length_cons, List.length_nil, List.length_ofFn,
    List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.cons_append, List.nil_append, List.mem_cons, List.mem_append,
    List.mem_flatMap, List.mem_ofFn] at hw
  have hn : d.n ≤ PublicInput.R (⟨d, h⟩ : SpectralSolveInput) := by
    change d.n ≤ 2 * (2 + d.n + d.m + d.U); omega
  have hm : d.m ≤ PublicInput.R (⟨d, h⟩ : SpectralSolveInput) := by
    change d.m ≤ 2 * (2 + d.n + d.m + d.U); omega
  have hU : d.U ≤ PublicInput.R (⟨d, h⟩ : SpectralSolveInput) := by
    change d.U ≤ 2 * (2 + d.n + d.m + d.U); omega
  have hU2 : d.U ^ 2 ≤ (PublicInput.R (⟨d, h⟩ : SpectralSolveInput) + 2) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have heps : d.eps ≤ d.U := h.eps_le
  have hdel : d.delta ≤ d.U := h.delta_le
  have hkN : d.kappaNum ≤ d.U ^ 2 := h.kappaNum_le
  have hkD : d.kappaDen ≤ d.U := h.kappaDen_le
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    ⟨_, ⟨e, rfl⟩, he⟩ | rfl | ⟨_, ⟨v, rfl⟩, hv⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · omega
    · have := (d.tail e).isLt; omega
    · have := (d.head e).isLt; omega
    · have := h.cE_le e; omega
  · omega
  · simp only [List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · omega
    · have := h.pi_le v; omega
    · have := h.cV_le v; omega

/-- Flat stream length bound for `DirectedCutInput`. -/
theorem directedCut_encode_len_le (x : DirectedCutInput) :
    (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)).length ≤
      16 * (x.1.n + x.1.m + 1) := by
  let d := x.1
  change (Formalgo.Code.encode (Value := ℕ) d.sections).length ≤ 16 * (d.n + d.m + 1)
  rw [code_encode_sections]
  unfold DirectedCutData.sections encodeSec
  simp only [List.length_cons, List.length_nil, List.length_ofFn,
    List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.cons_append, List.nil_append, List.length_append]
  have h1 := flatMap_ofFn_uniform_len (w := 3)
    (fun e : Fin d.m => [(d.tail e).val, (d.head e).val, d.cENum e]) (fun _ => rfl)
  have h2 := flatMap_ofFn_uniform_len (w := 2)
    (fun v : Fin d.n => [d.piNum v, d.cVNum v]) (fun _ => rfl)
  omega

/-- Encoding `inputMetric` bound for `DirectedCutInput`. -/
theorem directedCut_encode_metric_le (x : DirectedCutInput) :
    inputMetric (PublicInput.encode x) ≤
      20 * (PublicInput.R x + 2) ^ 2 := by
  rcases x with ⟨d, h⟩
  have hlen := directedCut_encode_len_le ⟨d, h⟩
  dsimp only at hlen
  have hR4 : 4 ≤ PublicInput.R (⟨d, h⟩ : DirectedCutInput) := by
    change 4 ≤ 2 * (2 + d.n + d.m + d.U); omega
  have hnm : d.n + d.m + 1 ≤ PublicInput.R (⟨d, h⟩ : DirectedCutInput) := by
    change d.n + d.m + 1 ≤ 2 * (2 + d.n + d.m + d.U); omega
  have hRle : PublicInput.R (⟨d, h⟩ : DirectedCutInput) ≤
      (PublicInput.R (⟨d, h⟩ : DirectedCutInput) + 2) ^ 2 := by nlinarith
  refine inputMetric_le_of_code_bounds (PublicInput.encode (⟨d, h⟩ : DirectedCutInput))
    (20 * (PublicInput.R (⟨d, h⟩ : DirectedCutInput) + 2) ^ 2)
    (by omega) fun w hw => ?_
  change w ∈ Formalgo.Code.encode (Value := ℕ) d.sections at hw
  rw [code_encode_sections] at hw
  unfold DirectedCutData.sections encodeSec at hw
  simp only [List.length_cons, List.length_nil, List.length_ofFn,
    List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.cons_append, List.nil_append, List.mem_cons, List.mem_append,
    List.mem_flatMap, List.mem_ofFn] at hw
  have hn : d.n ≤ PublicInput.R (⟨d, h⟩ : DirectedCutInput) := by
    change d.n ≤ 2 * (2 + d.n + d.m + d.U); omega
  have hm : d.m ≤ PublicInput.R (⟨d, h⟩ : DirectedCutInput) := by
    change d.m ≤ 2 * (2 + d.n + d.m + d.U); omega
  have hU : d.U ≤ PublicInput.R (⟨d, h⟩ : DirectedCutInput) := by
    change d.U ≤ 2 * (2 + d.n + d.m + d.U); omega
  have hU2 : d.U ^ 2 ≤ (PublicInput.R (⟨d, h⟩ : DirectedCutInput) + 2) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have hdel : d.delta ≤ d.U := h.delta_le
  have hkN : d.kappaNum ≤ d.U ^ 2 := h.kappaNum_le
  have hkD : d.kappaDen ≤ d.U := h.kappaDen_le
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    ⟨_, ⟨e, rfl⟩, he⟩ | rfl | ⟨_, ⟨v, rfl⟩, hv⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · omega
    · have := (d.tail e).isLt; omega
    · have := (d.head e).isLt; omega
    · have := h.cE_le e; omega
  · omega
  · simp only [List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · omega
    · have := h.pi_le v; omega
    · have := h.cV_le v; omega

end BlockFlow.Word.DirectedSpectral
