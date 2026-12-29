import BlockFlow.Word.Setup.Arith
import Engine.RationalRank
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.WordSpec
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.DualCert

set_option linter.all false

/-!
# Pure Mathematical Specifications for Directed Spectral Sweep Kernels

Functional word-RAM definitions and exact mathematical correctness proofs for the two
Part III sorting-and-sweep subroutines:

1. **`breakpointMin`**: exact 1D global minimizer of `DualCert.piecewiseK` on `[0, ∞)` in
   `O(N log(L · D + 2))` time via `Arith.radixSort` and a monotone right-derivative scan
   (zero cross-multiplication of `K(τ)` and zero equal-breakpoint grouping required).
2. **`thresholdSweep`**: exact balanced threshold-cut sweep over all proper threshold cuts
   `S_t = {v | score[v] ≤ t}` of a `DirectedCutData` graph in `O((n + m) log(n + S_max + 2))`
   time, computing exact `cutCost G c S_j` and `cutCost G c S_jᶜ` (with exact `∞` handling via
   `cBar = ∑ cV + ∑ cE + 1`) by two passes of an event-sorted incremental `forwardCutArray`.
-/

set_option autoImplicit false

namespace BlockFlow.Word.DirectedSpectral

open Engine Engine.Coordinates
open BlockFlow.Word.Setup
open Formalgo.Algorithms.DirectedSpectralCuts.Math
open Formalgo.Algorithms.DirectedSpectralCuts.Word

/-! ## Helper Lemmas for `List` and `Finset` Sums -/

private theorem foldl_range_nat_sum (N : ℕ) (f : ℕ → ℕ) :
    (List.range N).foldl (fun acc i => acc + f i) 0 =
      ∑ i : Fin N, f i.val := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Fin.sum_univ_castSucc]
    rfl

private theorem list_sum_map_perm {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) (f : α → ℕ) :
    (l₁.map f).sum = (l₂.map f).sum :=
  (h.map f).sum_eq

private theorem list_sum_filter_le {α : Type*} (l : List α) (p : α → Bool) (f : α → ℕ) :
    ((l.filter p).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases p a <;> simp <;> omega

private theorem list_sum_map_range_filter (N : ℕ) (p : ℕ → Bool) (f : ℕ → ℕ) :
    (((List.range N).filter p).map f).sum =
      ∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i => p i.val = true), f i.val := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil,
      List.map_append, List.sum_append, ih]
    simp only [Finset.sum_filter]
    rw [Fin.sum_univ_castSucc]
    cases hp : p N
    · simp [hp]
    · simp [hp]

private theorem list_sum_map_range (N : ℕ) (f : ℕ → ℕ) :
    ((List.range N).map f).sum = ∑ i : Fin N, f i.val := by
  have h := list_sum_map_range_filter N (fun _ => true) f
  simpa using h

private theorem read_entry_eq_getElem {l : List Arith.Entry} {i : ℕ} (hi : i < l.length) :
    Coordinates.read l i = l[i]'hi := by
  simp [Coordinates.read, List.getElem?_eq_getElem hi]

private theorem getD_set_nat_eq {l : List ℕ} {i v : ℕ} (hi : i < l.length) :
    (l.set i v).getD i 0 = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hi, Option.getD_some]

private theorem getD_set_nat_ne {l : List ℕ} {i j v : ℕ} (hne : i ≠ j) :
    (l.set i v).getD j 0 = l.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne, ← List.getD_eq_getElem?_getD]

/-! ## Part 1: Exact 1D Breakpoint Minimizer (`breakpointMin`) -/

/-- Input to `breakpointMin`: `((N, L, D), (cap, len, dpPos, dpNeg))`
representing `N` items with `cap[i] ≥ 0`, `0 ≤ len[i] ≤ L`, and signed
`dp[i] = dpPos[i] - dpNeg[i]` with `dpPos[i] - dpNeg[i] ≤ D` (`1 ≤ D`) whenever
`dpNeg[i] < dpPos[i]`. -/
abbrev BreakpointInput := (ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ)

/-- Radix-sort entry `(key, (slopeWeight, idx))` for item `i`.
Items with `dpNeg[i] < dpPos[i]` and `0 < len[i]` receive exact order-preserving key
`len[i] * (D * D) / (dpPos[i] - dpNeg[i]) ≥ 1`; all other items are zero-weight sentinels
with key `0`. -/
def bpEntry (x : BreakpointInput) (i : ℕ) : Arith.Entry :=
  let D := x.1.2.2
  let c := x.2.1.getD i 0
  let l := x.2.2.1.getD i 0
  let p := x.2.2.2.1.getD i 0
  let q := x.2.2.2.2.getD i 0
  if q < p then
    if 0 < l then
      let d := p - q
      ((l * (D * D)) / d, (c * d, i))
    else (0, (0, x.1.1))
  else (0, (0, x.1.1))

/-- Fold step accumulating `(posSlope, initNegSlope)` over items `0..N-1`. -/
def bpSlopeStep (x : BreakpointInput) (acc : ℕ × ℕ) (i : ℕ) : ℕ × ℕ :=
  let c := x.2.1.getD i 0
  let l := x.2.2.1.getD i 0
  let p := x.2.2.2.1.getD i 0
  let q := x.2.2.2.2.getD i 0
  if q < p then
    if 0 < l then (acc.1, acc.2 + c * (p - q)) else acc
  else (acc.1 + c * (q - p), acc.2)

/-- Right-derivative scan step over the sorted breakpoint entries.
State: `(curNegSlope, found, tauNum, tauDen)`. -/
def bpScanStep (x : (BreakpointInput × ℕ) × List Arith.Entry)
    (st : ℕ × ℕ × ℕ × ℕ) (j : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let posSlope := x.1.2
  let curNeg := st.1
  let found := st.2.1
  if found = 0 then
    let e := Coordinates.read x.2 j
    let nextNeg := curNeg - e.2.1
    if nextNeg ≤ posSlope then
      let idx := e.2.2
      let l := x.1.1.2.2.1.getD idx 0
      let p := x.1.1.2.2.2.1.getD idx 0
      let q := x.1.1.2.2.2.2.getD idx 0
      (nextNeg, 1, l, p - q)
    else
      (nextNeg, 0, st.2.2.1, st.2.2.2)
  else st

/-- Exact 1D breakpoint minimizer returning `(tauNum, tauDen)`. -/
def breakpointMin (x : BreakpointInput) : ℕ × ℕ :=
  let N := x.1.1
  let L := x.1.2.1
  let D := x.1.2.2
  let entries := (List.range N).map (bpEntry x)
  let slopes := (List.range N).foldl (bpSlopeStep x) (0, 0)
  let posSlope := slopes.1
  let initNeg := slopes.2
  let sorted := Arith.radixSort (L * (D * D)) entries
  let initSt : ℕ × ℕ × ℕ × ℕ :=
    if initNeg ≤ posSlope then (initNeg, 1, 0, 1) else (initNeg, 0, 0, 1)
  let finSt := (List.range N).foldl (bpScanStep ((x, posSlope), sorted)) initSt
  (finSt.2.2.1, finSt.2.2.2)

/-- Pure algebraic global optimality for `piecewiseK` from right/left derivative signs:
if `τ* ≥ 0` satisfies `∑_{b_i > τ*} cap_i dp_i ≤ posSlope` and (either `τ* = 0` or
`posSlope ≤ ∑_{b_i ≥ τ*} cap_i dp_i`), then `K(τ*) ≤ K(τ)` for every `τ ≥ 0`. -/
theorem piecewiseK_min_of_slopes {N : ℕ} {cap len dp : Fin N → ℝ}
    (hcap : ∀ i, 0 ≤ cap i) (hlen : ∀ i, 0 ≤ len i)
    {τstar : ℝ} (hτstar : 0 ≤ τstar)
    (hright :
      ∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i => 0 < len i ∧ 0 < dp i ∧
        τstar < len i / dp i), cap i * dp i ≤
      ∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i => dp i ≤ 0), cap i * (-dp i))
    (hleft : τstar = 0 ∨
      ∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i => dp i ≤ 0), cap i * (-dp i) ≤
      ∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i => 0 < len i ∧ 0 < dp i ∧
        τstar ≤ len i / dp i), cap i * dp i)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    piecewiseK cap len dp τstar ≤ piecewiseK cap len dp τ := by
  classical
  unfold piecewiseK
  rcases le_or_gt τstar τ with hge | hlt
  · -- Case 1: `τstar ≤ τ`, compare `K(τ) - K(τstar) ≥ (τ - τstar) * (posSlope - negSlope)`.
    have hdiff : ∀ i : Fin N,
        (τ - τstar) *
          ((if dp i ≤ 0 then cap i * (-dp i) else 0) -
           (if 0 < len i ∧ 0 < dp i ∧ τstar < len i / dp i then cap i * dp i else 0)) ≤
          cap i * max (len i - τ * dp i) 0 - cap i * max (len i - τstar * dp i) 0 := by
      intro i
      by_cases hdp0 : dp i ≤ 0
      · have hnot : ¬ (0 < len i ∧ 0 < dp i ∧ τstar < len i / dp i) := fun h => by linarith [h.2.1]
        rw [if_pos hdp0, if_neg hnot, sub_zero]
        have h1 : 0 ≤ len i - τ * dp i := by nlinarith [hlen i]
        have h2 : 0 ≤ len i - τstar * dp i := by nlinarith [hlen i]
        rw [max_eq_left h1, max_eq_left h2]
        linarith
      · push Not at hdp0
        rw [if_neg (not_le_of_gt hdp0), zero_sub]
        by_cases hact : 0 < len i ∧ 0 < dp i ∧ τstar < len i / dp i
        · rw [if_pos hact]
          have hst : 0 ≤ len i - τstar * dp i := by
            have := (lt_div_iff₀ hdp0).mp hact.2.2
            linarith
          rw [max_eq_left hst]
          have hm : len i - τ * dp i ≤ max (len i - τ * dp i) 0 := le_max_left _ _
          have hmul := mul_le_mul_of_nonneg_left hm (hcap i)
          linarith
        · rw [if_neg hact, neg_zero, mul_zero]
          have hst : len i - τstar * dp i ≤ 0 := by
            rcases eq_or_lt_of_le (hlen i) with hl0 | hlpos
            · rw [← hl0]; nlinarith
            · have hle_div : len i / dp i ≤ τstar := by
                by_contra hgt
                push Not at hgt
                exact hact ⟨hlpos, hdp0, hgt⟩
              have := (div_le_iff₀ hdp0).mp hle_div
              linarith
          rw [max_eq_right hst, mul_zero, sub_zero]
          exact mul_nonneg (hcap i) (le_max_right _ _)
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) (fun i _ => hdiff i)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_filter, ← Finset.sum_filter] at hsum
    have hpos : 0 ≤ (τ - τstar) *
        ((∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i => dp i ≤ 0), cap i * (-dp i)) -
         (∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i => 0 < len i ∧ 0 < dp i ∧
            τstar < len i / dp i), cap i * dp i)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · -- Case 2: `0 ≤ τ < τstar`, so `τstar > 0` and `hleft` gives `posSlope ≤ leftNegSlope`.
    have hleft' :
        ∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i => dp i ≤ 0), cap i * (-dp i) ≤
        ∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i => 0 < len i ∧ 0 < dp i ∧
          τstar ≤ len i / dp i), cap i * dp i := by
      rcases hleft with rfl | h
      · linarith
      · exact h
    have hdiff : ∀ i : Fin N,
        (τstar - τ) *
          ((if 0 < len i ∧ 0 < dp i ∧ τstar ≤ len i / dp i then cap i * dp i else 0) -
           (if dp i ≤ 0 then cap i * (-dp i) else 0)) ≤
          cap i * max (len i - τ * dp i) 0 - cap i * max (len i - τstar * dp i) 0 := by
      intro i
      by_cases hdp0 : dp i ≤ 0
      · have hnot : ¬ (0 < len i ∧ 0 < dp i ∧ τstar ≤ len i / dp i) := fun h => by linarith [h.2.1]
        rw [if_pos hdp0, if_neg hnot, zero_sub]
        have h1 : 0 ≤ len i - τ * dp i := by nlinarith [hlen i]
        have h2 : 0 ≤ len i - τstar * dp i := by nlinarith [hlen i]
        rw [max_eq_left h1, max_eq_left h2]
        linarith
      · push Not at hdp0
        rw [if_neg (not_le_of_gt hdp0), sub_zero]
        by_cases hact : 0 < len i ∧ 0 < dp i ∧ τstar ≤ len i / dp i
        · rw [if_pos hact]
          have hst : 0 ≤ len i - τstar * dp i := by
            have := (le_div_iff₀ hdp0).mp hact.2.2
            linarith
          have ht : 0 ≤ len i - τ * dp i := by nlinarith
          rw [max_eq_left hst, max_eq_left ht]
          linarith
        · rw [if_neg hact, mul_zero]
          have hst : len i - τstar * dp i ≤ 0 := by
            rcases eq_or_lt_of_le (hlen i) with hl0 | hlpos
            · rw [← hl0]; nlinarith
            · have hlt_div : len i / dp i < τstar := by
                by_contra hge
                push Not at hge
                exact hact ⟨hlpos, hdp0, hge⟩
              have := (div_lt_iff₀ hdp0).mp hlt_div
              linarith
          rw [max_eq_right hst, mul_zero, sub_zero]
          exact mul_nonneg (hcap i) (le_max_right _ _)
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) (fun i _ => hdiff i)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_filter, ← Finset.sum_filter] at hsum
    have hpos : 0 ≤ (τstar - τ) *
        ((∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i => 0 < len i ∧ 0 < dp i ∧
            τstar ≤ len i / dp i), cap i * dp i) -
         (∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i => dp i ≤ 0), cap i * (-dp i))) :=
      mul_nonneg (by linarith) (by linarith)
    linarith

private theorem bpSlope_foldl (x : BreakpointInput) (k : ℕ) (hk : k ≤ x.1.1) :
    let res := (List.range k).foldl (bpSlopeStep x) (0, 0)
    res.1 = ∑ i ∈ (Finset.univ : Finset (Fin x.1.1)).filter
        (fun i => i.val < k ∧ x.2.2.2.1.getD i.val 0 ≤ x.2.2.2.2.getD i.val 0),
        x.2.1.getD i.val 0 * (x.2.2.2.2.getD i.val 0 - x.2.2.2.1.getD i.val 0) ∧
    res.2 = ∑ i ∈ (Finset.univ : Finset (Fin x.1.1)).filter
        (fun i => i.val < k ∧ x.2.2.2.2.getD i.val 0 < x.2.2.2.1.getD i.val 0 ∧
          0 < x.2.2.1.getD i.val 0),
        x.2.1.getD i.val 0 * (x.2.2.2.1.getD i.val 0 - x.2.2.2.2.getD i.val 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hsplit1 :
        (Finset.univ : Finset (Fin x.1.1)).filter
          (fun i => i.val < k + 1 ∧ x.2.2.2.1.getD i.val 0 ≤ x.2.2.2.2.getD i.val 0) =
        ((Finset.univ : Finset (Fin x.1.1)).filter
          (fun i => i.val < k ∧ x.2.2.2.1.getD i.val 0 ≤ x.2.2.2.2.getD i.val 0)) ∪
        (if x.2.2.2.1.getD k 0 ≤ x.2.2.2.2.getD k 0 then {(⟨k, by omega⟩ : Fin x.1.1)} else ∅) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hle
      · simp only [Finset.mem_singleton, Fin.ext_iff]
        constructor
        · rintro ⟨hlt, hi⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | rfl
          · exact Or.inl ⟨hlt', hi⟩
          · exact Or.inr rfl
        · rintro (⟨hlt', hi⟩ | rfl)
          · exact ⟨by omega, hi⟩
          · exact ⟨by omega, hle⟩
      · simp only [Finset.notMem_empty, or_false]
        constructor
        · rintro ⟨hlt, hi⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | rfl
          · exact ⟨hlt', hi⟩
          · exact absurd hi hle
        · rintro ⟨hlt', hi⟩
          exact ⟨by omega, hi⟩
    have hsplit2 :
        (Finset.univ : Finset (Fin x.1.1)).filter
          (fun i => i.val < k + 1 ∧ x.2.2.2.2.getD i.val 0 < x.2.2.2.1.getD i.val 0 ∧
            0 < x.2.2.1.getD i.val 0) =
        ((Finset.univ : Finset (Fin x.1.1)).filter
          (fun i => i.val < k ∧ x.2.2.2.2.getD i.val 0 < x.2.2.2.1.getD i.val 0 ∧
            0 < x.2.2.1.getD i.val 0)) ∪
        (if x.2.2.2.2.getD k 0 < x.2.2.2.1.getD k 0 ∧ 0 < x.2.2.1.getD k 0 then
          {(⟨k, by omega⟩ : Fin x.1.1)} else ∅) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hcond
      · simp only [Finset.mem_singleton, Fin.ext_iff]
        constructor
        · rintro ⟨hlt, hi⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | rfl
          · exact Or.inl ⟨hlt', hi⟩
          · exact Or.inr rfl
        · rintro (⟨hlt', hi⟩ | rfl)
          · exact ⟨by omega, hi⟩
          · exact ⟨by omega, hcond⟩
      · simp only [Finset.notMem_empty, or_false]
        constructor
        · rintro ⟨hlt, hi⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | rfl
          · exact ⟨hlt', hi⟩
          · exact absurd hi hcond
        · rintro ⟨hlt', hi⟩
          exact ⟨by omega, hi⟩
    have hdisj1 : Disjoint
        ((Finset.univ : Finset (Fin x.1.1)).filter
          (fun i => i.val < k ∧ x.2.2.2.1.getD i.val 0 ≤ x.2.2.2.2.getD i.val 0))
        (if x.2.2.2.1.getD k 0 ≤ x.2.2.2.2.getD k 0 then
          {(⟨k, by omega⟩ : Fin x.1.1)} else ∅) := by
      split_ifs
      · simp
      · exact Finset.disjoint_empty_right _
    have hdisj2 : Disjoint
        ((Finset.univ : Finset (Fin x.1.1)).filter
          (fun i => i.val < k ∧ x.2.2.2.2.getD i.val 0 < x.2.2.2.1.getD i.val 0 ∧
            0 < x.2.2.1.getD i.val 0))
        (if x.2.2.2.2.getD k 0 < x.2.2.2.1.getD k 0 ∧ 0 < x.2.2.1.getD k 0 then
          {(⟨k, by omega⟩ : Fin x.1.1)} else ∅) := by
      split_ifs
      · simp
      · exact Finset.disjoint_empty_right _
    rw [hsplit1, hsplit2, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
    dsimp only [bpSlopeStep]
    by_cases hqp : x.2.2.2.2.getD k 0 < x.2.2.2.1.getD k 0
    · have hnotle : ¬ x.2.2.2.1.getD k 0 ≤ x.2.2.2.2.getD k 0 := by omega
      rw [if_pos hqp, if_neg hnotle]
      by_cases hl : 0 < x.2.2.1.getD k 0
      · rw [if_pos hl, if_pos ⟨hqp, hl⟩]
        simp [ih1, ih2]
      · rw [if_neg hl, if_neg (fun h => hl h.2)]
        simp [ih1, ih2]
    · have hle : x.2.2.2.1.getD k 0 ≤ x.2.2.2.2.getD k 0 := by omega
      rw [if_neg hqp, if_pos hle, if_neg (fun h => hqp h.1)]
      simp [ih1, ih2]

private theorem bpEntry_key_le (x : BreakpointInput)
    (hL : ∀ i : Fin x.1.1, x.2.2.1.getD i.val 0 ≤ x.1.2.1)
    {e : Arith.Entry} (he : e ∈ (List.range x.1.1).map (bpEntry x)) :
    e.1 ≤ x.1.2.1 * (x.1.2.2 * x.1.2.2) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
  have hi' : i < x.1.1 := List.mem_range.mp hi
  unfold bpEntry
  dsimp only
  split_ifs with h1 h2
  · have hdiv : x.2.2.1.getD i 0 * (x.1.2.2 * x.1.2.2) /
        (x.2.2.2.1.getD i 0 - x.2.2.2.2.getD i 0) ≤
        x.2.2.1.getD i 0 * (x.1.2.2 * x.1.2.2) := Nat.div_le_self _ _
    exact hdiv.trans (Nat.mul_le_mul_right _ (hL ⟨i, hi'⟩))
  · exact Nat.zero_le _
  · exact Nat.zero_le _

private theorem bpEntry_pos_of_weight_pos (x : BreakpointInput)
    (_hD : 1 ≤ x.1.2.2)
    (hdp : ∀ i : Fin x.1.1,
      x.2.2.2.2.getD i.val 0 < x.2.2.2.1.getD i.val 0 →
      x.2.2.2.1.getD i.val 0 - x.2.2.2.2.getD i.val 0 ≤ x.1.2.2)
    {i : ℕ} (hi : i < x.1.1) (hw : 0 < (bpEntry x i).2.1) :
    0 < (bpEntry x i).1 ∧ (bpEntry x i).2.2 = i ∧
      0 < x.2.2.1.getD i 0 ∧ x.2.2.2.2.getD i 0 < x.2.2.2.1.getD i 0 := by
  unfold bpEntry at hw ⊢
  dsimp only at hw ⊢
  split_ifs at hw ⊢ with h1 h2
  · have hd_pos : 0 < x.2.2.2.1.getD i 0 - x.2.2.2.2.getD i 0 := by omega
    have hd_le : x.2.2.2.1.getD i 0 - x.2.2.2.2.getD i 0 ≤ x.1.2.2 := hdp ⟨i, hi⟩ h1
    have hD2 : x.2.2.2.1.getD i 0 - x.2.2.2.2.getD i 0 ≤
        x.2.2.1.getD i 0 * (x.1.2.2 * x.1.2.2) := by
      calc
        x.2.2.2.1.getD i 0 - x.2.2.2.2.getD i 0 ≤ x.1.2.2 := hd_le
        _ ≤ x.1.2.2 * x.1.2.2 := Nat.le_mul_self _
        _ ≤ x.2.2.1.getD i 0 * (x.1.2.2 * x.1.2.2) := Nat.le_mul_of_pos_left _ h2
    exact ⟨Nat.div_pos hD2 hd_pos, rfl, h2, h1⟩
  · simp at hw
  · simp at hw

private theorem bpScan_foldl_inv (x : BreakpointInput) (posSlope : ℕ)
    (sorted : List Arith.Entry) (hN : sorted.length = x.1.1)
    (hinit : posSlope < (sorted.map (fun e => e.2.1)).sum) (k : ℕ) (hk : k ≤ x.1.1) :
    let st := (List.range k).foldl (bpScanStep ((x, posSlope), sorted))
      ((sorted.map (fun e => e.2.1)).sum, 0, 0, 1)
    (st.2.1 = 0 ∧ st.1 = ((sorted.drop k).map (fun e => e.2.1)).sum ∧ posSlope < st.1) ∨
    (st.2.1 = 1 ∧ ∃ (j : ℕ) (hj : j < k),
      let e := sorted[j]'(by omega)
      0 < e.2.1 ∧
      posSlope < ((sorted.drop j).map (fun e => e.2.1)).sum ∧
      ((sorted.drop (j + 1)).map (fun e => e.2.1)).sum ≤ posSlope ∧
      st.2.2.1 = x.2.2.1.getD e.2.2 0 ∧
      st.2.2.2 = x.2.2.2.1.getD e.2.2 0 - x.2.2.2.2.getD e.2.2 0) := by
  induction k with
  | zero =>
    left
    simp [hinit]
  | succ k ih =>
    have hprev := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := (List.range k).foldl (bpScanStep ((x, posSlope), sorted))
      ((sorted.map (fun e => e.2.1)).sum, 0, 0, 1)
    rcases hprev with ⟨hf0, hcur, hgt⟩ | ⟨hf1, j, hj, hw, hgt, hle, htn, htd⟩
    · have hklt : k < sorted.length := by omega
      have hdrop : sorted.drop k = (sorted[k]'hklt) :: sorted.drop (k + 1) :=
        List.drop_eq_getElem_cons hklt
      have hsum_step : ((sorted.drop k).map (fun e => e.2.1)).sum =
          (sorted[k]'hklt).2.1 + ((sorted.drop (k + 1)).map (fun e => e.2.1)).sum := by
        rw [hdrop, List.map_cons, List.sum_cons]
      have hsub : st.1 - (sorted[k]'hklt).2.1 =
          ((sorted.drop (k + 1)).map (fun e => e.2.1)).sum := by
        rw [hcur, hsum_step]; omega
      unfold bpScanStep
      dsimp only
      rw [if_pos hf0, read_entry_eq_getElem hklt, hsub]
      by_cases hle' : ((sorted.drop (k + 1)).map (fun e => e.2.1)).sum ≤ posSlope
      · right
        rw [if_pos hle']
        refine ⟨rfl, k, Nat.lt_succ_self k, ?_, hcur ▸ hgt, hle', rfl, rfl⟩
        omega
      · left
        rw [if_neg hle']
        exact ⟨rfl, rfl, by omega⟩
    · right
      unfold bpScanStep
      dsimp only
      rw [if_neg (by omega : st.2.1 ≠ 0)]
      exact ⟨hf1, j, by omega, hw, hgt, hle, htn, htd⟩

/-- **Main Theorem 1 (`breakpointMin_spec`)**:
`breakpointMin x` returns an exact rational breakpoint `(tauNum, tauDen)` minimizing
`DualCert.piecewiseK` globally over all `τ ∈ [0, ∞)`. -/
theorem breakpointMin_spec (x : BreakpointInput)
    (hD : 1 ≤ x.1.2.2)
    (hL : ∀ i : Fin x.1.1, x.2.2.1.getD i.val 0 ≤ x.1.2.1)
    (hdp : ∀ i : Fin x.1.1,
      x.2.2.2.2.getD i.val 0 < x.2.2.2.1.getD i.val 0 →
      x.2.2.2.1.getD i.val 0 - x.2.2.2.2.getD i.val 0 ≤ x.1.2.2) :
    let N := x.1.1
    let capR : Fin N → ℝ := fun i => (x.2.1.getD i.val 0 : ℝ)
    let lenR : Fin N → ℝ := fun i => (x.2.2.1.getD i.val 0 : ℝ)
    let dpR : Fin N → ℝ := fun i =>
      (x.2.2.2.1.getD i.val 0 : ℝ) - (x.2.2.2.2.getD i.val 0 : ℝ)
    let out := breakpointMin x
    0 < out.2 ∧ out.2 ≤ x.1.2.2 ∧ out.1 ≤ x.1.2.1 ∧
      ((out.1 : ℝ) / (out.2 : ℝ)) ∈ breakpoints lenR dpR ∧
      ∀ τ : ℝ, 0 ≤ τ →
        piecewiseK capR lenR dpR ((out.1 : ℝ) / (out.2 : ℝ)) ≤
          piecewiseK capR lenR dpR τ := by
  intro N capR lenR dpR out
  let L := x.1.2.1
  let D := x.1.2.2
  let entries := (List.range N).map (bpEntry x)
  let slopes := (List.range N).foldl (bpSlopeStep x) (0, 0)
  let posSlope := slopes.1
  let initNeg := slopes.2
  let sorted := Arith.radixSort (L * (D * D)) entries
  obtain ⟨hpos_eq, hneg_eq⟩ := bpSlope_foldl x N le_rfl
  have hpos_cast :
      (posSlope : ℝ) =
        ∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i => dpR i ≤ 0), capR i * (-dpR i) := by
    change (slopes.1 : ℝ) = _
    rw [hpos_eq]
    have hfilt : (Finset.univ : Finset (Fin N)).filter
        (fun i => i.val < N ∧ x.2.2.2.1.getD i.val 0 ≤ x.2.2.2.2.getD i.val 0) =
        (Finset.univ : Finset (Fin N)).filter (fun i => dpR i ≤ 0) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, i.isLt, dpR]
      constructor
      · intro h
        have : (x.2.2.2.1.getD i.val 0 : ℝ) ≤ (x.2.2.2.2.getD i.val 0 : ℝ) := by exact_mod_cast h
        linarith
      · intro h
        have : (x.2.2.2.1.getD i.val 0 : ℝ) ≤ (x.2.2.2.2.getD i.val 0 : ℝ) := by linarith
        exact_mod_cast this
    rw [hfilt]
    push_cast
    apply Finset.sum_congr rfl
    intro i hi
    have hle : x.2.2.2.1.getD i.val 0 ≤ x.2.2.2.2.getD i.val 0 := by
      have := (Finset.mem_filter.mp hi).2
      dsimp only [dpR] at this
      exact_mod_cast (by linarith : (x.2.2.2.1.getD i.val 0 : ℝ) ≤ (x.2.2.2.2.getD i.val 0 : ℝ))
    rw [Nat.cast_sub hle]
    dsimp only [capR, dpR]
    ring
  have hneg_entries : (entries.map (fun e => e.2.1)).sum = initNeg := by
    dsimp only [entries, initNeg, slopes]
    rw [hneg_eq, List.map_map, list_sum_map_range]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    have hlti : i.val < N := i.isLt
    change (bpEntry x i.val).2.1 =
      if i.val < N ∧ x.2.2.2.2.getD i.val 0 < x.2.2.2.1.getD i.val 0 ∧ 0 < x.2.2.1.getD i.val 0
      then x.2.1.getD i.val 0 * (x.2.2.2.1.getD i.val 0 - x.2.2.2.2.getD i.val 0) else 0
    unfold bpEntry
    dsimp only
    by_cases h1 : x.2.2.2.2.getD i.val 0 < x.2.2.2.1.getD i.val 0
    · by_cases h2 : 0 < x.2.2.1.getD i.val 0
      · rw [if_pos h1, if_pos h2, if_pos ⟨hlti, h1, h2⟩]
      · rw [if_pos h1, if_neg h2, if_neg (fun hc => h2 hc.2.2)]
    · rw [if_neg h1, if_neg (fun hc => h1 hc.2.1)]
  have hperm : sorted.Perm entries := Arith.radixSort_perm (L * (D * D)) entries
  have hsorted_sum : (sorted.map (fun e => e.2.1)).sum = initNeg :=
    (list_sum_map_perm hperm _).trans hneg_entries
  have hsorted_len : sorted.length = N := by
    rw [hperm.length_eq]; simp [entries]
  have hsorted_pw : sorted.Pairwise (fun a b => a.1 ≤ b.1) :=
    Arith.radixSort_sorted (L * (D * D)) entries (fun _ he => bpEntry_key_le x hL he)
  by_cases hzero : initNeg ≤ posSlope
  · -- Case 1: `τ* = 0` is already optimal.
    have hout_eq : out = (0, 1) := by
      have hfold : ∀ k : ℕ, (List.range k).foldl (bpScanStep ((x, posSlope), sorted))
          (initNeg, 1, 0, 1) = (initNeg, 1, 0, 1) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
          simp [bpScanStep]
      have hout_def : out =
          (let st := (List.range N).foldl (bpScanStep ((x, posSlope), sorted))
              (if initNeg ≤ posSlope then (initNeg, 1, 0, 1) else (initNeg, 0, 0, 1))
           (st.2.2.1, st.2.2.2)) := rfl
      rw [hout_def, if_pos hzero, hfold N]
    rw [hout_eq]
    refine ⟨by omega, hD, Nat.zero_le _, ?_, ?_⟩
    · simp only [Nat.cast_zero, Nat.cast_one, zero_div]
      exact zero_mem_breakpoints lenR dpR
    · intro τ hτ
      simp only [Nat.cast_zero, Nat.cast_one, zero_div]
      apply piecewiseK_min_of_slopes (fun i => Nat.cast_nonneg _) (fun i => Nat.cast_nonneg _)
        le_rfl _ (Or.inl rfl) hτ
      rw [← hpos_cast]
      have hneg_cast :
          ∑ i ∈ (Finset.univ : Finset (Fin N)).filter
              (fun i => 0 < lenR i ∧ 0 < dpR i ∧ 0 < lenR i / dpR i), capR i * dpR i =
            (initNeg : ℝ) := by
        change _ = (slopes.2 : ℝ)
        rw [hneg_eq]
        have hfilt :
            (Finset.univ : Finset (Fin N)).filter
              (fun i => 0 < lenR i ∧ 0 < dpR i ∧ 0 < lenR i / dpR i) =
            (Finset.univ : Finset (Fin N)).filter
              (fun i => i.val < N ∧ x.2.2.2.2.getD i.val 0 < x.2.2.2.1.getD i.val 0 ∧
                0 < x.2.2.1.getD i.val 0) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, i.isLt, lenR, dpR]
          constructor
          · rintro ⟨hl, hd, _⟩
            exact ⟨by exact_mod_cast (by linarith :
                (x.2.2.2.2.getD i.val 0 : ℝ) < (x.2.2.2.1.getD i.val 0 : ℝ)),
              by exact_mod_cast hl⟩
          · rintro ⟨hd, hl⟩
            have hl' : (0 : ℝ) < (x.2.2.1.getD i.val 0 : ℝ) := by exact_mod_cast hl
            have hd' : (0 : ℝ) < (x.2.2.2.1.getD i.val 0 : ℝ) - (x.2.2.2.2.getD i.val 0 : ℝ) := by
              have : (x.2.2.2.2.getD i.val 0 : ℝ) < (x.2.2.2.1.getD i.val 0 : ℝ) := by
                exact_mod_cast hd
              linarith
            exact ⟨hl', hd', div_pos hl' hd'⟩
        rw [hfilt]
        push_cast
        apply Finset.sum_congr rfl
        intro i hi
        have hlt : x.2.2.2.2.getD i.val 0 < x.2.2.2.1.getD i.val 0 :=
          (Finset.mem_filter.mp hi).2.2.1
        rw [Nat.cast_sub (le_of_lt hlt)]
      rw [hneg_cast]
      exact_mod_cast hzero
  · -- Case 2: `posSlope < initNeg`, so the scan stops at a positive Case-C breakpoint `j < N`.
    push Not at hzero
    have hinv := bpScan_foldl_inv x posSlope sorted hsorted_len (hsorted_sum.symm ▸ hzero) N le_rfl
    have hdropN : sorted.drop N = [] := List.drop_eq_nil_of_le (by omega)
    rcases hinv with ⟨_, hcur, hgt⟩ | ⟨_, j, hj, hw, hgt_j, hle_j, htn, htd⟩
    · rw [hdropN] at hcur; simp at hcur; omega
    · have hj_len : j < sorted.length := by omega
      set e := sorted[j]'hj_len
      have he_mem : e ∈ entries := hperm.subset (List.getElem_mem hj_len)
      obtain ⟨idx, hidx_mem, he_eq⟩ := List.mem_map.mp he_mem
      have hidx_lt : idx < N := List.mem_range.mp hidx_mem
      have hbp_pos := bpEntry_pos_of_weight_pos x hD hdp hidx_lt (he_eq ▸ hw)
      have he_idx : e.2.2 = idx := by rw [← he_eq]; exact hbp_pos.2.1
      have hl_pos : 0 < x.2.2.1.getD idx 0 := hbp_pos.2.2.1
      have hdp_lt : x.2.2.2.2.getD idx 0 < x.2.2.2.1.getD idx 0 := hbp_pos.2.2.2
      have hd_pos : 0 < x.2.2.2.1.getD idx 0 - x.2.2.2.2.getD idx 0 := by omega
      have hout1 : out.1 = x.2.2.1.getD idx 0 := by
        dsimp only [out, breakpointMin]
        change ((List.range N).foldl (bpScanStep ((x, posSlope), sorted))
          (if initNeg ≤ posSlope then (initNeg, 1, 0, 1) else (initNeg, 0, 0, 1))).2.2.1 = _
        rw [if_neg (by omega), ← hsorted_sum]
        simpa [he_idx] using htn
      have hout2 : out.2 = x.2.2.2.1.getD idx 0 - x.2.2.2.2.getD idx 0 := by
        dsimp only [out, breakpointMin]
        change ((List.range N).foldl (bpScanStep ((x, posSlope), sorted))
          (if initNeg ≤ posSlope then (initNeg, 1, 0, 1) else (initNeg, 0, 0, 1))).2.2.2 = _
        rw [if_neg (by omega), ← hsorted_sum]
        simpa [he_idx] using htd
      have he_key_pos : 0 < e.1 := by rw [← he_eq]; exact hbp_pos.1
      have he_key_eq : e.1 = x.2.2.1.getD idx 0 * (D * D) /
          (x.2.2.2.1.getD idx 0 - x.2.2.2.2.getD idx 0) := by
        rw [← he_eq]; unfold bpEntry; dsimp only; rw [if_pos hdp_lt, if_pos hl_pos]
      -- Order-preserving characterization of `e.1 < (bpEntry x i).1` and `e.1 ≤ (bpEntry x i).1`.
      have hkey_le_iff : ∀ i : Fin N,
          e.1 ≤ (bpEntry x i.val).1 ↔
            0 < lenR i ∧ 0 < dpR i ∧ (out.1 : ℝ) / (out.2 : ℝ) ≤ lenR i / dpR i := by
        intro i
        unfold bpEntry
        dsimp only
        split_ifs with h1 h2
        · have hdi_pos : 0 < x.2.2.2.1.getD i.val 0 - x.2.2.2.2.getD i.val 0 := by omega
          have hdi_le : x.2.2.2.1.getD i.val 0 - x.2.2.2.2.getD i.val 0 ≤ D := hdp i h1
          have hd_le : x.2.2.2.1.getD idx 0 - x.2.2.2.2.getD idx 0 ≤ D := hdp ⟨idx, hidx_lt⟩ hdp_lt
          have hquot := Engine.RationalWords.Rank.quot_le
            (a := x.2.2.1.getD idx 0) (b := x.2.2.1.getD i.val 0)
            (d := x.2.2.2.1.getD idx 0 - x.2.2.2.2.getD idx 0)
            (e := x.2.2.2.1.getD i.val 0 - x.2.2.2.2.getD i.val 0)
            (S := D * D) hd_pos hdi_pos (Nat.mul_le_mul hd_le hdi_le)
          rw [he_key_eq, hquot]
          have hdpR_eq : dpR i = ((x.2.2.2.1.getD i.val 0 - x.2.2.2.2.getD i.val 0 : ℕ) : ℝ) := by
            dsimp only [dpR]; rw [Nat.cast_sub (le_of_lt h1)]
          have hdiR_pos : (0 : ℝ) <
              ((x.2.2.2.1.getD i.val 0 - x.2.2.2.2.getD i.val 0 : ℕ) : ℝ) := by
            exact_mod_cast hdi_pos
          have hdpR_pos : 0 < dpR i := by rw [hdpR_eq]; exact hdiR_pos
          have hout2_pos : (0 : ℝ) < (out.2 : ℝ) := by rw [hout2]; exact_mod_cast hd_pos
          have hlenR_pos : 0 < lenR i := by dsimp only [lenR]; exact_mod_cast h2
          rw [div_le_div_iff₀ hout2_pos hdpR_pos, hout1, hout2, hdpR_eq]
          dsimp only [lenR]
          exact ⟨fun h => ⟨hlenR_pos, hdiR_pos, by exact_mod_cast h⟩,
            fun ⟨_, _, h⟩ => by exact_mod_cast h⟩
        · constructor
          · intro h; omega
          · rintro ⟨hl', _, _⟩; dsimp only [lenR] at hl'; exact absurd (by exact_mod_cast hl') h2
        · constructor
          · intro h; omega
          · rintro ⟨_, hd', _⟩; dsimp only [dpR] at hd'
            have : x.2.2.2.2.getD i.val 0 < x.2.2.2.1.getD i.val 0 := by
              exact_mod_cast (by linarith :
                (x.2.2.2.2.getD i.val 0 : ℝ) < (x.2.2.2.1.getD i.val 0 : ℝ))
            exact absurd this h1
      have hkey_lt_iff : ∀ i : Fin N,
          e.1 < (bpEntry x i.val).1 ↔
            0 < lenR i ∧ 0 < dpR i ∧ (out.1 : ℝ) / (out.2 : ℝ) < lenR i / dpR i := by
        intro i
        unfold bpEntry
        dsimp only
        split_ifs with h1 h2
        · have hdi_pos : 0 < x.2.2.2.1.getD i.val 0 - x.2.2.2.2.getD i.val 0 := by omega
          have hdi_le : x.2.2.2.1.getD i.val 0 - x.2.2.2.2.getD i.val 0 ≤ D := hdp i h1
          have hd_le : x.2.2.2.1.getD idx 0 - x.2.2.2.2.getD idx 0 ≤ D := hdp ⟨idx, hidx_lt⟩ hdp_lt
          have hquot := Engine.RationalWords.Rank.quot_le
            (a := x.2.2.1.getD i.val 0) (b := x.2.2.1.getD idx 0)
            (d := x.2.2.2.1.getD i.val 0 - x.2.2.2.2.getD i.val 0)
            (e := x.2.2.2.1.getD idx 0 - x.2.2.2.2.getD idx 0)
            (S := D * D) hdi_pos hd_pos (Nat.mul_le_mul hdi_le hd_le)
          have hlt_iff : e.1 < x.2.2.1.getD i.val 0 * (D * D) /
              (x.2.2.2.1.getD i.val 0 - x.2.2.2.2.getD i.val 0) ↔
              x.2.2.1.getD idx 0 * (x.2.2.2.1.getD i.val 0 - x.2.2.2.2.getD i.val 0) <
                x.2.2.1.getD i.val 0 * (x.2.2.2.1.getD idx 0 - x.2.2.2.2.getD idx 0) := by
            rw [he_key_eq, ← not_le, hquot, not_le]
          rw [hlt_iff]
          have hdpR_eq : dpR i = ((x.2.2.2.1.getD i.val 0 - x.2.2.2.2.getD i.val 0 : ℕ) : ℝ) := by
            dsimp only [dpR]; rw [Nat.cast_sub (le_of_lt h1)]
          have hdiR_pos : (0 : ℝ) <
              ((x.2.2.2.1.getD i.val 0 - x.2.2.2.2.getD i.val 0 : ℕ) : ℝ) := by
            exact_mod_cast hdi_pos
          have hdpR_pos : 0 < dpR i := by rw [hdpR_eq]; exact hdiR_pos
          have hout2_pos : (0 : ℝ) < (out.2 : ℝ) := by rw [hout2]; exact_mod_cast hd_pos
          have hlenR_pos : 0 < lenR i := by dsimp only [lenR]; exact_mod_cast h2
          rw [div_lt_div_iff₀ hout2_pos hdpR_pos, hout1, hout2, hdpR_eq]
          dsimp only [lenR]
          exact ⟨fun h => ⟨hlenR_pos, hdiR_pos, by exact_mod_cast h⟩,
            fun ⟨_, _, h⟩ => by exact_mod_cast h⟩
        · constructor
          · intro h; omega
          · rintro ⟨hl', _, _⟩; dsimp only [lenR] at hl'; exact absurd (by exact_mod_cast hl') h2
        · constructor
          · intro h; omega
          · rintro ⟨_, hd', _⟩; dsimp only [dpR] at hd'
            have : x.2.2.2.2.getD i.val 0 < x.2.2.2.1.getD i.val 0 := by
              exact_mod_cast (by linarith :
                (x.2.2.2.2.getD i.val 0 : ℝ) < (x.2.2.2.1.getD i.val 0 : ℝ))
            exact absurd this h1
      -- Bound right-slope sum ≤ `drop (j + 1)` weight sum ≤ `posSlope`.
      have hright_nat :
          ((entries.filter (fun a => decide (e.1 < a.1))).map (fun a => a.2.1)).sum ≤
            posSlope := by
        rw [← list_sum_map_perm (hperm.filter (fun a => decide (e.1 < a.1)))]
        have hsplit : sorted = sorted.take (j + 1) ++ sorted.drop (j + 1) :=
          (List.take_append_drop (j + 1) sorted).symm
        have htake_empty : (sorted.take (j + 1)).filter (fun a => decide (e.1 < a.1)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro a ha
          obtain ⟨r, hr_lt, rfl⟩ := List.getElem_of_mem ha
          have hr_le : r ≤ j := by
            have hlen_t : (sorted.take (j + 1)).length = j + 1 :=
              List.length_take_of_le (by omega)
            omega
          have hget : (sorted.take (j + 1))[r]'hr_lt = sorted[r]'(by omega) :=
            List.getElem_take
          rw [hget]
          have hle_e : (sorted[r]'(by omega)).1 ≤ e.1 := by
            rcases eq_or_lt_of_le hr_le with rfl | hlt_r
            · exact le_rfl
            · exact List.pairwise_iff_getElem.mp hsorted_pw r j (by omega) hj_len hlt_r
          simp [not_lt.mpr hle_e]
        have hflt_eq : sorted.filter (fun a => decide (e.1 < a.1)) =
            (sorted.drop (j + 1)).filter (fun a => decide (e.1 < a.1)) := by
          conv_lhs => rw [hsplit]
          rw [List.filter_append, htake_empty, List.nil_append]
        rw [hflt_eq]
        exact (list_sum_filter_le _ _ _).trans hle_j
      -- Bound `posSlope < drop j` weight sum ≤ left-slope sum.
      have hleft_nat :
          posSlope ≤
            ((entries.filter (fun a => decide (e.1 ≤ a.1))).map (fun a => a.2.1)).sum := by
        rw [← list_sum_map_perm (hperm.filter (fun a => decide (e.1 ≤ a.1)))]
        have hsplit : sorted = sorted.take j ++ sorted.drop j :=
          (List.take_append_drop j sorted).symm
        have hdrop_all : (sorted.drop j).filter (fun a => decide (e.1 ≤ a.1)) =
            sorted.drop j := by
          rw [List.filter_eq_self]
          intro a ha
          obtain ⟨r, hr_lt, rfl⟩ := List.getElem_of_mem ha
          have hjr_lt : j + r < sorted.length := by
            simp only [List.length_drop] at hr_lt; omega
          have hget : (sorted.drop j)[r]'hr_lt = sorted[j + r]'hjr_lt := List.getElem_drop
          rw [hget]
          have hge_e : e.1 ≤ (sorted[j + r]'hjr_lt).1 := by
            rcases Nat.eq_zero_or_pos r with rfl | hrpos
            · simp [e]
            · exact List.pairwise_iff_getElem.mp hsorted_pw j (j + r) hj_len hjr_lt (by omega)
          simp [hge_e]
        have hsum_ge : ((sorted.drop j).map (fun a => a.2.1)).sum ≤
            ((sorted.filter (fun a => decide (e.1 ≤ a.1))).map (fun a => a.2.1)).sum := by
          conv_rhs => rw [hsplit]
          rw [List.filter_append, hdrop_all, List.map_append, List.sum_append]
          omega
        exact (le_of_lt hgt_j).trans hsum_ge
      -- Convert filtered `entries` weight sums to `Finset.sum` over `Fin N` in `ℝ`.
      have hsum_cast : ∀ L : List Arith.Entry,
          (L.map (fun a => (a.2.1 : ℝ))).sum = (((L.map (fun a => a.2.1)).sum : ℕ) : ℝ) := by
        intro L
        induction L with
        | nil => simp
        | cons a l ih => simp [ih]
      have hflt_cast : ∀ (p : Arith.Entry → Bool) (P : Fin N → Prop) [DecidablePred P],
          (∀ i : Fin N, p (bpEntry x i.val) = true ↔ P i) →
          (∀ i : Fin N, P i → 0 < lenR i ∧ 0 < dpR i) →
          ((entries.filter p).map (fun a => (a.2.1 : ℝ))).sum =
            ∑ i ∈ (Finset.univ : Finset (Fin N)).filter P, capR i * dpR i := by
        intro p P _ hiff hP_pos
        have hnat : ((entries.filter p).map (fun a => a.2.1)).sum =
            ∑ i ∈ (Finset.univ : Finset (Fin N)).filter P, (bpEntry x i.val).2.1 := by
          dsimp only [entries]
          rw [List.filter_map, List.map_map]
          have h1 := list_sum_map_range_filter N (fun i => p (bpEntry x i))
            (fun i => (bpEntry x i).2.1)
          have h2 : (Finset.univ : Finset (Fin N)).filter (fun i => p (bpEntry x i.val) = true) =
              (Finset.univ : Finset (Fin N)).filter P := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff i]
          simpa only [Function.comp_def, h2] using h1
        rw [hsum_cast, hnat]
        push_cast
        apply Finset.sum_congr rfl
        intro i hi
        obtain ⟨hl', hd'⟩ := hP_pos i (Finset.mem_filter.mp hi).2
        have h1 : x.2.2.2.2.getD i.val 0 < x.2.2.2.1.getD i.val 0 := by
          dsimp only [dpR] at hd'
          exact_mod_cast (by linarith :
            (x.2.2.2.2.getD i.val 0 : ℝ) < (x.2.2.2.1.getD i.val 0 : ℝ))
        have h2 : 0 < x.2.2.1.getD i.val 0 := by
          dsimp only [lenR] at hl'; exact_mod_cast hl'
        simp only [bpEntry, if_pos h1, if_pos h2]
        rw [Nat.cast_mul, Nat.cast_sub (le_of_lt h1)]
      refine ⟨hout2 ▸ hd_pos, hout2 ▸ hdp ⟨idx, hidx_lt⟩ hdp_lt, hout1 ▸ hL ⟨idx, hidx_lt⟩, ?_, ?_⟩
      · -- `(out.1 : ℝ) / out.2 ∈ breakpoints lenR dpR`
        classical
        simp only [breakpoints, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        right
        refine ⟨⟨idx, hidx_lt⟩, ⟨by dsimp only [lenR]; exact_mod_cast hl_pos, ?_⟩, ?_⟩
        · dsimp only [dpR]
          have : (x.2.2.2.2.getD idx 0 : ℝ) < (x.2.2.2.1.getD idx 0 : ℝ) := by exact_mod_cast hdp_lt
          linarith
        · rw [hout1, hout2]
          dsimp only [lenR, dpR]
          rw [Nat.cast_sub (le_of_lt hdp_lt)]
      · intro τ hτ
        classical
        apply piecewiseK_min_of_slopes (fun i => Nat.cast_nonneg _) (fun i => Nat.cast_nonneg _)
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _ _ hτ
        · rw [← hpos_cast]
          have h1 := hflt_cast (fun a => decide (e.1 < a.1))
            (fun i => 0 < lenR i ∧ 0 < dpR i ∧ (out.1 : ℝ) / (out.2 : ℝ) < lenR i / dpR i)
            (fun i => by simp only [decide_eq_true_eq, hkey_lt_iff i])
            (fun _ h => ⟨h.1, h.2.1⟩)
          rw [← h1, hsum_cast]
          exact Nat.cast_le.mpr hright_nat
        · right
          rw [← hpos_cast]
          have h1 := hflt_cast (fun a => decide (e.1 ≤ a.1))
            (fun i => 0 < lenR i ∧ 0 < dpR i ∧ (out.1 : ℝ) / (out.2 : ℝ) ≤ lenR i / dpR i)
            (fun i => by simp only [decide_eq_true_eq, hkey_le_iff i])
            (fun _ h => ⟨h.1, h.2.1⟩)
          rw [← h1, hsum_cast]
          exact Nat.cast_le.mpr hleft_nat

/-- Scaled rational corollary of `breakpointMin_spec`: if capacities, lengths, and potential
differences are given as integer numerators with positive common denominators `Uc, Ul, Up`,
then `τ* = (out.1 / out.2) * (Up / Ul)` minimizes `piecewiseK` over all `τ ≥ 0`. -/
theorem breakpointMin_spec_scaled (x : BreakpointInput)
    (hD : 1 ≤ x.1.2.2)
    (hL : ∀ i : Fin x.1.1, x.2.2.1.getD i.val 0 ≤ x.1.2.1)
    (hdp : ∀ i : Fin x.1.1,
      x.2.2.2.2.getD i.val 0 < x.2.2.2.1.getD i.val 0 →
      x.2.2.2.1.getD i.val 0 - x.2.2.2.2.getD i.val 0 ≤ x.1.2.2)
    {Uc Ul Up : ℝ} (hUc : 0 < Uc) (hUl : 0 < Ul) (hUp : 0 < Up) :
    let N := x.1.1
    let capS : Fin N → ℝ := fun i => (x.2.1.getD i.val 0 : ℝ) / Uc
    let lenS : Fin N → ℝ := fun i => (x.2.2.1.getD i.val 0 : ℝ) / Ul
    let dpS : Fin N → ℝ := fun i =>
      ((x.2.2.2.1.getD i.val 0 : ℝ) - (x.2.2.2.2.getD i.val 0 : ℝ)) / Up
    let out := breakpointMin x
    let τstar : ℝ := ((out.1 : ℝ) / (out.2 : ℝ)) * (Up / Ul)
    0 < out.2 ∧ out.2 ≤ x.1.2.2 ∧ out.1 ≤ x.1.2.1 ∧
      0 ≤ τstar ∧
      ∀ τ : ℝ, 0 ≤ τ → piecewiseK capS lenS dpS τstar ≤ piecewiseK capS lenS dpS τ := by
  intro N capS lenS dpS out τstar
  obtain ⟨hden, hdenD, hnumL, _, hmin⟩ := breakpointMin_spec x hD hL hdp
  have hτ0 : 0 ≤ τstar := by positivity
  refine ⟨hden, hdenD, hnumL, hτ0, fun τ hτ => ?_⟩
  have hscale : ∀ t : ℝ,
      piecewiseK capS lenS dpS t =
        (1 / (Uc * Ul)) *
          piecewiseK (fun i : Fin N => (x.2.1.getD i.val 0 : ℝ))
            (fun i : Fin N => (x.2.2.1.getD i.val 0 : ℝ))
            (fun i : Fin N => (x.2.2.2.1.getD i.val 0 : ℝ) - (x.2.2.2.2.getD i.val 0 : ℝ))
            (t * (Ul / Up)) := by
    intro t
    unfold piecewiseK
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [capS, lenS, dpS]
    have hUl_ne : Ul ≠ 0 := ne_of_gt hUl
    have hUp_ne : Up ≠ 0 := ne_of_gt hUp
    have hUc_ne : Uc ≠ 0 := ne_of_gt hUc
    have hsub : (x.2.2.1.getD i.val 0 : ℝ) / Ul -
        t * (((x.2.2.2.1.getD i.val 0 : ℝ) - (x.2.2.2.2.getD i.val 0 : ℝ)) / Up) =
        (1 / Ul) * ((x.2.2.1.getD i.val 0 : ℝ) -
          (t * (Ul / Up)) * ((x.2.2.2.1.getD i.val 0 : ℝ) - (x.2.2.2.2.getD i.val 0 : ℝ))) := by
      field_simp
    rw [hsub, ← mul_zero (1 / Ul),
      ← mul_max_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / Ul)]
    field_simp
    simp only [zero_div]
  rw [hscale τstar, hscale τ]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have harg : τstar * (Ul / Up) = (out.1 : ℝ) / (out.2 : ℝ) := by
    dsimp only [τstar]
    field_simp [ne_of_gt hUl, ne_of_gt hUp]
  rw [harg]
  exact hmin (τ * (Ul / Up)) (by positivity)

/-! ## Part 2: Exact Threshold-Cut Sweep (`thresholdSweep`) -/

/-- Metadata for `thresholdSweep`: `(n, m, Smax, balNum, balDen)`. -/
abbrev SweepGraphMeta := ℕ × ℕ × ℕ × ℕ × ℕ

/-- Graph and score arrays for `thresholdSweep`: `(tail, head, piNum, cVNum, cENum, score)`. -/
abbrev SweepGraphArrays := List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ

/-- Full input to `thresholdSweep`. -/
abbrev ThresholdSweepInput := SweepGraphMeta × SweepGraphArrays

/-- Input to the reusable event-sorted forward cut cost sweep:
`((n, m), (tail, head, cVEff, cEEff, rk))`. -/
abbrev FwdCutInput := (ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)

/-- Sum of the first `len` entries of a `List ℕ`. -/
def sumPrefix (l : List ℕ) (len : ℕ) : ℕ :=
  (List.range len).foldl (fun acc i => acc + l.getD i 0) 0

/-- Event entry for `forwardCutArray`:
- Vertex event (`idx < n`): key `2 * rk[idx]`, tag `0`, id `idx`.
- Arc event (`n ≤ idx < n + m`): key `2 * rk[tail[idx - n]] + 1`, tag `1`, id `idx - n`. -/
def fwdEvent (x : FwdCutInput) (idx : ℕ) : Arith.Entry :=
  let n := x.1.1
  let tail := x.2.1
  let rk := x.2.2.2.2.2
  if idx < n then
    (2 * rk.getD idx 0, (0, idx))
  else
    let e := idx - n
    (2 * rk.getD (tail.getD e 0) 0 + 1, (1, e))

/-- Incremental cut-cost update step over the `(n + m)` sorted events.
State: `(curCut, inCap, cuts)`. -/
def fwdStep (x : FwdCutInput × List Arith.Entry) (st : ℕ × List ℕ × List ℕ) (t : ℕ) :
    ℕ × List ℕ × List ℕ :=
  let head := x.1.2.2.1
  let cVEff := x.1.2.2.2.1
  let cEEff := x.1.2.2.2.2.1
  let rk := x.1.2.2.2.2.2
  let ev := Coordinates.read x.2 t
  let j := ev.1 / 2
  let tag := ev.2.1
  let id := ev.2.2
  let curCut := st.1
  let inCap := st.2.1
  let cuts := st.2.2
  if tag = 0 then
    let rem := min (cVEff.getD id 0) (inCap.getD id 0)
    let newCut := curCut - rem
    (newCut, inCap, cuts.set (j + 1) newCut)
  else
    let v := head.getD id 0
    if j < rk.getD v 0 then
      let oldIn := inCap.getD v 0
      let cV := cVEff.getD v 0
      let newIn := oldIn + cEEff.getD id 0
      let oldVal := min cV oldIn
      let newVal := min cV newIn
      let newCut := curCut + (newVal - oldVal)
      (newCut, inCap.set v newIn, cuts.set (j + 1) newCut)
    else
      (curCut, inCap, cuts.set (j + 1) curCut)

/-- Compute the array `cuts[0..n]` where
`cuts[j] = ∑_{rk[v] ≥ j} min(cVEff[v], ∑_{rk[u] < j} cEEff[uv])`. -/
def forwardCutArray (x : FwdCutInput) : List ℕ :=
  let n := x.1.1
  let m := x.1.2
  let events := (List.range (n + m)).map (fwdEvent x)
  let evSorted := Arith.radixSort (2 * n) events
  let inCap0 := (List.range n).map (fun _ => 0)
  let cuts0 := (List.range (n + 1)).map (fun _ => 0)
  ((List.range (n + m)).foldl (fwdStep (x, evSorted)) (0, inCap0, cuts0)).2.2

/-- Prefix scan step choosing the minimum-expansion balanced threshold cut at tie boundaries.
Input: `((x, piTotal, perm), (fwdCut, bwdCut))`.
State: `(piS, found, bestJ, bestCut, bestBal)`. -/
def prefixScanStep
    (ctx : (ThresholdSweepInput × ℕ × List ℕ) × (List ℕ × List ℕ))
    (st : ℕ × ℕ × ℕ × ℕ × ℕ) (idx : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let x := ctx.1.1
  let n := x.1.1
  let balNum := x.1.2.2.2.1
  let balDen := x.1.2.2.2.2
  let piNum := x.2.2.2.1
  let score := x.2.2.2.2.2.2
  let piTotal := ctx.1.2.1
  let perm := ctx.1.2.2
  let fwdCut := ctx.2.1
  let bwdCut := ctx.2.2
  let u := perm.getD idx 0
  let w := perm.getD (idx + 1) 0
  let piS' := st.1 + piNum.getD u 0
  let found := st.2.1
  let bestJ := st.2.2.1
  let bestCut := st.2.2.2.1
  let bestBal := st.2.2.2.2
  if score.getD u 0 < score.getD w 0 then
    let piSc := piTotal - piS'
    let bal := min piS' piSc
    if balNum * piTotal ≤ bal * balDen then
      let j := idx + 1
      let cut := min (fwdCut.getD j 0) (bwdCut.getD (n - j) 0)
      if found = 0 then
        (piS', 1, j, cut, bal)
      else if cut * bestBal < bestCut * bal then
        (piS', 1, j, cut, bal)
      else
        (piS', found, bestJ, bestCut, bestBal)
    else
      (piS', found, bestJ, bestCut, bestBal)
  else
    (piS', found, bestJ, bestCut, bestBal)

/-- Full threshold-cut sweep returning `((found, bestJ, bestCut, bestBal), cutInd)`. -/
def thresholdSweep (x : ThresholdSweepInput) : (ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  let n := x.1.1
  let m := x.1.2.1
  let Smax := x.1.2.2.1
  let tail := x.2.1
  let head := x.2.2.1
  let piNum := x.2.2.2.1
  let cVNum := x.2.2.2.2.1
  let cENum := x.2.2.2.2.2.1
  let score := x.2.2.2.2.2.2
  let cBar := sumPrefix cVNum n + sumPrefix cENum m + 1
  let piTotal := sumPrefix piNum n
  let cVEff := (List.range n).map (fun v => let r := cVNum.getD v 0; if r = 0 then cBar else r)
  let cEEff := (List.range m).map (fun e => let r := cENum.getD e 0; if r = 0 then cBar else r)
  let vEntries := (List.range n).map (fun v => ((score.getD v 0, (0, v)) : Arith.Entry))
  let vSorted := Arith.radixSort Smax vEntries
  let perm := (List.range n).map (fun j => (Coordinates.read vSorted j).2.2)
  let rank0 := (List.range n).map (fun _ => 0)
  let rank := (List.range n).foldl (fun rk j => rk.set (perm.getD j 0) j) rank0
  let rankRev := (List.range n).map (fun v => (n - 1) - rank.getD v 0)
  let fwdCut := forwardCutArray ((n, m), (tail, head, cVEff, cEEff, rank))
  let bwdCut := forwardCutArray ((n, m), (tail, head, cVEff, cEEff, rankRev))
  let finSt := (List.range (n - 1)).foldl
    (prefixScanStep ((x, piTotal, perm), (fwdCut, bwdCut))) (0, 0, 0, 0, 1)
  let bestJ := finSt.2.2.1
  let cutInd := (List.range n).map (fun v => if rank.getD v 0 < bestJ then (1, 0) else (0, 0))
  ((finSt.2.1, bestJ, finSt.2.2.2.1, finSt.2.2.2.2), cutInd)

/-! ### Exact `cBar` Effective Capacity Identity -/

/-- Replacing `0` (`∞`) in `cVNum` and `cENum` by `cBar = ∑ cV + ∑ cE + 1` reproduces
`U * cutCost G c S` identically for every cut `S`. -/
theorem cutCost_eq_effSum (d : DirectedCutData) (h : d.Valid) (S : Finset (Fin d.n)) :
    let cBar := (∑ v : Fin d.n, d.cVNum v) + (∑ e : Fin d.m, d.cENum e) + 1
    let cVEff : Fin d.n → ℕ := fun v => if d.cVNum v = 0 then cBar else d.cVNum v
    let cEEff : Fin d.m → ℕ := fun e => if d.cENum e = 0 then cBar else d.cENum e
    (d.U : ℝ) * cutCost d.toDigraph (d.toCapacities h) S =
      ((∑ v ∈ Sᶜ, min (cVEff v) (∑ e ∈ d.toDigraph.arcsTo S v, cEEff e) : ℕ) : ℝ) := by
  intro cBar cVEff cEEff
  unfold cutCost
  rw [Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro v _
  have hUpos : (0 : ℝ) < d.U := h.U_pos_real
  have hUne : (d.U : ℝ) ≠ 0 := ne_of_gt hUpos
  unfold vertexCutCap DirectedCutData.toCapacities DirectedSpectralData.toCapacities
  dsimp only [DirectedCutData.toSpectralData]
  change (d.U : ℝ) *
      (Cap.min (if d.cVNum v = 0 then none else some ((d.cVNum v : ℝ) / d.U))
        (Cap.sum (d.toDigraph.arcsTo S v) (fun e =>
          if d.cENum e = 0 then none else some ((d.cENum e : ℝ) / d.U)))).toReal = _
  by_cases hv0 : d.cVNum v = 0
  · -- Vertex `v` has infinite capacity, so every incoming arc has finite capacity `< cBar`.
    have hall_nz : ∀ e ∈ d.toDigraph.arcsTo S v, d.cENum e ≠ 0 := by
      intro e he
      have hhd : d.head e = v := (Finset.mem_filter.mp he).2.2
      rcases h.arc_finite e with hvf | hef
      · rw [hhd] at hvf; exact absurd hv0 hvf
      · exact hef
    have hall_some : ∀ e ∈ d.toDigraph.arcsTo S v,
        ((if d.cENum e = 0 then none else some ((d.cENum e : ℝ) / d.U)) : Cap).isSome := by
      intro e he
      simp [hall_nz e he]
    rw [if_pos hv0, Cap.sum_eq_some hall_some]
    change (d.U : ℝ) * (∑ e ∈ d.toDigraph.arcsTo S v,
        ((if d.cENum e = 0 then none else some ((d.cENum e : ℝ) / d.U)) : Cap).toReal) = _
    have hsum_real : (d.U : ℝ) * (∑ e ∈ d.toDigraph.arcsTo S v,
        ((if d.cENum e = 0 then none else some ((d.cENum e : ℝ) / d.U)) : Cap).toReal) =
        ∑ e ∈ d.toDigraph.arcsTo S v, (cEEff e : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      rw [if_neg (hall_nz e he), Cap.toReal_some]
      simp only [cEEff, if_neg (hall_nz e he)]
      exact mul_div_cancel₀ _ hUne
    have hle_cBar : ∑ e ∈ d.toDigraph.arcsTo S v, cEEff e ≤ cBar := by
      have hsum_eff : ∑ e ∈ d.toDigraph.arcsTo S v, cEEff e =
          ∑ e ∈ d.toDigraph.arcsTo S v, d.cENum e :=
        Finset.sum_congr rfl (fun e he => by simp [cEEff, hall_nz e he])
      have hsub : ∑ e ∈ d.toDigraph.arcsTo S v, d.cENum e ≤ ∑ e : Fin d.m, d.cENum e :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      rw [hsum_eff]; dsimp only [cBar]; omega
    have hleR : ∑ e ∈ d.toDigraph.arcsTo S v, (cEEff e : ℝ) ≤ (cBar : ℝ) := by
      exact_mod_cast hle_cBar
    rw [hsum_real]
    simp only [cVEff, if_pos hv0, min_eq_right hleR]
  · -- Vertex `v` has finite capacity `d.cVNum v / d.U`.
    rw [if_neg hv0]
    by_cases hall_nz : ∀ e ∈ d.toDigraph.arcsTo S v, d.cENum e ≠ 0
    · have hall_some : ∀ e ∈ d.toDigraph.arcsTo S v,
          ((if d.cENum e = 0 then none else some ((d.cENum e : ℝ) / d.U)) : Cap).isSome :=
        fun e he => by simp [hall_nz e he]
      rw [Cap.sum_eq_some hall_some]
      change (d.U : ℝ) * min ((d.cVNum v : ℝ) / d.U) (∑ e ∈ d.toDigraph.arcsTo S v,
          ((if d.cENum e = 0 then none else some ((d.cENum e : ℝ) / d.U)) : Cap).toReal) = _
      rw [mul_min_of_nonneg _ _ (le_of_lt hUpos), mul_div_cancel₀ _ hUne]
      have hsum_real : (d.U : ℝ) * (∑ e ∈ d.toDigraph.arcsTo S v,
          ((if d.cENum e = 0 then none else some ((d.cENum e : ℝ) / d.U)) : Cap).toReal) =
          ∑ e ∈ d.toDigraph.arcsTo S v, (cEEff e : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e he
        rw [if_neg (hall_nz e he), Cap.toReal_some]
        simp only [cEEff, if_neg (hall_nz e he)]
        exact mul_div_cancel₀ _ hUne
      rw [hsum_real]
      simp only [cVEff, if_neg hv0]
    · push Not at hall_nz
      obtain ⟨e0, he0, he0_zero⟩ := hall_nz
      rw [Cap.sum_eq_none he0 (by simp [he0_zero])]
      change (d.U : ℝ) * ((d.cVNum v : ℝ) / d.U) = _
      rw [mul_div_cancel₀ _ hUne]
      have hcBar_le : cBar ≤ ∑ e ∈ d.toDigraph.arcsTo S v, cEEff e := by
        have h1 : cEEff e0 ≤ ∑ e ∈ d.toDigraph.arcsTo S v, cEEff e :=
          Finset.single_le_sum (f := cEEff) (fun _ _ => Nat.zero_le _) he0
        simpa [cEEff, he0_zero] using h1
      have hcV_le : d.cVNum v ≤ cBar := by
        have h1 : d.cVNum v ≤ ∑ u : Fin d.n, d.cVNum u :=
          Finset.single_le_sum (f := d.cVNum) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
        dsimp only [cBar]; omega
      have hleR : (d.cVNum v : ℝ) ≤ ∑ e ∈ d.toDigraph.arcsTo S v, (cEEff e : ℝ) := by
        exact_mod_cast (hcV_le.trans hcBar_le)
      simp only [cVEff, if_neg hv0, min_eq_left hleR]

/-! ### Exactness of `forwardCutArray` for Any Vertex Ranking -/

private theorem fwdEvent_key_le (x : FwdCutInput)
    (htail : ∀ e : Fin x.1.2, x.2.1.getD e.val 0 < x.1.1)
    (hrk : ∀ v : Fin x.1.1, x.2.2.2.2.2.getD v.val 0 < x.1.1)
    {ev : Arith.Entry} (hev : ev ∈ (List.range (x.1.1 + x.1.2)).map (fwdEvent x)) :
    ev.1 ≤ 2 * x.1.1 := by
  obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hev
  have hlt : idx < x.1.1 + x.1.2 := List.mem_range.mp hidx
  unfold fwdEvent
  dsimp only
  split_ifs with h1
  · have h := hrk ⟨idx, h1⟩; dsimp only at h; omega
  · have he : idx - x.1.1 < x.1.2 := by omega
    have hu := htail ⟨idx - x.1.1, he⟩
    dsimp only at hu
    have h := hrk ⟨x.2.1.getD (idx - x.1.1) 0, hu⟩
    dsimp only at h
    omega

private theorem fwdEvent_nodup (x : FwdCutInput) :
    ((List.range (x.1.1 + x.1.2)).map (fwdEvent x)).Nodup := by
  rw [List.nodup_map_iff_inj_on List.nodup_range]
  intro a ha b hb hab
  have ha' : a < x.1.1 + x.1.2 := List.mem_range.mp ha
  have hb' : b < x.1.1 + x.1.2 := List.mem_range.mp hb
  unfold fwdEvent at hab
  dsimp only at hab
  split_ifs at hab with h1 h2 h2
  · have h22 := congrArg (fun p : Arith.Entry => p.2.2) hab
    exact h22
  · have h21 := congrArg (fun p : Arith.Entry => p.2.1) hab
    simp at h21
  · have h21 := congrArg (fun p : Arith.Entry => p.2.1) hab
    simp at h21
  · have h22 := congrArg (fun p : Arith.Entry => p.2.2) hab
    dsimp only at h22
    omega

/-- Main loop invariant for `forwardCutArray` over the sorted event stream `evSorted`. -/
theorem forwardCutArray_spec (x : FwdCutInput)
    (htail : ∀ e : Fin x.1.2, x.2.1.getD e.val 0 < x.1.1)
    (hhead : ∀ e : Fin x.1.2, x.2.2.1.getD e.val 0 < x.1.1)
    (hrk_lt : ∀ v : Fin x.1.1, x.2.2.2.2.2.getD v.val 0 < x.1.1)
    (hrk_inj : ∀ u v : Fin x.1.1,
      x.2.2.2.2.2.getD u.val 0 = x.2.2.2.2.2.getD v.val 0 → u = v) :
    let n := x.1.1
    let m := x.1.2
    let rk : Fin n → ℕ := fun v => x.2.2.2.2.2.getD v.val 0
    let G : Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph n m :=
      ⟨fun e => ⟨x.2.1.getD e.val 0, htail e⟩, fun e => ⟨x.2.2.1.getD e.val 0, hhead e⟩⟩
    let cuts := forwardCutArray x
    cuts.length = n + 1 ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ n →
        let S : Finset (Fin n) := Finset.univ.filter (fun v => rk v < j)
        cuts.getD j 0 =
          ∑ v ∈ Sᶜ, min (x.2.2.2.1.getD v.val 0)
            (∑ e ∈ G.arcsTo S v, x.2.2.2.2.1.getD e.val 0) := by
  classical
  intro n m rk G cuts
  let events := (List.range (n + m)).map (fwdEvent x)
  let evSorted := Arith.radixSort (2 * n) events
  have hperm : evSorted.Perm events := Arith.radixSort_perm (2 * n) events
  have hlen : evSorted.length = n + m := by rw [hperm.length_eq]; simp [events]
  have hnodup : evSorted.Nodup := hperm.nodup_iff.mpr (fwdEvent_nodup x)
  have hpw : evSorted.Pairwise (fun a b => a.1 ≤ b.1) :=
    Arith.radixSort_sorted (2 * n) events (fun _ he => fwdEvent_key_le x htail hrk_lt he)
  -- Helper: membership of vertex and arc events in `evSorted`.
  have hv_mem : ∀ v : Fin n, (2 * rk v, (0, v.val)) ∈ evSorted := fun v => by
    apply hperm.mem_iff.mpr
    refine List.mem_map.mpr ⟨v.val, List.mem_range.mpr (by omega), ?_⟩
    have hv_lt : v.val < x.1.1 := v.isLt
    simp [fwdEvent, hv_lt, rk]
  have he_mem : ∀ e : Fin m, (2 * rk (G.tail e) + 1, (1, e.val)) ∈ evSorted := fun e => by
    apply hperm.mem_iff.mpr
    refine List.mem_map.mpr ⟨n + e.val, List.mem_range.mpr (by omega), ?_⟩
    have hnot : ¬ n + e.val < x.1.1 := by dsimp only [n]; omega
    have hsub : n + e.val - x.1.1 = e.val := by dsimp only [n]; omega
    simp [fwdEvent, hnot, hsub, rk, G]
  -- Helper: every element of `evSorted` is either a vertex event or an arc event.
  have hev_cases : ∀ ev ∈ evSorted,
      (∃ v : Fin n, ev = (2 * rk v, (0, v.val))) ∨
      (∃ e : Fin m, ev = (2 * rk (G.tail e) + 1, (1, e.val))) := by
    intro ev hev
    obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp (hperm.subset hev)
    have hlt : idx < n + m := List.mem_range.mp hidx
    unfold fwdEvent
    dsimp only
    split_ifs with h1
    · exact Or.inl ⟨⟨idx, h1⟩, rfl⟩
    · exact Or.inr ⟨⟨idx - n, by omega⟩, rfl⟩
  -- Define processed vertex/arc sets after `t` events.
  let doneV : ℕ → Finset (Fin n) := fun t =>
    Finset.univ.filter (fun v => (2 * rk v, (0, v.val)) ∈ evSorted.take t)
  let doneE : ℕ → Finset (Fin m) := fun t =>
    Finset.univ.filter (fun e => (2 * rk (G.tail e) + 1, (1, e.val)) ∈ evSorted.take t)
  -- Helper: key comparison implies ordering in `evSorted`.
  have hlt_in_take : ∀ {t : ℕ} (ht : t < n + m) {a : Arith.Entry},
      a ∈ evSorted → a.1 < (evSorted[t]'(by omega)).1 → a ∈ evSorted.take t := by
    intro t ht a ha hkey
    obtain ⟨r, hr_lt, hr_eq⟩ := List.getElem_of_mem ha
    have hr_lt_t : r < t := by
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · rw [hr_eq] at hkey; exact lt_irrefl _ hkey
      · have hle := List.pairwise_iff_getElem.mp hpw t r (by omega) hr_lt hgt
        rw [hr_eq] at hle; omega
    have : evSorted[r]'hr_lt = (evSorted.take t)[r]'(by simp [hlen]; omega) :=
      List.getElem_take.symm
    rw [← hr_eq, this]
    exact List.getElem_mem _
  have hgt_not_in_take : ∀ {t : ℕ} (ht : t < n + m) {a : Arith.Entry},
      (evSorted[t]'(by omega)).1 < a.1 → a ∉ evSorted.take t := by
    intro t ht a hkey ha
    obtain ⟨r, hr_lt, hr_eq⟩ := List.getElem_of_mem ha
    have hrt : r < t := by
      have : (evSorted.take t).length = t := List.length_take_of_le (by omega)
      omega
    have hget : (evSorted.take t)[r]'hr_lt = evSorted[r]'(by omega) := List.getElem_take
    rw [hget] at hr_eq
    have hle := List.pairwise_iff_getElem.mp hpw r t (by omega) (by omega) hrt
    rw [hr_eq] at hle
    omega
  -- Inductive loop invariant over `t ≤ n + m`.
  let inCap0 := (List.range n).map (fun _ => 0)
  let cuts0 := (List.range (n + 1)).map (fun _ => 0)
  have hinv : ∀ t : ℕ, t ≤ n + m →
      let st := (List.range t).foldl (fwdStep (x, evSorted)) (0, inCap0, cuts0)
      st.2.1.length = n ∧ st.2.2.length = n + 1 ∧
      (∀ v : Fin n, v ∉ doneV t →
        st.2.1.getD v.val 0 =
          ∑ e ∈ (doneE t).filter (fun e => G.head e = v), x.2.2.2.2.1.getD e.val 0) ∧
      st.1 = ∑ v ∈ (doneV t)ᶜ, min (x.2.2.2.1.getD v.val 0) (st.2.1.getD v.val 0) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ n →
        (∀ r : ℕ, (hr : r < n + m) → (evSorted[r]'(by omega)).1 < 2 * j → r < t) →
        let S : Finset (Fin n) := Finset.univ.filter (fun v => rk v < j)
        st.2.2.getD j 0 =
          ∑ v ∈ Sᶜ, min (x.2.2.2.1.getD v.val 0)
            (∑ e ∈ G.arcsTo S v, x.2.2.2.2.1.getD e.val 0)) := by
    intro t ht
    induction t with
    | zero =>
      simp only [List.range_zero, List.foldl_nil]
      refine ⟨by simp [inCap0], by simp [cuts0], ?_, ?_, ?_⟩
      · intro v _
        have h0 : inCap0.getD v.val 0 = 0 := by
          simp [inCap0, List.getD_eq_getElem?_getD, v.isLt]
        rw [h0]
        simp [doneE]
      · have h0 : ∀ v : Fin n, inCap0.getD v.val 0 = 0 := fun v => by
          simp [inCap0, List.getD_eq_getElem?_getD, v.isLt]
        symm
        exact Finset.sum_eq_zero (fun v _ => by rw [h0 v]; simp)
      · intro j hj1 hjn hall
        -- Vertex with `rk v = j - 1` exists (since `rk` is an injection `Fin n → Fin n`!).
        have hbij : Function.Bijective (fun v : Fin n => (⟨rk v, hrk_lt v⟩ : Fin n)) :=
          Finite.injective_iff_bijective.mp (fun u v huv => hrk_inj u v (congrArg Fin.val huv))
        obtain ⟨v0, hv0⟩ := hbij.2 ⟨j - 1, by omega⟩
        have hv0_rk : rk v0 = j - 1 := congrArg Fin.val hv0
        obtain ⟨r, hr_lt, hr_eq⟩ := List.getElem_of_mem (hv_mem v0)
        have hlt_r : r < 0 := hall r (by omega) (by rw [hr_eq]; dsimp only; omega)
        omega
    | succ t ih =>
      obtain ⟨hL1, hL2, hIn, hCur, hCuts⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (List.range t).foldl (fwdStep (x, evSorted)) (0, inCap0, cuts0)
      have ht_len : t < evSorted.length := by omega
      set ev := evSorted[t]'ht_len
      have htake_succ : evSorted.take (t + 1) = evSorted.take t ++ [ev] :=
        List.take_succ_eq_append_getElem ht_len
      have hev_not_take : ev ∉ evSorted.take t := by
        intro hmem
        obtain ⟨r, hr_lt, hr_eq⟩ := List.getElem_of_mem hmem
        have hrt : r < t := by
          have := List.length_take_of_le (show t ≤ evSorted.length by omega); omega
        have hget : (evSorted.take t)[r]'hr_lt = evSorted[r]'(by omega) := List.getElem_take
        rw [hget] at hr_eq
        have hne := (List.pairwise_iff_getElem.mp hnodup) r t (by omega) ht_len hrt
        exact hne hr_eq
      -- Case split on whether `ev` is a vertex event or an arc event.
      rcases hev_cases ev (List.getElem_mem ht_len) with ⟨u0, hu0⟩ | ⟨e0, he0⟩
      · -- Vertex event `ev = (2 * rk u0, (0, u0))`.
        have hj_ev : ev.1 / 2 = rk u0 := by rw [hu0]; omega
        have hdoneV_eq : doneV (t + 1) = insert u0 (doneV t) := by
          ext v
          simp only [doneV, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            htake_succ, List.mem_append, List.mem_singleton, hu0]
          constructor
          · rintro (h | h)
            · exact Or.inr h
            · left; exact Fin.ext (congrArg (fun p : Arith.Entry => p.2.2) h)
          · rintro (rfl | h)
            · exact Or.inr rfl
            · exact Or.inl h
        have hu0_not : u0 ∉ doneV t := by
          simp only [doneV, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hu0]; exact hev_not_take
        have hdoneE_eq : doneE (t + 1) = doneE t := by
          ext e
          simp only [doneE, Finset.mem_filter, Finset.mem_univ, true_and, htake_succ,
            List.mem_append, List.mem_singleton, hu0]
          constructor
          · rintro (h | h)
            · exact h
            · have := congrArg (fun p : Arith.Entry => p.2.1) h; simp at this
          · exact Or.inl
        have hstep_eq : fwdStep (x, evSorted) st t =
            (st.1 - min (x.2.2.2.1.getD u0.val 0) (st.2.1.getD u0.val 0),
             st.2.1,
             st.2.2.set (rk u0 + 1)
               (st.1 - min (x.2.2.2.1.getD u0.val 0) (st.2.1.getD u0.val 0))) := by
          unfold fwdStep
          dsimp only
          rw [read_entry_eq_getElem ht_len]
          change (if ev.2.1 = 0 then
            (st.1 - min (x.2.2.2.1.getD ev.2.2 0) (st.2.1.getD ev.2.2 0),
             st.2.1,
             st.2.2.set (ev.1 / 2 + 1)
               (st.1 - min (x.2.2.2.1.getD ev.2.2 0) (st.2.1.getD ev.2.2 0)))
            else _) = _
          rw [hj_ev, hu0]
          simp
        rw [hstep_eq]
        have hcur_eq :
            st.1 - min (x.2.2.2.1.getD u0.val 0) (st.2.1.getD u0.val 0) =
              ∑ v ∈ (doneV (t + 1))ᶜ, min (x.2.2.2.1.getD v.val 0) (st.2.1.getD v.val 0) := by
          have hcompl : (doneV t)ᶜ = insert u0 (doneV (t + 1))ᶜ := by
            rw [hdoneV_eq]
            ext v
            simp only [Finset.mem_compl, Finset.mem_insert]
            by_cases hvu : v = u0
            · subst hvu; simp [hu0_not]
            · simp [hvu]
          have hu0_not_c : u0 ∉ (doneV (t + 1))ᶜ := by
            rw [hdoneV_eq]; simp
          rw [hCur, hcompl, Finset.sum_insert hu0_not_c]
          omega
        refine ⟨hL1, by simp [hL2], ?_, hcur_eq, ?_⟩
        · intro v hv
          rw [hdoneE_eq]
          apply hIn v
          intro hmem
          apply hv; rw [hdoneV_eq]; exact Finset.mem_insert_of_mem hmem
        · intro j hj1 hjn hall
          by_cases hj_eq : j = rk u0 + 1
          · subst hj_eq
            rw [getD_set_nat_eq (by omega), hcur_eq]
            have hVeq : doneV (t + 1) = Finset.univ.filter (fun v => rk v < rk u0 + 1) := by
              ext v
              simp only [doneV, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro hmem
                obtain ⟨r, hr_lt, hr_eq⟩ := List.getElem_of_mem hmem
                have hr_le : r ≤ t := by
                  have := List.length_take_of_le (show t + 1 ≤ evSorted.length by omega); omega
                have hget : (evSorted.take (t + 1))[r]'hr_lt = evSorted[r]'(by omega) :=
                  List.getElem_take
                rw [hget] at hr_eq
                have hle_ev : (evSorted[r]'(by omega)).1 ≤ ev.1 := by
                  rcases eq_or_lt_of_le hr_le with rfl | hlt_r
                  · exact le_rfl
                  · exact List.pairwise_iff_getElem.mp hpw r t (by omega) ht_len hlt_r
                rw [hr_eq, hu0] at hle_ev; dsimp only at hle_ev; omega
              · intro hlt_rk
                obtain ⟨r, hr_lt, hr_eq⟩ := List.getElem_of_mem (hv_mem v)
                have hrt1 : r < t + 1 := hall r (by omega) (by rw [hr_eq]; dsimp only; omega)
                have : evSorted[r]'hr_lt = (evSorted.take (t + 1))[r]'(by simp [hlen]; omega) :=
                  List.getElem_take.symm
                rw [← hr_eq, this]; exact List.getElem_mem _
            have hEeq : doneE (t + 1) =
                Finset.univ.filter (fun e => rk (G.tail e) < rk u0 + 1) := by
              ext e
              simp only [doneE, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro hmem
                obtain ⟨r, hr_lt, hr_eq⟩ := List.getElem_of_mem hmem
                have hr_le : r ≤ t := by
                  have := List.length_take_of_le (show t + 1 ≤ evSorted.length by omega); omega
                have hget : (evSorted.take (t + 1))[r]'hr_lt = evSorted[r]'(by omega) :=
                  List.getElem_take
                rw [hget] at hr_eq
                have hle_ev : (evSorted[r]'(by omega)).1 ≤ ev.1 := by
                  rcases eq_or_lt_of_le hr_le with rfl | hlt_r
                  · exact le_rfl
                  · exact List.pairwise_iff_getElem.mp hpw r t (by omega) ht_len hlt_r
                rw [hr_eq, hu0] at hle_ev; dsimp only at hle_ev; omega
              · intro hlt_rk
                obtain ⟨r, hr_lt, hr_eq⟩ := List.getElem_of_mem (he_mem e)
                have hrt1 : r < t + 1 := hall r (by omega) (by rw [hr_eq]; dsimp only; omega)
                have : evSorted[r]'hr_lt = (evSorted.take (t + 1))[r]'(by simp [hlen]; omega) :=
                  List.getElem_take.symm
                rw [← hr_eq, this]; exact List.getElem_mem _
            rw [hVeq]
            apply Finset.sum_congr rfl
            intro v hv
            congr 1
            have hv_not : v ∉ doneV (t + 1) := by rw [hVeq]; exact Finset.mem_compl.mp hv
            have hIn' : st.2.1.getD v.val 0 =
                ∑ e ∈ (doneE (t + 1)).filter (fun e => G.head e = v), x.2.2.2.2.1.getD e.val 0 := by
              rw [hdoneE_eq]
              exact hIn v (fun hm => hv_not (hdoneV_eq ▸ Finset.mem_insert_of_mem hm))
            rw [hIn', hEeq]
            congr 1
            ext e
            simp [Digraph.arcsTo]
          · rw [getD_set_nat_ne (Ne.symm hj_eq)]
            apply hCuts j hj1 hjn
            intro r hr hlt_j
            have hrt1 := hall r hr hlt_j
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hrt1) with hlt_r | rfl
            · exact hlt_r
            · rw [show evSorted[r]'(by omega) = ev from rfl, hu0] at hlt_j
              dsimp only at hlt_j
              -- If `rk u0 + 1 < j`, then `2 * (j - 1) > 2 * rk u0 = ev.1`, so `v` with
              -- `rk v = j - 1` would have index `> r`, contradicting `hall`!
              have hlt_ju : rk u0 + 1 < j := by omega
              have hbij : Function.Bijective (fun v : Fin n => (⟨rk v, hrk_lt v⟩ : Fin n)) :=
                Finite.injective_iff_bijective.mp
                  (fun a b hab => hrk_inj a b (congrArg Fin.val hab))
              obtain ⟨v1, hv1⟩ := hbij.2 ⟨j - 1, by omega⟩
              have hv1_rk : rk v1 = j - 1 := congrArg Fin.val hv1
              obtain ⟨r1, hr1_lt, hr1_eq⟩ := List.getElem_of_mem (hv_mem v1)
              have hr1_t1 : r1 < r + 1 := hall r1 (by omega) (by rw [hr1_eq]; dsimp only; omega)
              have hle1 : (evSorted[r1]'hr1_lt).1 ≤ ev.1 := by
                rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hr1_t1) with rfl | hlt1
                · exact le_rfl
                · exact List.pairwise_iff_getElem.mp hpw r1 r hr1_lt ht_len hlt1
              rw [hr1_eq, hu0] at hle1; dsimp only at hle1; omega
      · -- Arc event `ev = (2 * rk (G.tail e0) + 1, (1, e0))`.
        have hj_ev : ev.1 / 2 = rk (G.tail e0) := by rw [he0]; omega
        have hdoneV_eq : doneV (t + 1) = doneV t := by
          ext v
          simp only [doneV, Finset.mem_filter, Finset.mem_univ, true_and, htake_succ,
            List.mem_append, List.mem_singleton, he0]
          constructor
          · rintro (h | h)
            · exact h
            · have := congrArg (fun p : Arith.Entry => p.2.1) h; simp at this
          · exact Or.inl
        have hdoneE_eq : doneE (t + 1) = insert e0 (doneE t) := by
          ext e
          simp only [doneE, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            htake_succ, List.mem_append, List.mem_singleton, he0]
          constructor
          · rintro (h | h)
            · exact Or.inr h
            · left; exact Fin.ext (congrArg (fun p : Arith.Entry => p.2.2) h)
          · rintro (rfl | h)
            · exact Or.inr rfl
            · exact Or.inl h
        have he0_not : e0 ∉ doneE t := by
          simp only [doneE, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← he0]; exact hev_not_take
        let v0 : Fin n := G.head e0
        have hv0_iff : rk (G.tail e0) < rk v0 ↔ v0 ∉ doneV t := by
          constructor
          · intro hlt_rk
            simp only [doneV, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hgt_not_in_take (by omega) (by change ev.1 < _; rw [he0]; dsimp only; omega)
          · intro hnot
            by_contra hle_rk
            push Not at hle_rk
            apply hnot
            simp only [doneV, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hlt_in_take (by omega) (hv_mem v0)
              (by change _ < ev.1; rw [he0]; dsimp only; omega)
        have hstep_base : fwdStep (x, evSorted) st t =
            if rk (G.tail e0) < rk v0 then
              let oldIn := st.2.1.getD v0.val 0
              let cV := x.2.2.2.1.getD v0.val 0
              let newIn := oldIn + x.2.2.2.2.1.getD e0.val 0
              let newCut := st.1 + (min cV newIn - min cV oldIn)
              (newCut, st.2.1.set v0.val newIn, st.2.2.set (rk (G.tail e0) + 1) newCut)
            else
              (st.1, st.2.1, st.2.2.set (rk (G.tail e0) + 1) st.1) := by
          unfold fwdStep
          dsimp only
          rw [read_entry_eq_getElem ht_len]
          have hev_eq : evSorted[t]'ht_len = (2 * rk (G.tail e0) + 1, (1, e0.val)) := he0
          rw [hev_eq]
          dsimp only
          have hdiv : (2 * rk (G.tail e0) + 1) / 2 = rk (G.tail e0) := by omega
          rw [hdiv]
          simp [v0, G, rk]
        rw [hstep_base]
        have hnext_core :
            let st' := if rk (G.tail e0) < rk v0 then
              let oldIn := st.2.1.getD v0.val 0
              let cV := x.2.2.2.1.getD v0.val 0
              let newIn := oldIn + x.2.2.2.2.1.getD e0.val 0
              let newCut := st.1 + (min cV newIn - min cV oldIn)
              (newCut, st.2.1.set v0.val newIn, st.2.2.set (rk (G.tail e0) + 1) newCut)
            else
              (st.1, st.2.1, st.2.2.set (rk (G.tail e0) + 1) st.1)
            st'.2.1.length = n ∧ st'.2.2.length = n + 1 ∧
            (∀ v : Fin n, v ∉ doneV (t + 1) →
              st'.2.1.getD v.val 0 =
                ∑ e ∈ (doneE (t + 1)).filter (fun e => G.head e = v), x.2.2.2.2.1.getD e.val 0) ∧
            st'.1 =
              ∑ v ∈ (doneV (t + 1))ᶜ, min (x.2.2.2.1.getD v.val 0) (st'.2.1.getD v.val 0) := by
          split_ifs with hv0_lt
          · have hv0_not : v0 ∉ doneV t := hv0_iff.mp hv0_lt
            have hv0_mem_c : v0 ∈ (doneV t)ᶜ := Finset.mem_compl.mpr hv0_not
            refine ⟨by simp [hL1], by simp [hL2], ?_, ?_⟩
            · intro v hv
              have hv_not : v ∉ doneV t := hdoneV_eq ▸ hv
              by_cases hvv0 : v = v0
              · subst hvv0
                rw [getD_set_nat_eq (by omega), hIn v0 hv0_not, hdoneE_eq,
                  Finset.filter_insert, if_pos rfl,
                  Finset.sum_insert (by simp [he0_not]), Nat.add_comm]
              · have hne : v0.val ≠ v.val := fun h => hvv0 (Fin.ext h.symm)
                rw [getD_set_nat_ne hne, hIn v hv_not, hdoneE_eq,
                  Finset.filter_insert, if_neg (Ne.symm hvv0)]
            · dsimp only
              rw [hdoneV_eq, hCur]
              have h1 := Finset.add_sum_erase (s := (doneV t)ᶜ)
                (f := fun v : Fin n => min (x.2.2.2.1.getD v.val 0) (st.2.1.getD v.val 0))
                hv0_mem_c
              have h2 := Finset.add_sum_erase (s := (doneV t)ᶜ)
                (f := fun v : Fin n => min (x.2.2.2.1.getD v.val 0)
                  ((st.2.1.set v0.val (st.2.1.getD v0.val 0 + x.2.2.2.2.1.getD e0.val 0)).getD
                    v.val 0))
                hv0_mem_c
              have herase :
                  ∑ v ∈ (doneV t)ᶜ.erase v0, min (x.2.2.2.1.getD v.val 0)
                    ((st.2.1.set v0.val (st.2.1.getD v0.val 0 + x.2.2.2.2.1.getD e0.val 0)).getD
                      v.val 0) =
                  ∑ v ∈ (doneV t)ᶜ.erase v0,
                    min (x.2.2.2.1.getD v.val 0) (st.2.1.getD v.val 0) := by
                apply Finset.sum_congr rfl
                intro v hv
                have hne : v0.val ≠ v.val := fun h => (Finset.mem_erase.mp hv).1 (Fin.ext h.symm)
                rw [getD_set_nat_ne hne]
              rw [getD_set_nat_eq (by omega), herase] at h2
              have hmono : min (x.2.2.2.1.getD v0.val 0) (st.2.1.getD v0.val 0) ≤
                  min (x.2.2.2.1.getD v0.val 0)
                    (st.2.1.getD v0.val 0 + x.2.2.2.2.1.getD e0.val 0) :=
                min_le_min_left _ (Nat.le_add_right _ _)
              omega
          · have hv0_in : v0 ∈ doneV t := by
              by_contra hnot; exact hv0_lt (hv0_iff.mpr hnot)
            refine ⟨hL1, by simp [hL2], ?_, by rw [hdoneV_eq]; exact hCur⟩
            intro v hv
            have hv_not : v ∉ doneV t := hdoneV_eq ▸ hv
            have hvv0 : v0 ≠ v := fun h => hv_not (h ▸ hv0_in)
            rw [hIn v hv_not, hdoneE_eq, Finset.filter_insert, if_neg hvv0]
        refine ⟨hnext_core.1, hnext_core.2.1, hnext_core.2.2.1, hnext_core.2.2.2, ?_⟩
        intro j hj1 hjn hall
        by_cases hj_eq : j = rk (G.tail e0) + 1
        · subst hj_eq
          have hcuts_at : (if rk (G.tail e0) < rk v0 then
              (st.1 + (min (x.2.2.2.1.getD v0.val 0)
                  (st.2.1.getD v0.val 0 + x.2.2.2.2.1.getD e0.val 0) -
                min (x.2.2.2.1.getD v0.val 0) (st.2.1.getD v0.val 0)),
               st.2.1.set v0.val (st.2.1.getD v0.val 0 + x.2.2.2.2.1.getD e0.val 0),
               st.2.2.set (rk (G.tail e0) + 1)
                 (st.1 + (min (x.2.2.2.1.getD v0.val 0)
                    (st.2.1.getD v0.val 0 + x.2.2.2.2.1.getD e0.val 0) -
                  min (x.2.2.2.1.getD v0.val 0) (st.2.1.getD v0.val 0))))
            else
              (st.1, st.2.1, st.2.2.set (rk (G.tail e0) + 1) st.1)).2.2.getD
                (rk (G.tail e0) + 1) 0 =
              (if rk (G.tail e0) < rk v0 then
                (st.1 + (min (x.2.2.2.1.getD v0.val 0)
                    (st.2.1.getD v0.val 0 + x.2.2.2.2.1.getD e0.val 0) -
                  min (x.2.2.2.1.getD v0.val 0) (st.2.1.getD v0.val 0)),
                 st.2.1.set v0.val (st.2.1.getD v0.val 0 + x.2.2.2.2.1.getD e0.val 0),
                 st.2.2.set (rk (G.tail e0) + 1)
                   (st.1 + (min (x.2.2.2.1.getD v0.val 0)
                      (st.2.1.getD v0.val 0 + x.2.2.2.2.1.getD e0.val 0) -
                    min (x.2.2.2.1.getD v0.val 0) (st.2.1.getD v0.val 0))))
              else
                (st.1, st.2.1, st.2.2.set (rk (G.tail e0) + 1) st.1)).1 := by
            split_ifs <;> exact getD_set_nat_eq (by omega)
          rw [hcuts_at, hnext_core.2.2.2]
          have hVeq : doneV (t + 1) =
              Finset.univ.filter (fun v => rk v < rk (G.tail e0) + 1) := by
            ext v
            simp only [doneV, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hmem
              obtain ⟨r, hr_lt, hr_eq⟩ := List.getElem_of_mem hmem
              have hr_le : r ≤ t := by
                have := List.length_take_of_le (show t + 1 ≤ evSorted.length by omega); omega
              have hget : (evSorted.take (t + 1))[r]'hr_lt = evSorted[r]'(by omega) :=
                List.getElem_take
              rw [hget] at hr_eq
              have hle_ev : (evSorted[r]'(by omega)).1 ≤ ev.1 := by
                rcases eq_or_lt_of_le hr_le with rfl | hlt_r
                · exact le_rfl
                · exact List.pairwise_iff_getElem.mp hpw r t (by omega) ht_len hlt_r
              rw [hr_eq, he0] at hle_ev; dsimp only at hle_ev; omega
            · intro hlt_rk
              obtain ⟨r, hr_lt, hr_eq⟩ := List.getElem_of_mem (hv_mem v)
              have hrt1 : r < t + 1 := hall r (by omega) (by rw [hr_eq]; dsimp only; omega)
              have : evSorted[r]'hr_lt = (evSorted.take (t + 1))[r]'(by simp [hlen]; omega) :=
                List.getElem_take.symm
              rw [← hr_eq, this]; exact List.getElem_mem _
          have hEeq : doneE (t + 1) =
              Finset.univ.filter (fun e => rk (G.tail e) < rk (G.tail e0) + 1) := by
            ext e
            simp only [doneE, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hmem
              obtain ⟨r, hr_lt, hr_eq⟩ := List.getElem_of_mem hmem
              have hr_le : r ≤ t := by
                have := List.length_take_of_le (show t + 1 ≤ evSorted.length by omega); omega
              have hget : (evSorted.take (t + 1))[r]'hr_lt = evSorted[r]'(by omega) :=
                List.getElem_take
              rw [hget] at hr_eq
              have hle_ev : (evSorted[r]'(by omega)).1 ≤ ev.1 := by
                rcases eq_or_lt_of_le hr_le with rfl | hlt_r
                · exact le_rfl
                · exact List.pairwise_iff_getElem.mp hpw r t (by omega) ht_len hlt_r
              rw [hr_eq, he0] at hle_ev; dsimp only at hle_ev; omega
            · intro hlt_rk
              obtain ⟨r, hr_lt, hr_eq⟩ := List.getElem_of_mem (he_mem e)
              have hrt1 : r < t + 1 := hall r (by omega) (by rw [hr_eq]; dsimp only; omega)
              have : evSorted[r]'hr_lt = (evSorted.take (t + 1))[r]'(by simp [hlen]; omega) :=
                List.getElem_take.symm
              rw [← hr_eq, this]; exact List.getElem_mem _
          rw [hVeq]
          apply Finset.sum_congr rfl
          intro v hv
          congr 1
          have hv_not : v ∉ doneV (t + 1) := by rw [hVeq]; exact Finset.mem_compl.mp hv
          rw [hnext_core.2.2.1 v hv_not, hEeq]
          congr 1
          ext e
          simp [Digraph.arcsTo]
        · have hne_j : rk (G.tail e0) + 1 ≠ j := Ne.symm hj_eq
          have hget_unch : (if rk (G.tail e0) < rk v0 then
              (st.1 + (min (x.2.2.2.1.getD v0.val 0)
                  (st.2.1.getD v0.val 0 + x.2.2.2.2.1.getD e0.val 0) -
                min (x.2.2.2.1.getD v0.val 0) (st.2.1.getD v0.val 0)),
               st.2.1.set v0.val (st.2.1.getD v0.val 0 + x.2.2.2.2.1.getD e0.val 0),
               st.2.2.set (rk (G.tail e0) + 1)
                 (st.1 + (min (x.2.2.2.1.getD v0.val 0)
                    (st.2.1.getD v0.val 0 + x.2.2.2.2.1.getD e0.val 0) -
                  min (x.2.2.2.1.getD v0.val 0) (st.2.1.getD v0.val 0))))
            else
              (st.1, st.2.1, st.2.2.set (rk (G.tail e0) + 1) st.1)).2.2.getD j 0 =
              st.2.2.getD j 0 := by
            split_ifs <;> exact getD_set_nat_ne hne_j
          rw [hget_unch]
          apply hCuts j hj1 hjn
          intro r hr hlt_j
          have hrt1 := hall r hr hlt_j
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hrt1) with hlt_r | rfl
          · exact hlt_r
          · rw [show evSorted[r]'(by omega) = ev from rfl, he0] at hlt_j
            dsimp only at hlt_j
            have hlt_ju : rk (G.tail e0) + 1 < j := by omega
            have hbij : Function.Bijective (fun v : Fin n => (⟨rk v, hrk_lt v⟩ : Fin n)) :=
              Finite.injective_iff_bijective.mp
                (fun a b hab => hrk_inj a b (congrArg Fin.val hab))
            obtain ⟨v1, hv1⟩ := hbij.2 ⟨j - 1, by omega⟩
            have hv1_rk : rk v1 = j - 1 := congrArg Fin.val hv1
            obtain ⟨r1, hr1_lt, hr1_eq⟩ := List.getElem_of_mem (hv_mem v1)
            have hr1_t1 : r1 < r + 1 := hall r1 (by omega) (by rw [hr1_eq]; dsimp only; omega)
            have hle1 : (evSorted[r1]'hr1_lt).1 ≤ ev.1 := by
              rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hr1_t1) with rfl | hlt1
              · exact le_rfl
              · exact List.pairwise_iff_getElem.mp hpw r1 r hr1_lt ht_len hlt1
            rw [hr1_eq, he0] at hle1; dsimp only at hle1; omega
  have hfin := hinv (n + m) le_rfl
  refine ⟨hfin.2.1, ?_⟩
  intro j hj1 hjn
  exact hfin.2.2.2.2 j hj1 hjn (fun _ hr _ => hr)

/-! ### Main Theorem 2: `thresholdSweep_spec` -/

private theorem buildRank_spec (n : ℕ) (perm : List ℕ) (hperm : perm.Perm (List.range n)) :
    let rank0 := (List.range n).map (fun _ => 0)
    let rank := (List.range n).foldl (fun rk j => rk.set (perm.getD j 0) j) rank0
    rank.length = n ∧
      (∀ j : ℕ, j < n → rank.getD (perm.getD j 0) 0 = j) ∧
      (∀ v : Fin n, rank.getD v.val 0 < n ∧ perm.getD (rank.getD v.val 0) 0 = v.val) := by
  have hlen : perm.length = n := by rw [hperm.length_eq, List.length_range]
  have hnd : perm.Nodup := hperm.nodup_iff.mpr List.nodup_range
  have hlt_perm : ∀ j : ℕ, j < n → perm.getD j 0 < n := fun j hj => by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.mem_range.mp (hperm.subset (List.getElem_mem (by omega)))
  have hfold : ∀ k : ℕ, k ≤ n →
      let rk := (List.range k).foldl (fun rk j => rk.set (perm.getD j 0) j)
        ((List.range n).map (fun _ => 0))
      rk.length = n ∧ ∀ j : ℕ, j < k → rk.getD (perm.getD j 0) 0 = j := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨hl, hg⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨List.length_set.trans hl, ?_⟩
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
      · have hne : perm.getD k 0 ≠ perm.getD j 0 := by
          rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
          exact fun heq => absurd ((List.Nodup.getElem_inj_iff hnd).mp heq) (by omega)
        rw [getD_set_nat_ne hne]
        exact hg j hlt
      · have hlt_j : perm.getD j 0 < n := hlt_perm j (by omega)
        exact getD_set_nat_eq (by omega)
  obtain ⟨hl, hg⟩ := hfold n le_rfl
  refine ⟨hl, hg, ?_⟩
  intro v
  have hv_mem : v.val ∈ perm := hperm.mem_iff.mpr (List.mem_range.mpr v.isLt)
  obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hv_mem
  have hget : perm.getD j 0 = v.val := by
    rw [List.getD_eq_getElem _ _ hj_lt, hj_eq]
  have hrk : ((List.range n).foldl (fun rk j => rk.set (perm.getD j 0) j)
      ((List.range n).map (fun _ => 0))).getD v.val 0 = j := by
    rw [← hget]
    exact hg j (by omega)
  rw [hrk]
  exact ⟨by omega, hget⟩

/-- Helper: construct a `ThresholdSweepInput` directly from a valid `DirectedCutData`,
integer score array, and rational balance threshold `(balNum, balDen)`. -/
def mkThresholdSweepInput (d : DirectedCutData) (Smax balNum balDen : ℕ)
    (score : List ℕ) : ThresholdSweepInput :=
  ((d.n, d.m, Smax, balNum, balDen),
   (List.ofFn (fun e => (d.tail e).val),
    List.ofFn (fun e => (d.head e).val),
    List.ofFn d.piNum,
    List.ofFn d.cVNum,
    List.ofFn d.cENum,
    score))

private theorem getD_ofFn {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    (List.ofFn f).getD i.val 0 = f i := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

/-- **Main Theorem 2 (`thresholdSweep_spec`)**:
on any valid `DirectedCutData` `d`, score array `score` bounded by `Smax`, and rational
balance threshold `(balNum, balDen)` (`1 ≤ balDen`), `thresholdSweep` returns
`((found, bestJ, bestCut, bestBal), cutInd)` such that:
1. `cutInd.length = d.n`;
2. if `found = 1`, then `S_out := {v | cutInd[v] = (1, 0)}` satisfies the balance threshold
   `balNum / balDen ≤ min(π(S_out), π(S_outᶜ))`, with exact integer numerators
   `bestCut = d.U * min(cutCost S_out, cutCost S_outᶜ)` and
   `bestBal = d.piTotal * min(π S_out, π S_outᶜ)`;
3. for EVERY real threshold `t : ℝ`, if `S_t := {v | score[v] ≤ t}` has
   `0 < min(π(S_t), π(S_tᶜ))` and `balNum / balDen ≤ min(π(S_t), π(S_tᶜ))`, then
   `found = 1` and `expansion G π c S_out ≤ expansion G π c S_t`. -/
theorem thresholdSweep_spec (d : DirectedCutData) (h : d.Valid)
    {Smax balNum balDen : ℕ} (hbalDen : 1 ≤ balDen)
    (score : List ℕ) (hscore : ∀ v : Fin d.n, score.getD v.val 0 ≤ Smax) :
    let x := mkThresholdSweepInput d Smax balNum balDen score
    let out := thresholdSweep x
    let G := d.toDigraph
    let π := d.toMeasure h
    let c := d.toCapacities h
    let S_out : Finset (Fin d.n) :=
      Finset.univ.filter (fun v => out.2.getD v.val (0, 0) = (1, 0))
    out.2.length = d.n ∧
    (out.1.1 = 1 →
      (balNum : ℝ) / (balDen : ℝ) ≤ min (π.measure S_out) (π.measure S_outᶜ) ∧
      (out.1.2.2.1 : ℝ) = (d.U : ℝ) * min (cutCost G c S_out) (cutCost G c S_outᶜ) ∧
      (out.1.2.2.2 : ℝ) = (d.piTotal : ℝ) * min (π.measure S_out) (π.measure S_outᶜ)) ∧
    (∀ t : ℝ,
      let S_t : Finset (Fin d.n) := Finset.univ.filter (fun v => (score.getD v.val 0 : ℝ) ≤ t)
      0 < min (π.measure S_t) (π.measure S_tᶜ) →
      (balNum : ℝ) / (balDen : ℝ) ≤ min (π.measure S_t) (π.measure S_tᶜ) →
      out.1.1 = 1 ∧ expansion G π c S_out ≤ expansion G π c S_t) := by
  classical
  intro x out G π c S_out
  let n := d.n
  let m := d.m
  let tailL := List.ofFn (fun e => (d.tail e).val)
  let headL := List.ofFn (fun e => (d.head e).val)
  let piL := List.ofFn d.piNum
  let cVL := List.ofFn d.cVNum
  let cEL := List.ofFn d.cENum
  have hcBar_eq : sumPrefix cVL n + sumPrefix cEL m + 1 =
      (∑ v : Fin n, d.cVNum v) + (∑ e : Fin m, d.cENum e) + 1 := by
    unfold sumPrefix
    rw [foldl_range_nat_sum, foldl_range_nat_sum]
    congr 1; congr 1
    · exact Finset.sum_congr rfl (fun v _ => getD_ofFn d.cVNum v)
    · exact Finset.sum_congr rfl (fun e _ => getD_ofFn d.cENum e)
  have hpiTot_eq : sumPrefix piL n = d.piTotal := by
    unfold sumPrefix DirectedCutData.piTotal
    rw [foldl_range_nat_sum]
    exact Finset.sum_congr rfl (fun v _ => getD_ofFn d.piNum v)
  let cBar := sumPrefix cVL n + sumPrefix cEL m + 1
  let cVEff := (List.range n).map (fun v => let r := cVL.getD v 0; if r = 0 then cBar else r)
  let cEEff := (List.range m).map (fun e => let r := cEL.getD e 0; if r = 0 then cBar else r)
  let vEntries := (List.range n).map (fun v => ((score.getD v 0, (0, v)) : Arith.Entry))
  let vSorted := Arith.radixSort Smax vEntries
  let perm := (List.range n).map (fun j => (Coordinates.read vSorted j).2.2)
  let rank0 := (List.range n).map (fun _ => 0)
  let rank := (List.range n).foldl (fun rk j => rk.set (perm.getD j 0) j) rank0
  let rankRev := (List.range n).map (fun v => (n - 1) - rank.getD v 0)
  let fwdCut := forwardCutArray ((n, m), (tailL, headL, cVEff, cEEff, rank))
  let bwdCut := forwardCutArray ((n, m), (tailL, headL, cVEff, cEEff, rankRev))
  -- Sorting properties of `vSorted`, `perm`, `rank`, `rankRev`.
  have hvPerm : vSorted.Perm vEntries := Arith.radixSort_perm Smax vEntries
  have hvLen : vSorted.length = n := by rw [hvPerm.length_eq]; simp [vEntries]
  have hvSorted : vSorted.Pairwise (fun a b => a.1 ≤ b.1) :=
    Arith.radixSort_sorted Smax vEntries (fun e he => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
      exact hscore ⟨v, List.mem_range.mp hv⟩)
  have hperm_eq_map : perm = vSorted.map (fun e => e.2.2) := by
    apply List.ext_getElem (by simp [perm, hvLen])
    intro j hj _
    have hj_lt : j < vSorted.length := by simp [perm] at hj; omega
    simp [perm, read_entry_eq_getElem hj_lt]
  have hperm_perm : perm.Perm (List.range n) := by
    rw [hperm_eq_map]
    have h1 := hvPerm.map (fun e : Arith.Entry => e.2.2)
    have h2 : vEntries.map (fun e : Arith.Entry => e.2.2) = List.range n := by
      simp [vEntries, Function.comp_def]
    exact h1.trans (by rw [h2])
  have hperm_len : perm.length = n := by rw [hperm_perm.length_eq, List.length_range]
  have hvSorted_key : ∀ j : ℕ, (hj : j < n) →
      (vSorted[j]'(by omega)).1 = score.getD (perm.getD j 0) 0 := by
    intro j hj
    have hmem : vSorted[j]'(by omega) ∈ vEntries := hvPerm.subset (List.getElem_mem (by omega))
    obtain ⟨v, hv, heq⟩ := List.mem_map.mp hmem
    have hpj : perm.getD j 0 = v := by
      rw [hperm_eq_map, List.getD_eq_getElem _ _ (by simp [hvLen]; omega), List.getElem_map, ← heq]
    rw [hpj, ← heq]
  have hscore_mono : ∀ j₁ j₂ : ℕ, j₁ < j₂ → j₂ < n →
      score.getD (perm.getD j₁ 0) 0 ≤ score.getD (perm.getD j₂ 0) 0 := by
    intro j₁ j₂ h12 h2
    rw [← hvSorted_key j₁ (by omega), ← hvSorted_key j₂ h2]
    exact List.pairwise_iff_getElem.mp hvSorted j₁ j₂ (by omega) (by omega) h12
  obtain ⟨hrk_len, hrk_perm, hrk_v⟩ := buildRank_spec n perm hperm_perm
  have hrk_inj : ∀ u v : Fin n, rank.getD u.val 0 = rank.getD v.val 0 → u = v := by
    intro u v huv
    have hu := (hrk_v u).2
    have hv := (hrk_v v).2
    rw [huv] at hu
    exact Fin.ext (hu.symm.trans hv)
  have hrkRev_lt : ∀ v : Fin n, rankRev.getD v.val 0 < n := by
    intro v
    have h1 : rankRev.getD v.val 0 = (n - 1) - rank.getD v.val 0 := by
      simp [rankRev, List.getD_eq_getElem?_getD, v.isLt]
    have hn2 := h.n_ge_two
    omega
  have hrkRev_inj : ∀ u v : Fin n, rankRev.getD u.val 0 = rankRev.getD v.val 0 → u = v := by
    intro u v huv
    have hu : rankRev.getD u.val 0 = (n - 1) - rank.getD u.val 0 := by
      simp [rankRev, List.getD_eq_getElem?_getD, u.isLt]
    have hv : rankRev.getD v.val 0 = (n - 1) - rank.getD v.val 0 := by
      simp [rankRev, List.getD_eq_getElem?_getD, v.isLt]
    have hru : rank.getD u.val 0 < n := (hrk_v u).1
    have hrv : rank.getD v.val 0 < n := (hrk_v v).1
    exact hrk_inj u v (by omega)
  -- Exactness of `fwdCut` and `bwdCut` for every `j ∈ {1..n-1}`.
  have htail_lt : ∀ e : Fin m, tailL.getD e.val 0 < n := fun e => by
    rw [getD_ofFn (fun e => (d.tail e).val) e]; exact (d.tail e).isLt
  have hhead_lt : ∀ e : Fin m, headL.getD e.val 0 < n := fun e => by
    rw [getD_ofFn (fun e => (d.head e).val) e]; exact (d.head e).isLt
  have hfwd_spec := forwardCutArray_spec ((n, m), (tailL, headL, cVEff, cEEff, rank))
    htail_lt hhead_lt (fun v => (hrk_v v).1) hrk_inj
  have hbwd_spec := forwardCutArray_spec ((n, m), (tailL, headL, cVEff, cEEff, rankRev))
    htail_lt hhead_lt hrkRev_lt hrkRev_inj
  dsimp only at hfwd_spec hbwd_spec
  let prefCut : ℕ → Finset (Fin n) := fun j =>
    Finset.univ.filter (fun v => rank.getD v.val 0 < j)
  have hfwd_exact : ∀ j : ℕ, 1 ≤ j → j ≤ n - 1 →
      (fwdCut.getD j 0 : ℝ) = (d.U : ℝ) * cutCost G c (prefCut j) := by
    intro j hj1 hjn
    have h1 := hfwd_spec.2 j hj1 (by omega)
    rw [h1, cutCost_eq_effSum d h (prefCut j)]
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    have hcV : cVEff.getD v.val 0 =
        if d.cVNum v = 0 then (∑ u : Fin n, d.cVNum u) + (∑ e : Fin m, d.cENum e) + 1
        else d.cVNum v := by
      rw [List.getD_eq_getElem _ _ (by simp [cVEff, v.isLt]), List.getElem_map, List.getElem_range]
      dsimp only
      rw [getD_ofFn d.cVNum v]
      simp [cBar, hcBar_eq]
    rw [hcV]
    congr 1
    have harcs : (Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.mk
        (fun e => ⟨tailL.getD e.val 0, htail_lt e⟩)
        (fun e => ⟨headL.getD e.val 0, hhead_lt e⟩)).arcsTo (prefCut j) v =
        G.arcsTo (prefCut j) v := by
      ext e
      simp only [Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.arcsTo,
        Finset.mem_filter, Finset.mem_univ, true_and, G, DirectedCutData.toDigraph]
      have ht : (⟨tailL.getD e.val 0, htail_lt e⟩ : Fin n) =
          d.tail e := Fin.ext (getD_ofFn (fun e => (d.tail e).val) e)
      have hh : (⟨headL.getD e.val 0, hhead_lt e⟩ : Fin n) =
          d.head e := Fin.ext (getD_ofFn (fun e => (d.head e).val) e)
      rw [ht, hh]
    rw [harcs]
    apply Finset.sum_congr rfl
    intro e _
    rw [List.getD_eq_getElem _ _ (by simp [cEEff, e.isLt]), List.getElem_map, List.getElem_range]
    dsimp only
    rw [getD_ofFn d.cENum e]
    simp only [cBar, hcBar_eq]
    rfl
  have hbwd_exact : ∀ j : ℕ, 1 ≤ j → j ≤ n - 1 →
      (bwdCut.getD (n - j) 0 : ℝ) = (d.U : ℝ) * cutCost G c (prefCut j)ᶜ := by
    intro j hj1 hjn
    have h1 := hbwd_spec.2 (n - j) (by omega) (by omega)
    have hcompl_eq : Finset.univ.filter (fun v : Fin n => rankRev.getD v.val 0 < n - j) =
        (prefCut j)ᶜ := by
      ext v
      simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, prefCut]
      have hr : rankRev.getD v.val 0 = (n - 1) - rank.getD v.val 0 := by
        simp [rankRev, List.getD_eq_getElem?_getD, v.isLt]
      have hrv : rank.getD v.val 0 < n := (hrk_v v).1
      rw [hr]
      omega
    rw [h1, hcompl_eq, cutCost_eq_effSum d h (prefCut j)ᶜ]
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    have hcV : cVEff.getD v.val 0 =
        if d.cVNum v = 0 then (∑ u : Fin n, d.cVNum u) + (∑ e : Fin m, d.cENum e) + 1
        else d.cVNum v := by
      rw [List.getD_eq_getElem _ _ (by simp [cVEff, v.isLt]), List.getElem_map, List.getElem_range]
      dsimp only
      rw [getD_ofFn d.cVNum v]
      simp [cBar, hcBar_eq]
    rw [hcV]
    congr 1
    have harcs : (Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.mk
        (fun e => ⟨tailL.getD e.val 0, htail_lt e⟩)
        (fun e => ⟨headL.getD e.val 0, hhead_lt e⟩)).arcsTo (prefCut j)ᶜ v =
        G.arcsTo (prefCut j)ᶜ v := by
      ext e
      simp only [Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.arcsTo,
        Finset.mem_filter, Finset.mem_univ, true_and, G, DirectedCutData.toDigraph]
      have ht : (⟨tailL.getD e.val 0, htail_lt e⟩ : Fin n) =
          d.tail e := Fin.ext (getD_ofFn (fun e => (d.tail e).val) e)
      have hh : (⟨headL.getD e.val 0, hhead_lt e⟩ : Fin n) =
          d.head e := Fin.ext (getD_ofFn (fun e => (d.head e).val) e)
      rw [ht, hh]
    rw [harcs]
    apply Finset.sum_congr rfl
    intro e _
    rw [List.getD_eq_getElem _ _ (by simp [cEEff, e.isLt]), List.getElem_map, List.getElem_range]
    dsimp only
    rw [getD_ofFn d.cENum e]
    simp only [cBar, hcBar_eq]
    rfl
  -- Exactness of prefix measure `piS` and `min(piS, piTotal - piS)`.
  have hpiS_eq : ∀ j : ℕ, j ≤ n →
      (∑ r ∈ Finset.range j, piL.getD (perm.getD r 0) 0) =
        ∑ v ∈ prefCut j, d.piNum v := by
    intro j hj
    refine Finset.sum_bij (fun r hr => ⟨perm.getD r 0, by
      have hr' : r < n := by have := Finset.mem_range.mp hr; omega
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.mem_range.mp (hperm_perm.subset (List.getElem_mem (by omega)))⟩) ?_ ?_ ?_ ?_
    · intro r hr
      have hr' : r < j := Finset.mem_range.mp hr
      simp only [prefCut, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hrk_perm r (by omega)]
      exact hr'
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 : r₁ < n := by have := Finset.mem_range.mp hr₁; omega
      have h2 : r₂ < n := by have := Finset.mem_range.mp hr₂; omega
      have hval : perm.getD r₁ 0 = perm.getD r₂ 0 := congrArg Fin.val heq
      have h1' := hrk_perm r₁ h1
      have h2' := hrk_perm r₂ h2
      rw [hval] at h1'
      omega
    · intro v hv
      have hrv : rank.getD v.val 0 < j := (Finset.mem_filter.mp hv).2
      exact ⟨rank.getD v.val 0, Finset.mem_range.mpr hrv, Fin.ext (hrk_v v).2⟩
    · intro r hr
      have hr' : r < n := by have := Finset.mem_range.mp hr; omega
      exact getD_ofFn d.piNum ⟨perm.getD r 0, by
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact List.mem_range.mp (hperm_perm.subset (List.getElem_mem (by omega)))⟩
  have hmeas_pref : ∀ j : ℕ, j ≤ n →
      ((∑ v ∈ prefCut j, d.piNum v : ℕ) : ℝ) = (d.piTotal : ℝ) * π.measure (prefCut j) := by
    intro j _
    unfold ProbMeasure.measure
    rw [Finset.mul_sum]
    push_cast
    apply Finset.sum_congr rfl
    intro v _
    change (d.piNum v : ℝ) = (d.piTotal : ℝ) * ((d.piNum v : ℝ) / (d.piTotal : ℝ))
    rw [mul_div_cancel₀ _ (ne_of_gt (by exact_mod_cast h.piTotal_pos : (0 : ℝ) < d.piTotal))]
  have hmeas_compl : ∀ j : ℕ, j ≤ n →
      ((d.piTotal - ∑ v ∈ prefCut j, d.piNum v : ℕ) : ℝ) =
        (d.piTotal : ℝ) * π.measure (prefCut j)ᶜ := by
    intro j hj
    have hle : ∑ v ∈ prefCut j, d.piNum v ≤ d.piTotal :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Nat.cast_sub hle, hmeas_pref j hj, π.measure_compl]
    ring
  have hbal_exact : ∀ j : ℕ, j ≤ n →
      let piS := ∑ v ∈ prefCut j, d.piNum v
      ((min piS (d.piTotal - piS) : ℕ) : ℝ) =
        (d.piTotal : ℝ) * min (π.measure (prefCut j)) (π.measure (prefCut j)ᶜ) := by
    intro j hj
    dsimp only
    rw [Nat.cast_min, hmeas_pref j hj, hmeas_compl j hj,
      mul_min_of_nonneg _ _ (le_of_lt (by exact_mod_cast h.piTotal_pos : (0 : ℝ) < d.piTotal))]
  have hcut_exact : ∀ j : ℕ, 1 ≤ j → j ≤ n - 1 →
      ((min (fwdCut.getD j 0) (bwdCut.getD (n - j) 0) : ℕ) : ℝ) =
        (d.U : ℝ) * min (cutCost G c (prefCut j)) (cutCost G c (prefCut j)ᶜ) := by
    intro j hj1 hjn
    rw [Nat.cast_min, hfwd_exact j hj1 hjn, hbwd_exact j hj1 hjn,
      mul_min_of_nonneg _ _ (le_of_lt h.U_pos_real)]
  -- Inductive invariant for `prefixScanStep` over `k ≤ n - 1`.
  let ctx := ((x, sumPrefix piL n, perm), (fwdCut, bwdCut))
  have hscan : ∀ k : ℕ, k ≤ n - 1 →
      let st := (List.range k).foldl (prefixScanStep ctx) (0, 0, 0, 0, 1)
      st.1 = ∑ v ∈ prefCut k, d.piNum v ∧
      (st.2.1 = 0 ∨ st.2.1 = 1) ∧
      (st.2.1 = 1 →
        1 ≤ st.2.2.1 ∧ st.2.2.1 ≤ k ∧
        (balNum : ℝ) / (balDen : ℝ) ≤
          min (π.measure (prefCut st.2.2.1)) (π.measure (prefCut st.2.2.1)ᶜ) ∧
        (st.2.2.2.1 : ℝ) = (d.U : ℝ) *
          min (cutCost G c (prefCut st.2.2.1)) (cutCost G c (prefCut st.2.2.1)ᶜ) ∧
        (st.2.2.2.2 : ℝ) = (d.piTotal : ℝ) *
          min (π.measure (prefCut st.2.2.1)) (π.measure (prefCut st.2.2.1)ᶜ)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k →
        score.getD (perm.getD (j - 1) 0) 0 < score.getD (perm.getD j 0) 0 →
        (balNum : ℝ) / (balDen : ℝ) ≤ min (π.measure (prefCut j)) (π.measure (prefCut j)ᶜ) →
        st.2.1 = 1 ∧ expansion G π c (prefCut st.2.2.1) ≤ expansion G π c (prefCut j)) := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.range_zero, List.foldl_nil]
      refine ⟨by simp [prefCut], by simp, fun h0 => by omega,
        fun j hj1 hj0 => by omega⟩
    | succ k ih =>
      obtain ⟨hpi_k, hflg, hok_k, hopt_k⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (List.range k).foldl (prefixScanStep ctx) (0, 0, 0, 0, 1)
      have hpi_next : st.1 + piL.getD (perm.getD k 0) 0 =
          ∑ v ∈ prefCut (k + 1), d.piNum v := by
        rw [hpi_k, ← hpiS_eq k (by omega), ← hpiS_eq (k + 1) (by omega), Finset.sum_range_succ]
      have hbal_iff :
          balNum * sumPrefix piL n ≤
            min (st.1 + piL.getD (perm.getD k 0) 0)
              (sumPrefix piL n - (st.1 + piL.getD (perm.getD k 0) 0)) * balDen ↔
          (balNum : ℝ) / (balDen : ℝ) ≤
            min (π.measure (prefCut (k + 1))) (π.measure (prefCut (k + 1))ᶜ) := by
        rw [hpiTot_eq, hpi_next]
        have hbd : (0 : ℝ) < balDen := by exact_mod_cast hbalDen
        have hpt : (0 : ℝ) < d.piTotal := by exact_mod_cast h.piTotal_pos
        rw [div_le_iff₀ hbd]
        have hmul_iff : (balNum : ℝ) * (d.piTotal : ℝ) ≤
            ((min (∑ v ∈ prefCut (k + 1), d.piNum v)
              (d.piTotal - ∑ v ∈ prefCut (k + 1), d.piNum v) : ℕ) : ℝ) * (balDen : ℝ) ↔
            (balNum : ℝ) ≤ min (π.measure (prefCut (k + 1))) (π.measure (prefCut (k + 1))ᶜ) *
              (balDen : ℝ) := by
          rw [hbal_exact (k + 1) (by omega)]
          constructor
          · intro hle
            have h1 : (balNum : ℝ) * (d.piTotal : ℝ) ≤
                (min (π.measure (prefCut (k + 1))) (π.measure (prefCut (k + 1))ᶜ) *
                  (balDen : ℝ)) * (d.piTotal : ℝ) := by linarith
            exact le_of_mul_le_mul_right h1 hpt
          · intro hle
            have h1 := mul_le_mul_of_nonneg_right hle (le_of_lt hpt)
            linarith
        rw [← hmul_iff]
        exact ⟨fun hle => by exact_mod_cast hle, fun hle => by exact_mod_cast hle⟩
      have hbal_pos_j : ∀ j : ℕ, 1 ≤ j → j ≤ n - 1 →
          0 < min (π.measure (prefCut j)) (π.measure (prefCut j)ᶜ) := by
        intro j hj1 hjn
        apply lt_min
        · apply π.measure_pos_of_nonempty
          have h0 : perm.getD 0 0 < n := by
            rw [List.getD_eq_getElem _ _ (by omega)]
            exact List.mem_range.mp (hperm_perm.subset (List.getElem_mem (by omega)))
          refine ⟨⟨perm.getD 0 0, h0⟩, ?_⟩
          simp only [prefCut, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hrk_perm 0 (by omega)]; omega
        · apply π.measure_pos_of_nonempty
          have hlast : perm.getD (n - 1) 0 < n := by
            rw [List.getD_eq_getElem _ _ (by omega)]
            exact List.mem_range.mp (hperm_perm.subset (List.getElem_mem (by omega)))
          refine ⟨⟨perm.getD (n - 1) 0, hlast⟩, ?_⟩
          simp only [Finset.mem_compl, prefCut, Finset.mem_filter, Finset.mem_univ, true_and,
            not_lt]
          rw [hrk_perm (n - 1) (by omega)]; omega
      -- Unfold one step of `prefixScanStep`.
      unfold prefixScanStep
      dsimp only [ctx, x, mkThresholdSweepInput]
      by_cases htie : score.getD (perm.getD k 0) 0 < score.getD (perm.getD (k + 1) 0) 0
      · rw [if_pos htie]
        by_cases hbal : balNum * sumPrefix piL n ≤
            min (st.1 + piL.getD (perm.getD k 0) 0)
              (sumPrefix piL n - (st.1 + piL.getD (perm.getD k 0) 0)) * balDen
        · rw [if_pos hbal]
          have hbalR : (balNum : ℝ) / (balDen : ℝ) ≤
              min (π.measure (prefCut (k + 1))) (π.measure (prefCut (k + 1))ᶜ) :=
            hbal_iff.mp hbal
          have hcutR := hcut_exact (k + 1) (by omega) (by omega)
          have hbalR_eq : ((min (st.1 + piL.getD (perm.getD k 0) 0)
              (sumPrefix piL n - (st.1 + piL.getD (perm.getD k 0) 0)) : ℕ) : ℝ) =
              (d.piTotal : ℝ) *
                min (π.measure (prefCut (k + 1))) (π.measure (prefCut (k + 1))ᶜ) := by
            rw [hpiTot_eq, hpi_next]; exact hbal_exact (k + 1) (by omega)
          by_cases hf0 : st.2.1 = 0
          · rw [if_pos hf0]
            refine ⟨hpi_next, Or.inr rfl,
              fun _ => ⟨by dsimp only; omega, le_rfl, hbalR, hcutR, hbalR_eq⟩, ?_⟩
            intro j hj1 hjk hsc hbj
            rcases Nat.lt_or_eq_of_le hjk with hlt | rfl
            · exact absurd (hopt_k j hj1 (by omega) hsc hbj).1 (by omega)
            · exact ⟨rfl, le_rfl⟩
          · rw [if_neg hf0]
            have hf1 : st.2.1 = 1 := by omega
            obtain ⟨hb1, hbk, hbbal, hbcut, hbbal_eq⟩ := hok_k hf1
            have hcmp_iff :
                min (fwdCut.getD (k + 1) 0) (bwdCut.getD (n - (k + 1)) 0) * st.2.2.2.2 <
                  st.2.2.2.1 * min (st.1 + piL.getD (perm.getD k 0) 0)
                    (sumPrefix piL n - (st.1 + piL.getD (perm.getD k 0) 0)) ↔
                expansion G π c (prefCut (k + 1)) < expansion G π c (prefCut st.2.2.1) := by
              have hUpos : (0 : ℝ) < d.U := h.U_pos_real
              have hPpos : (0 : ℝ) < d.piTotal := by exact_mod_cast h.piTotal_pos
              have hb1_pos := hbal_pos_j (k + 1) (by omega) (by omega)
              have hb2_pos := hbal_pos_j st.2.2.1 hb1 (by omega)
              unfold expansion
              rw [div_lt_div_iff₀ hb1_pos hb2_pos]
              have hreal_iff :
                  ((min (fwdCut.getD (k + 1) 0) (bwdCut.getD (n - (k + 1)) 0) : ℕ) : ℝ) *
                    (st.2.2.2.2 : ℝ) <
                  (st.2.2.2.1 : ℝ) *
                    ((min (st.1 + piL.getD (perm.getD k 0) 0)
                      (sumPrefix piL n - (st.1 + piL.getD (perm.getD k 0) 0)) : ℕ) : ℝ) ↔
                  min (cutCost G c (prefCut (k + 1))) (cutCost G c (prefCut (k + 1))ᶜ) *
                    min (π.measure (prefCut st.2.2.1)) (π.measure (prefCut st.2.2.1)ᶜ) <
                  min (cutCost G c (prefCut st.2.2.1)) (cutCost G c (prefCut st.2.2.1)ᶜ) *
                    min (π.measure (prefCut (k + 1))) (π.measure (prefCut (k + 1))ᶜ) := by
                rw [hcutR, hbbal_eq, hbcut, hbalR_eq]
                have hUP : (0 : ℝ) < (d.U : ℝ) * (d.piTotal : ℝ) := mul_pos hUpos hPpos
                constructor
                · intro hlt
                  have : ((d.U : ℝ) * (d.piTotal : ℝ)) *
                      (min (cutCost G c (prefCut (k + 1))) (cutCost G c (prefCut (k + 1))ᶜ) *
                        min (π.measure (prefCut st.2.2.1)) (π.measure (prefCut st.2.2.1)ᶜ)) <
                      ((d.U : ℝ) * (d.piTotal : ℝ)) *
                      (min (cutCost G c (prefCut st.2.2.1)) (cutCost G c (prefCut st.2.2.1)ᶜ) *
                        min (π.measure (prefCut (k + 1))) (π.measure (prefCut (k + 1))ᶜ)) := by
                    linarith
                  exact lt_of_mul_lt_mul_left this (le_of_lt hUP)
                · intro hlt
                  have := mul_lt_mul_of_pos_left hlt hUP
                  linarith
              rw [← hreal_iff]
              exact ⟨fun hlt => by exact_mod_cast hlt, fun hlt => by exact_mod_cast hlt⟩
            by_cases hbetter :
                min (fwdCut.getD (k + 1) 0) (bwdCut.getD (n - (k + 1)) 0) * st.2.2.2.2 <
                  st.2.2.2.1 * min (st.1 + piL.getD (perm.getD k 0) 0)
                    (sumPrefix piL n - (st.1 + piL.getD (perm.getD k 0) 0))
            · rw [if_pos hbetter]
              have hltE := hcmp_iff.mp hbetter
              refine ⟨hpi_next, Or.inr rfl,
                fun _ => ⟨by dsimp only; omega, le_rfl, hbalR, hcutR, hbalR_eq⟩, ?_⟩
              intro j hj1 hjk hsc hbj
              rcases Nat.lt_or_eq_of_le hjk with hlt | rfl
              · exact ⟨rfl, (le_of_lt hltE).trans (hopt_k j hj1 (by omega) hsc hbj).2⟩
              · exact ⟨rfl, le_rfl⟩
            · rw [if_neg hbetter]
              have hgeE : expansion G π c (prefCut st.2.2.1) ≤
                  expansion G π c (prefCut (k + 1)) :=
                not_lt.mp (fun hlt => hbetter (hcmp_iff.mpr hlt))
              refine ⟨hpi_next, Or.inr hf1,
                fun _ => ⟨hb1, by dsimp only; omega, hbbal, hbcut, hbbal_eq⟩, ?_⟩
              intro j hj1 hjk hsc hbj
              rcases Nat.lt_or_eq_of_le hjk with hlt | rfl
              · exact hopt_k j hj1 (by omega) hsc hbj
              · exact ⟨hf1, hgeE⟩
        · rw [if_neg hbal]
          refine ⟨hpi_next, hflg,
            fun hf1 => let ⟨a, b, c1, c2, c3⟩ := hok_k hf1; ⟨a, by dsimp only; omega, c1, c2, c3⟩,
            ?_⟩
          intro j hj1 hjk hsc hbj
          rcases Nat.lt_or_eq_of_le hjk with hlt | rfl
          · exact hopt_k j hj1 (by omega) hsc hbj
          · exact absurd (hbal_iff.mpr hbj) hbal
      · rw [if_neg htie]
        refine ⟨hpi_next, hflg,
          fun hf1 => let ⟨a, b, c1, c2, c3⟩ := hok_k hf1; ⟨a, by dsimp only; omega, c1, c2, c3⟩,
          ?_⟩
        intro j hj1 hjk hsc hbj
        rcases Nat.lt_or_eq_of_le hjk with hlt | rfl
        · exact hopt_k j hj1 (by omega) hsc hbj
        · exact absurd hsc htie
  -- Assemble the 3 conclusions of `thresholdSweep_spec`.
  obtain ⟨_, _, hok_fin, hopt_fin⟩ := hscan (n - 1) le_rfl
  have hcut_eq : out.2 =
      (List.range n).map (fun v => if rank.getD v 0 < out.1.2.1 then (1, 0) else (0, 0)) := rfl
  have hS_out_eq : S_out = prefCut out.1.2.1 := by
    ext v
    simp only [S_out, prefCut, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hcut_eq, List.getD_eq_getElem _ _ (by simp [n]), List.getElem_map, List.getElem_range]
    split_ifs with hlt
    · simp only [hlt]
    · simp only [hlt, Prod.mk.injEq, Nat.zero_ne_one, false_and]
  refine ⟨by rw [hcut_eq]; simp [n], ?_, ?_⟩
  · intro hf1
    obtain ⟨_, _, h1, h2, h3⟩ := hok_fin hf1
    rw [hS_out_eq]
    exact ⟨h1, h2, h3⟩
  · intro t S_t hpos_t hbal_t
    -- Show `S_t = prefCut j` for `j = S_t.card` with `1 ≤ j ≤ n - 1` and a tie boundary at `j`.
    have hSne : S_t.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : π.measure S_t = 0 := by simp [ProbMeasure.measure, hemp]
      linarith [min_le_left (π.measure S_t) (π.measure S_tᶜ)]
    have hScne : S_tᶜ.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : π.measure S_tᶜ = 0 := by simp [ProbMeasure.measure, hemp]
      linarith [min_le_right (π.measure S_t) (π.measure S_tᶜ)]
    let j : ℕ := S_t.card
    have hj1 : 1 ≤ j := Finset.card_pos.mpr hSne
    have hjn : j ≤ n - 1 := by
      have hadd := Finset.card_add_card_compl S_t
      have hsc1 : 1 ≤ S_tᶜ.card := Finset.card_pos.mpr hScne
      simp only [Fintype.card_fin] at hadd
      omega
    -- Every vertex in `S_t` has strictly smaller `score` (hence smaller `rank`) than every `S_tᶜ`.
    have hscore_lt : ∀ u ∈ S_t, ∀ w ∈ S_tᶜ, score.getD u.val 0 < score.getD w.val 0 := by
      intro u hu w hw
      have hu' : (score.getD u.val 0 : ℝ) ≤ t := (Finset.mem_filter.mp hu).2
      have hw' : t < (score.getD w.val 0 : ℝ) := by
        have hnot : w ∉ S_t := Finset.mem_compl.mp hw
        simp only [S_t, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
        exact hnot
      exact_mod_cast (lt_of_le_of_lt hu' hw')
    have hrk_lt_sep : ∀ u ∈ S_t, ∀ w ∈ S_tᶜ, rank.getD u.val 0 < rank.getD w.val 0 := by
      intro u hu w hw
      have hlt_s := hscore_lt u hu w hw
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · have := hrk_inj u w heq.symm
        subst this
        exact (Finset.mem_compl.mp hw) hu
      · have hle_s := hscore_mono (rank.getD w.val 0) (rank.getD u.val 0) hgt (hrk_v u).1
        rw [(hrk_v w).2, (hrk_v u).2] at hle_s
        omega
    have hSt_eq : S_t = prefCut j := by
      have hcard_pref : (prefCut j).card = j := by
        have hbij : (prefCut j).card = (Finset.range j).card := by
          refine Finset.card_bij (fun v _ => rank.getD v.val 0) ?_ ?_ ?_
          · intro v hv; exact Finset.mem_range.mpr (Finset.mem_filter.mp hv).2
          · intro u _ v _ huv; exact hrk_inj u v huv
          · intro r hr
            have hr' : r < j := Finset.mem_range.mp hr
            have hpr : perm.getD r 0 < n := by
              rw [List.getD_eq_getElem _ _ (by omega)]
              exact List.mem_range.mp (hperm_perm.subset (List.getElem_mem (by omega)))
            refine ⟨⟨perm.getD r 0, hpr⟩, ?_, hrk_perm r (by omega)⟩
            simp only [prefCut, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hrk_perm r (by omega)]; exact hr'
        simpa using hbij
      have hsub : S_t ⊆ prefCut j := by
        intro u hu
        simp only [prefCut, Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hge
        push Not at hge
        -- Then every `w ∈ prefCut j` has `rk w < j ≤ rk u`, so `w ∈ S_t` (else `rk u < rk w`).
        have hpref_sub : prefCut j ⊆ S_t := by
          intro w hw
          by_contra hwnot
          have hlt := hrk_lt_sep u hu w (Finset.mem_compl.mpr hwnot)
          have hw_rk : rank.getD w.val 0 < j := (Finset.mem_filter.mp hw).2
          omega
        have hu_not : u ∉ prefCut j := by
          simp only [prefCut, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; exact hge
        have hcard_lt : (prefCut j).card < S_t.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hpref_sub, fun heq => hu_not (heq ▸ hu)⟩)
        rw [hcard_pref] at hcard_lt
        omega
      exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard_pref])
    have htie_j : score.getD (perm.getD (j - 1) 0) 0 < score.getD (perm.getD j 0) 0 := by
      have hu_lt : perm.getD (j - 1) 0 < n := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact List.mem_range.mp (hperm_perm.subset (List.getElem_mem (by omega)))
      have hw_lt : perm.getD j 0 < n := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact List.mem_range.mp (hperm_perm.subset (List.getElem_mem (by omega)))
      have hu_mem : (⟨perm.getD (j - 1) 0, hu_lt⟩ : Fin n) ∈ S_t := by
        rw [hSt_eq]
        simp only [prefCut, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hrk_perm (j - 1) (by omega)]; omega
      have hw_mem : (⟨perm.getD j 0, hw_lt⟩ : Fin n) ∈ S_tᶜ := by
        rw [hSt_eq]
        simp only [Finset.mem_compl, prefCut, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
        rw [hrk_perm j (by omega)]
      exact hscore_lt ⟨perm.getD (j - 1) 0, hu_lt⟩ hu_mem ⟨perm.getD j 0, hw_lt⟩ hw_mem
    rw [hSt_eq] at hbal_t ⊢
    rw [hS_out_eq]
    exact hopt_fin j hj1 hjn htie_j hbal_t

end BlockFlow.Word.DirectedSpectral
