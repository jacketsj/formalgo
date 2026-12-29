import BlockFlow.Word.Applications.Direct.Edge

/-!
# WP7a helper: edge-reversal reduction `MinCostInput → EdgeInput 1` and compiled post-processor

Reverses every negative-cost edge `e` (`cost e < 0`) by swapping `(tail, head)`, replacing
`(lower, upper, start)` with `(-upper, -lower, -start)`, and setting `weight e = |cost e|`,
leaving demands untouched.

Provides:
1. Pure mathematical equivalence (`minCostToEdge`, `minCostToEdgeData_feasible`,
   `minCostToEdgeData_shifted`, `minCostPost_accepts`).
2. `minCostProvider_exists`: `CoreProvider MinCostInput CircuitStore` whose `core x` equals
   `edgeCoreInstance 1 _ _ A (minCostToEdge x)` (built in `O(n + m + 1)` front time directly
   from `MinCostData.sections`).
3. `minCostPostRegion`: compiled `O(y.2.2.1.length + 1)` `VerifiedRegion` swapping `(pos, neg)`
   on every flow entry whose edge has `cost e < 0`, preserving `flag`, `denom`, `prices`, and
   `inputMetric`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Applications.Direct

open Engine Engine.Library Engine.FixedGrid Engine.SignedRatio
open MachineKit.Control MachineKit.Control.Layout
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.Applications.Circuit BlockFlow.Applications.Circuit.Precision
open BlockFlow.Word BlockFlow.Word.Eval BlockFlow.Word.Program

/-! ## 1. Pure edge-reversal reduction `MinCostInput → EdgeInput 1` -/

/-- Edge-reversed `EdgeData` corresponding to `d : MinCostData`: edges with `cost e < 0` are
reversed and their box bounds/start flow negated; `weight e = |cost e|`. -/
def minCostToEdgeData (d : MinCostData) : EdgeData where
  n := d.n
  m := d.m
  U := d.U
  eps := d.eps
  delta := d.delta
  tail e := if d.cost e < 0 then d.head e else d.tail e
  head e := if d.cost e < 0 then d.tail e else d.head e
  lower e := if d.cost e < 0 then -d.upper e else d.lower e
  upper e := if d.cost e < 0 then -d.lower e else d.upper e
  start e := if d.cost e < 0 then -d.start e else d.start e
  demand := d.demand
  weight e := (d.cost e).natAbs

/-- Negate flow on every edge with `d.cost e < 0`. -/
def minCostFlipFlow {R : Type*} [Neg R] (d : MinCostData) (f : Fin d.m → R) : Fin d.m → R :=
  fun e => if d.cost e < 0 then -f e else f e

theorem minCostFlipFlow_invol {R : Type*} [AddGroup R] (d : MinCostData) (f : Fin d.m → R) :
    minCostFlipFlow d (minCostFlipFlow d f) = f := by
  funext e
  unfold minCostFlipFlow
  split_ifs <;> simp

theorem minCostToEdgeData_inflow {R : Type*} [AddCommGroup R] (d : MinCostData)
    (f : Fin d.m → R) (v : Fin d.n) :
    (minCostToEdgeData d).toNetData.graph.inflow (minCostFlipFlow d f) v =
      d.toNetData.graph.inflow f v := by
  dsimp only [Digraph.inflow, minCostToEdgeData, NetData.graph]
  refine Finset.sum_congr rfl fun e _ => ?_
  dsimp only [minCostFlipFlow]
  split_ifs <;> abel

theorem minCostToEdgeData_startFlow (d : MinCostData) :
    (minCostToEdgeData d).startFlow = minCostFlipFlow d d.startFlow := by
  funext e
  unfold NetData.startFlow NetData.val minCostToEdgeData minCostFlipFlow
  dsimp only
  split_ifs with h
  · simp [Int.cast_neg, neg_div]
  · rfl

theorem minCostToEdgeData_feasible (d : MinCostData) (f : Fin d.m → ℝ) :
    (minCostToEdgeData d).toNetData.Feasible (minCostFlipFlow d f) ↔
      d.toNetData.Feasible f := by
  unfold NetData.Feasible
  constructor
  · rintro ⟨hbox, hbal⟩
    refine ⟨fun e => ?_, fun v => ?_⟩
    · have he := hbox e
      dsimp only [minCostToEdgeData, minCostFlipFlow, NetData.val] at he ⊢
      split_ifs at he with hc
      · simp only [Int.cast_neg, neg_div] at he
        constructor <;> linarith
      · exact he
    · rw [← minCostToEdgeData_inflow d f v]
      exact hbal v
  · rintro ⟨hbox, hbal⟩
    refine ⟨fun e => ?_, fun v => ?_⟩
    · have he := hbox e
      dsimp only [minCostToEdgeData, minCostFlipFlow, NetData.val] at he ⊢
      split_ifs with hc
      · simp only [Int.cast_neg, neg_div]
        constructor <;> linarith
      · exact he
    · rw [minCostToEdgeData_inflow d f v]
      exact hbal v

theorem minCostToEdgeData_shifted (d : MinCostData) (f : Fin d.m → ℝ) :
    (minCostToEdgeData d).shifted 1 (minCostFlipFlow d f) = d.shiftedCost f := by
  unfold EdgeData.shifted MinCostData.shiftedCost
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [pow_one]
  dsimp only [minCostToEdgeData, minCostFlipFlow, NetData.val]
  by_cases hc : d.cost e < 0
  · have hnot : ¬ (0 ≤ d.cost e) := by omega
    rw [if_pos hc, if_pos hc, if_neg hnot]
    have habs : ((d.cost e).natAbs : ℝ) = ((-d.cost e : ℤ) : ℝ) := by
      have h1 : ((d.cost e).natAbs : ℤ) = -d.cost e := Int.ofNat_natAbs_of_nonpos (by omega)
      have h2 : (((d.cost e).natAbs : ℤ) : ℝ) = ((-d.cost e : ℤ) : ℝ) := by exact_mod_cast h1
      simpa using h2
    rw [habs, Int.cast_neg, Int.cast_neg]
    ring
  · have hge : 0 ≤ d.cost e := by omega
    rw [if_neg hc, if_neg hc, if_pos hge]
    have habs : ((d.cost e).natAbs : ℝ) = (d.cost e : ℝ) := by
      have h1 : ((d.cost e).natAbs : ℤ) = d.cost e := Int.natAbs_of_nonneg hge
      have h2 : (((d.cost e).natAbs : ℤ) : ℝ) = (d.cost e : ℝ) := by exact_mod_cast h1
      simpa using h2
    rw [habs]

theorem minCostToEdgeData_valid {d : MinCostData} (hv : d.Valid) :
    (minCostToEdgeData d).Valid 1 := by
  have hnet : (minCostToEdgeData d).toNetData.Valid :=
    { eps_pos := hv.net.eps_pos
      eps_le := hv.net.eps_le
      delta_pos := hv.net.delta_pos
      delta_le := hv.net.delta_le
      lower_small := fun e => by
        dsimp only [NetData.Small, minCostToEdgeData]
        split_ifs
        · simpa [NetData.Small] using hv.net.upper_small e
        · exact hv.net.lower_small e
      upper_small := fun e => by
        dsimp only [NetData.Small, minCostToEdgeData]
        split_ifs
        · simpa [NetData.Small] using hv.net.lower_small e
        · exact hv.net.upper_small e
      start_small := fun e => by
        dsimp only [NetData.Small, minCostToEdgeData]
        split_ifs
        · simpa [NetData.Small] using hv.net.start_small e
        · exact hv.net.start_small e
      demand_small := hv.net.demand_small
      interior := fun e => by
        have hs := hv.net.interior e
        dsimp only [minCostToEdgeData]
        split_ifs <;> omega
      balance := fun v => by
        have hstart : (minCostToEdgeData d).start = minCostFlipFlow d d.start := by
          funext e; rfl
        rw [hstart, minCostToEdgeData_inflow]
        exact hv.net.balance v }
  refine ⟨hnet, fun e => hv.cost_small e, ?_⟩
  rw [minCostToEdgeData_startFlow, minCostToEdgeData_shifted]
  exact hv.start_cost

/-- Map `MinCostInput → EdgeInput 1` preserving `R` and `size` identically. -/
def minCostToEdge (x : MinCostInput) : EdgeInput 1 :=
  ⟨minCostToEdgeData x.1, minCostToEdgeData_valid x.2⟩

theorem minCostToEdge_R (x : MinCostInput) :
    PublicInput.R (minCostToEdge x) = PublicInput.R x := rfl

theorem minCostToEdge_size (x : MinCostInput) :
    PublicInput.size (minCostToEdge x) = PublicInput.size x := rfl

/-! ## 2. Exact flat-stream layout of `MinCostData.sections` -/

theorem minCost_cost_getD (d : MinCostData) (e : Fin d.m) :
    let s := Formalgo.Code.encode (Value := ℕ) d.sections
    let base := netEnd d.n d.m + 1 + 3 * e.val
    s.getD (base + 1) 0 = (d.cost e).toNat ∧
    s.getD (base + 2) 0 = (-d.cost e).toNat := by
  let extra : List (List (List ℕ)) := [List.ofFn fun e : Fin d.m => NetData.signed (d.cost e)]
  have hsec : d.sections = d.toNetData.sections ++ extra := rfl
  have hex : extra.flatMap encodeSec =
      d.m :: (List.ofFn fun e : Fin d.m => NetData.signed (d.cost e)).flatMap
        (fun r => r.length :: r) := by
    simp [extra, encodeSec]
  have hget : ∀ k, (Formalgo.Code.encode (Value := ℕ) d.sections).getD (netEnd d.n d.m + 1 + k) 0 =
      ((List.ofFn fun e : Fin d.m => NetData.signed (d.cost e)).flatMap
        (fun r => r.length :: r)).getD k 0 := fun k => by
    have h1 := netSections_extra_getD d.toNetData extra (k + 1)
    rw [← hsec, hex] at h1
    rw [show netEnd d.n d.m + 1 + k = netEnd d.n d.m + (k + 1) by omega, h1]
    rfl
  have huni := flatMap_ofFn_uniform_getD (w := 2)
    (fun e : Fin d.m => NetData.signed (d.cost e)) (fun _ => rfl) e
  have h1 : (Formalgo.Code.encode (Value := ℕ) d.sections).getD
      (netEnd d.n d.m + 1 + 3 * e.val + 1) 0 = (d.cost e).toNat := by
    rw [Nat.add_assoc, hget (3 * e.val + 1), show 3 * e.val + 1 = e.val * (2 + 1) + 1 + 0 by omega]
    exact huni 0 (by decide)
  have h2 : (Formalgo.Code.encode (Value := ℕ) d.sections).getD
      (netEnd d.n d.m + 1 + 3 * e.val + 2) 0 = (-d.cost e).toNat := by
    rw [Nat.add_assoc, hget (3 * e.val + 2), show 3 * e.val + 2 = e.val * (2 + 1) + 1 + 1 by omega]
    exact huni 1 (by decide)
  exact ⟨h1, h2⟩

theorem minCost_sections_length (d : MinCostData) :
    (Formalgo.Code.encode (Value := ℕ) d.sections).length =
      11 + 12 * d.m + 3 * d.n := by
  unfold MinCostData.sections
  rw [netSections_prefix_length]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, encodeSec, List.length_cons]
  have hclen := flatMap_ofFn_uniform_length (w := 2)
    (fun e : Fin d.m => NetData.signed (d.cost e)) (fun _ => rfl)
  rw [hclen]
  unfold netEnd
  omega

theorem signed_neg_iff (j : ℤ) : ((-j).toNat ≠ 0) ↔ j < 0 := by omega

theorem signed_abs_eq (j : ℤ) : j.toNat + (-j).toNat = j.natAbs := by omega

/-! ## 3. Compiled `O(y.2.2.1.length + 1)` output post-processor (`minCostPostRegion`) -/

/-- Flip flow pair `i` of `y.2.2.1` when edge `i` of `raw` has negative cost (`c_neg ≠ 0`). -/
def minCostFlipEntry (x : (List ℕ × ℕ) × List (ℕ × ℕ)) (i : ℕ) : ℕ × ℕ :=
  let raw := x.1.1
  let costBase := x.1.2
  let flows := x.2
  let p := flows.getD i (0, 0)
  let cneg := raw.getD (costBase + 3 * i + 2) 0
  if cneg = 0 then p else (p.2, p.1)

/-- Post-processing map on `(raw, y)` that swaps `(pos, neg)` on negative-cost edges and
preserves `flag`, `denom`, and `prices`. -/
def minCostPost (inp : List ℕ × Output) : Output :=
  let raw := inp.1
  let y := inp.2
  let n := raw.getD 3 0
  let m := raw.getD 4 0
  let costBase := 10 + 9 * m + 3 * n + 1
  let flows' := (List.range y.2.2.1.length).map (minCostFlipEntry ((raw, costBase), y.2.2.1))
  (y.1, y.2.1, flows', y.2.2.2)

theorem minCostPost_flag (raw : List ℕ) (y : Output) :
    (minCostPost (raw, y)).1 = y.1 := rfl

theorem minCostPost_denom (raw : List ℕ) (y : Output) :
    (minCostPost (raw, y)).2.1 = y.2.1 := rfl

theorem minCostPost_flows_length (raw : List ℕ) (y : Output) :
    (minCostPost (raw, y)).2.2.1.length = y.2.2.1.length := by
  simp [minCostPost]

theorem minCostPost_flow (d : MinCostData) (y : Output) (hlen : y.2.2.1.length = d.m) :
    (minCostPost (Formalgo.Code.encode (Value := ℕ) d.sections, y)).flow =
      minCostFlipFlow d (y.flow (m := d.m)) := by
  funext e
  let extra : List (List (List ℕ)) := [List.ofFn fun e : Fin d.m => NetData.signed (d.cost e)]
  have hsec : d.sections = d.toNetData.sections ++ extra := rfl
  have hhdr := netHeader_getD d.toNetData extra
  rw [← hsec] at hhdr
  have hc := minCost_cost_getD d e
  dsimp only [netEnd] at hc
  unfold Output.flow minCostPost minCostFlipFlow
  dsimp only
  rw [hhdr.1, hhdr.2.1]
  have hlt : e.val < ((List.range y.2.2.1.length).map
      (minCostFlipEntry ((Formalgo.Code.encode (Value := ℕ) d.sections,
        10 + 9 * d.m + 3 * d.n + 1), y.2.2.1))).length := by
    simp [hlen]
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_map, List.getElem_range]
  unfold minCostFlipEntry
  dsimp only
  rw [hc.2]
  by_cases hneg : d.cost e < 0
  · have hne : (-d.cost e).toNat ≠ 0 := (signed_neg_iff _).mpr hneg
    rw [if_neg hne, if_pos hneg]
    unfold readNumber
    ring
  · have heq : (-d.cost e).toNat = 0 := by omega
    rw [if_pos heq, if_neg hneg]

theorem minCostPost_accepts (x : MinCostInput) (y : Output)
    (h : AcceptsCompare (minCostToEdge x).1.toNetData ((minCostToEdge x).1.shifted 1)
      (minCostToEdge x).1.ε (minCostToEdge x).1.δ y) :
    x.accepts (minCostPost (Formalgo.Code.encode (Value := ℕ) x.1.sections, y)) := by
  obtain ⟨hden, hlen, hfeas, hopt⟩ := h
  change y.2.2.1.length = x.1.m at hlen
  have hflow := minCostPost_flow x.1 y hlen
  have hfeas' : x.1.toNetData.Feasible
      (minCostPost (Formalgo.Code.encode (Value := ℕ) x.1.sections, y)).flow := by
    rw [hflow, ← minCostToEdgeData_feasible x.1, minCostFlipFlow_invol]
    exact hfeas
  refine ⟨hden, by rw [minCostPost_flows_length, hlen], hfeas', fun g hg => ?_⟩
  have hg' : (minCostToEdge x).1.toNetData.Feasible (minCostFlipFlow x.1 g) :=
    (minCostToEdgeData_feasible x.1 g).mpr hg
  have hcomp := hopt (minCostFlipFlow x.1 g) hg'
  change (minCostToEdgeData x.1).shifted 1 y.flow ≤
    (1 + x.1.ε) * (minCostToEdgeData x.1).shifted 1 (minCostFlipFlow x.1 g) + x.1.δ at hcomp
  rw [minCostToEdgeData_shifted] at hcomp
  rw [hflow]
  have hshift := minCostToEdgeData_shifted x.1 (minCostFlipFlow x.1 y.flow)
  rw [minCostFlipFlow_invol] at hshift
  rw [← hshift]
  exact hcomp

/-- `minCostPost` preserves `inputMetric y` identically (swapping pair components preserves
both the encoded length and the maximum entry of `Code.encode y`). -/
theorem minCostPost_inputMetric_eq (raw : List ℕ) (y : Output) :
    inputMetric (minCostPost (raw, y)) = inputMetric y := by
  have hpair : ∀ (l : List (ℕ × ℕ)) (f : ℕ → ℕ × ℕ),
      (∀ i (hi : i < l.length), f i = l[i] ∨ f i = (l[i].2, l[i].1)) →
      let l' := (List.range l.length).map f
      (Formalgo.Code.encode (Value := ℕ) l').length =
        (Formalgo.Code.encode (Value := ℕ) l).length ∧
      (∀ a, (Formalgo.Code.encode (Value := ℕ) l').foldr max a =
        (Formalgo.Code.encode (Value := ℕ) l).foldr max a) := by
    intro l f hf
    have hfm : ∀ (l1 l2 : List (ℕ × ℕ)), l1.length = l2.length →
        (∀ i (h1 : i < l1.length) (h2 : i < l2.length),
          l1[i] = l2[i] ∨ l1[i] = (l2[i].2, l2[i].1)) →
        (l1.flatMap (Formalgo.Code.encode (Value := ℕ))).length =
          (l2.flatMap (Formalgo.Code.encode (Value := ℕ))).length ∧
        ∀ a, (l1.flatMap (Formalgo.Code.encode (Value := ℕ))).foldr max a =
          (l2.flatMap (Formalgo.Code.encode (Value := ℕ))).foldr max a := by
      intro l1
      induction l1 with
      | nil =>
        intro l2 hlen _
        cases l2 with
        | nil => exact ⟨rfl, fun _ => rfl⟩
        | cons _ _ => simp at hlen
      | cons p1 t1 ih =>
        intro l2 hlen hall
        cases l2 with
        | nil => simp at hlen
        | cons p2 t2 =>
          have htlen : t1.length = t2.length := by simpa using hlen
          have h0 := hall 0 (by simp) (by simp)
          simp only [List.getElem_cons_zero] at h0
          have hih := ih t2 htlen fun i h1 h2 => by
            have := hall (i + 1) (by simp; omega) (by simp; omega)
            simpa only [List.getElem_cons_succ] using this
          refine ⟨?_, fun a => ?_⟩
          · simp only [List.flatMap_cons, List.length_append]
            have hp : (Formalgo.Code.encode (Value := ℕ) p1).length =
                (Formalgo.Code.encode (Value := ℕ) p2).length := by
              rcases h0 with rfl | rfl <;> rfl
            omega
          · simp only [List.flatMap_cons, List.foldr_append, hih.2 a]
            rcases h0 with rfl | rfl
            · rfl
            · change max p2.2 (max p2.1 _) = max p2.1 (max p2.2 _)
              omega
    have hl' : ((List.range l.length).map f).length = l.length := by simp
    have hall : ∀ i (h1 : i < ((List.range l.length).map f).length) (h2 : i < l.length),
        ((List.range l.length).map f)[i]'h1 = l[i]'h2 ∨
          ((List.range l.length).map f)[i]'h1 = ((l[i]'h2).2, (l[i]'h2).1) := by
      intro i h1 h2
      simp only [List.getElem_map, List.getElem_range]
      exact hf i h2
    have hres := hfm _ l hl' hall
    refine ⟨?_, fun a => ?_⟩
    · change (((List.range l.length).map f).length ::
        (((List.range l.length).map f).flatMap (Formalgo.Code.encode (Value := ℕ)))).length =
        (l.length :: (l.flatMap (Formalgo.Code.encode (Value := ℕ)))).length
      simp only [List.length_cons, hres.1]
    · change max ((List.range l.length).map f).length
        ((((List.range l.length).map f).flatMap (Formalgo.Code.encode (Value := ℕ))).foldr max a) =
        max l.length ((l.flatMap (Formalgo.Code.encode (Value := ℕ))).foldr max a)
      rw [hl', hres.2 a]
  have hfl := hpair y.2.2.1
    (minCostFlipEntry ((raw, 10 + 9 * raw.getD 4 0 + 3 * raw.getD 3 0 + 1), y.2.2.1))
    (fun i hi => by
      unfold minCostFlipEntry
      dsimp only
      rw [List.getD_eq_getElem _ _ hi]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl)
  unfold inputMetric minCostPost
  dsimp only
  change ((y.1 :: y.2.1 :: (Formalgo.Code.encode (Value := ℕ)
      ((List.range y.2.2.1.length).map _) ++
      Formalgo.Code.encode (Value := ℕ) y.2.2.2)).foldr max
      (y.1 :: y.2.1 :: (Formalgo.Code.encode (Value := ℕ)
        ((List.range y.2.2.1.length).map _) ++
        Formalgo.Code.encode (Value := ℕ) y.2.2.2)).length) =
    ((y.1 :: y.2.1 :: (Formalgo.Code.encode (Value := ℕ) y.2.2.1 ++
      Formalgo.Code.encode (Value := ℕ) y.2.2.2)).foldr max
      (y.1 :: y.2.1 :: (Formalgo.Code.encode (Value := ℕ) y.2.2.1 ++
        Formalgo.Code.encode (Value := ℕ) y.2.2.2)).length)
  simp only [List.length_cons, List.length_append, hfl.1, List.foldr_cons, List.foldr_append,
    hfl.2]

private def mcFlipEntry2 (x : ((List ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) (i : ℕ) : ℕ × ℕ :=
  minCostFlipEntry x.1 i

private def mcFlipKeepFn (z : (((List ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ) :
    ((((List ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ) × (ℕ × ℕ) :=
  (z, mcFlipEntry2 z.1 z.2)

private noncomputable def mcFlipKeepRegion :
    VerifiedRegion (fun z : (((List ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ =>
      (z, mcFlipEntry2 z.1 z.2)) :=
  (verified_action(mcFlipKeepFn)).congr (fun _ => rfl)

private noncomputable def mcFlipKeepTree :
    InvariantProgram mcFlipKeepRegion.plan.kernel := .infer _

private noncomputable def mcFlipKeepBound :
    OutputBound (fun z : (((List ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ =>
      (z, mcFlipEntry2 z.1 z.2)) :=
  Classical.choice
    (mcFlipKeepRegion.code.outputBound (ht := mcFlipKeepRegion.growth)
      mcFlipKeepRegion.plan.correct)

private noncomputable def mcFlipPlan :
    Algorithm (fun x : ((List ℕ × ℕ) × List (ℕ × ℕ)) × ℕ =>
      (x, (List.range x.2).map (mcFlipEntry2 x))) :=
  OwnedTabulate.plan mcFlipEntry2 mcFlipKeepRegion.plan (fun x => x.2)

private instance : Growth mcFlipPlan.cost := by
  letI := mcFlipKeepRegion.growth
  change Growth (fun x : ((List ℕ × ℕ) × List (ℕ × ℕ)) × ℕ =>
    x.2 + 1 + OwnedTabulate.traverseWork mcFlipEntry2 mcFlipKeepRegion.plan
      (fun x => x.2) x)
  unfold OwnedTabulate.traverseWork
  infer_instance

private noncomputable def mcFlipTree : InvariantProgram mcFlipPlan.kernel :=
  OwnedTabulate.tree mcFlipEntry2 mcFlipKeepRegion.plan (fun x => x.2)
    mcFlipKeepRegion.code mcFlipKeepTree mcFlipKeepBound

private noncomputable def mcFlipRegion :
    VerifiedRegion (fun x : ((List ℕ × ℕ) × List (ℕ × ℕ)) × ℕ =>
      (x, (List.range x.2).map (mcFlipEntry2 x))) :=
  VerifiedRegion.ofPlan mcFlipPlan (compile_invariant_region(mcFlipTree))

private def mcPostOpen (inp : List ℕ × Output) :
    (((List ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ × List (ℕ × ℕ)) :=
  let raw := inp.1
  let y := inp.2
  let n := raw.getD 3 0
  let m := raw.getD 4 0
  ((((raw, 10 + 9 * m + 3 * n + 1), y.2.2.1), y.2.2.1.length), (y.1, y.2.1, y.2.2.2))

private def mcPostClose
    (z : ((((List ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ × List (ℕ × ℕ))) :
    Output :=
  (z.2.1, z.2.2.1, z.1.2, z.2.2.2)

/-- Compiled `O(y.2.2.1.length + 1)` post-processing region for `TMinCost`. -/
noncomputable def minCostPostRegion : VerifiedRegion minCostPost :=
  (((verified_action(mcPostOpen)).thenDo
    (mcFlipRegion.first _)).thenDo
    (verified_action(mcPostClose))).congr (fun _ => rfl)

theorem minCostPostRegion_cost (raw : List ℕ) (y : Output) :
    minCostPostRegion.plan.cost (raw, y) = 6 * y.2.2.1.length + 6 := by
  have hc : mcFlipRegion.plan.cost
      (((raw, 10 + 9 * raw.getD 4 0 + 3 * raw.getD 3 0 + 1), y.2.2.1), y.2.2.1.length) =
      6 * y.2.2.1.length + 4 :=
    ownedTabulate_action_cost (fun x : ((List ℕ × ℕ) × List (ℕ × ℕ)) × ℕ => x.2)
      mcFlipEntry2 mcFlipKeepRegion.plan (fun _ => rfl)
      (((raw, 10 + 9 * raw.getD 4 0 + 3 * raw.getD 3 0 + 1), y.2.2.1), y.2.2.1.length)
  change (1 + mcFlipRegion.plan.cost (mcPostOpen (raw, y)).1) + 1 = _
  dsimp only [mcPostOpen]
  omega

/-! ## 4. Direct `CoreProvider MinCostInput CircuitStore` (reusing `edgeCoreInstance 1`) -/

/-- Reversed `ParsedEdge` for edge `e` read directly from `MinCostData.sections`. -/
def mcEdgeEntry (x : List ℕ × ℕ × ℕ × ℕ) (e : ℕ) : ParsedEdge :=
  let s := x.1
  let n := x.2.1
  let m := x.2.2.1
  let U := x.2.2.2
  let eb := 9 + 9 * e
  let cb := 10 + 9 * m + 3 * n + 1 + 3 * e
  let tail := s.getD (eb + 1) 0
  let head := s.getD (eb + 2) 0
  let lp := s.getD (eb + 3) 0
  let ln := s.getD (eb + 4) 0
  let up := s.getD (eb + 5) 0
  let un := s.getD (eb + 6) 0
  let sp := s.getD (eb + 7) 0
  let sn := s.getD (eb + 8) 0
  let cneg := s.getD (cb + 2) 0
  if cneg = 0 then
    ((tail, head), ((lp, ln), (up, un), (sp, sn)), (e, U))
  else
    ((head, tail), ((un, up), (ln, lp), (sn, sp)), (e, U))

private def mcEdgeKeepFn (z : (List ℕ × ℕ × ℕ × ℕ) × ℕ) :
    ((List ℕ × ℕ × ℕ × ℕ) × ℕ) × ParsedEdge := (z, mcEdgeEntry z.1 z.2)

private noncomputable def mcEdgeKeepRegion :
    VerifiedRegion (fun z : (List ℕ × ℕ × ℕ × ℕ) × ℕ => (z, mcEdgeEntry z.1 z.2)) :=
  (verified_action(mcEdgeKeepFn)).congr (fun _ => rfl)

private noncomputable def mcEdgeKeepTree :
    InvariantProgram mcEdgeKeepRegion.plan.kernel := .infer _

private noncomputable def mcEdgeKeepBound :
    OutputBound (fun z : (List ℕ × ℕ × ℕ × ℕ) × ℕ => (z, mcEdgeEntry z.1 z.2)) :=
  Classical.choice
    (mcEdgeKeepRegion.code.outputBound (ht := mcEdgeKeepRegion.growth)
      mcEdgeKeepRegion.plan.correct)

private noncomputable def mcEdgePlan :
    Algorithm (fun x : List ℕ × ℕ × ℕ × ℕ => (x, (List.range x.2.2.1).map (mcEdgeEntry x))) :=
  OwnedTabulate.plan mcEdgeEntry mcEdgeKeepRegion.plan (fun x => x.2.2.1)

private instance : Growth mcEdgePlan.cost := by
  letI := mcEdgeKeepRegion.growth
  change Growth (fun x : List ℕ × ℕ × ℕ × ℕ =>
    x.2.2.1 + 1 + OwnedTabulate.traverseWork mcEdgeEntry mcEdgeKeepRegion.plan
      (fun x => x.2.2.1) x)
  unfold OwnedTabulate.traverseWork
  infer_instance

private noncomputable def mcEdgeTree : InvariantProgram mcEdgePlan.kernel :=
  OwnedTabulate.tree mcEdgeEntry mcEdgeKeepRegion.plan (fun x => x.2.2.1)
    mcEdgeKeepRegion.code mcEdgeKeepTree mcEdgeKeepBound

private noncomputable def mcEdgeRegion :
    VerifiedRegion (fun x : List ℕ × ℕ × ℕ × ℕ => (x, (List.range x.2.2.1).map (mcEdgeEntry x))) :=
  VerifiedRegion.ofPlan mcEdgePlan (compile_invariant_region(mcEdgeTree))

/-- Entry `idx < 3 * m` of the flattened 3-gate linear `CircuitStore` for `MinCostInput`. -/
def mcRowEntry (x : List ℕ × ℕ × ℕ × ℕ) (idx : ℕ) : Rational.RatRow :=
  let s := x.1
  let n := x.2.1
  let m := x.2.2.1
  let U := x.2.2.2
  let e := idx / 3
  let r := idx - 3 * e
  let cb := 10 + 9 * m + 3 * n + 1 + 3 * e
  let w := s.getD (cb + 1) 0 + s.getD (cb + 2) 0
  if r = 0 then (0, 0, 0, ((0, 0), 0))
  else if r = 1 then (1, 0, 0, ((w, 0), U))
  else (3, 1, 0, ((0, 0), 0))

private def mcRowEntry2 (x : (List ℕ × ℕ × ℕ × ℕ) × ℕ) (i : ℕ) : Rational.RatRow :=
  mcRowEntry x.1 i

private def mcRowKeepFn (z : ((List ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :
    (((List ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) × Rational.RatRow := (z, mcRowEntry2 z.1 z.2)

private noncomputable def mcRowKeepRegion :
    VerifiedRegion (fun z : ((List ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ => (z, mcRowEntry2 z.1 z.2)) :=
  (verified_action(mcRowKeepFn)).congr (fun _ => rfl)

private noncomputable def mcRowKeepTree :
    InvariantProgram mcRowKeepRegion.plan.kernel := .infer _

private noncomputable def mcRowKeepBound :
    OutputBound (fun z : ((List ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ => (z, mcRowEntry2 z.1 z.2)) :=
  Classical.choice
    (mcRowKeepRegion.code.outputBound (ht := mcRowKeepRegion.growth)
      mcRowKeepRegion.plan.correct)

private noncomputable def mcRowPlan :
    Algorithm (fun x : (List ℕ × ℕ × ℕ × ℕ) × ℕ =>
      (x, (List.range x.2).map (mcRowEntry2 x))) :=
  OwnedTabulate.plan mcRowEntry2 mcRowKeepRegion.plan (fun x => x.2)

private instance : Growth mcRowPlan.cost := by
  letI := mcRowKeepRegion.growth
  change Growth (fun x : (List ℕ × ℕ × ℕ × ℕ) × ℕ =>
    x.2 + 1 + OwnedTabulate.traverseWork mcRowEntry2 mcRowKeepRegion.plan
      (fun x => x.2) x)
  unfold OwnedTabulate.traverseWork
  infer_instance

private noncomputable def mcRowTree : InvariantProgram mcRowPlan.kernel :=
  OwnedTabulate.tree mcRowEntry2 mcRowKeepRegion.plan (fun x => x.2)
    mcRowKeepRegion.code mcRowKeepTree mcRowKeepBound

private noncomputable def mcRowRegion :
    VerifiedRegion (fun x : (List ℕ × ℕ × ℕ × ℕ) × ℕ =>
      (x, (List.range x.2).map (mcRowEntry2 x))) :=
  VerifiedRegion.ofPlan mcRowPlan (compile_invariant_region(mcRowTree))

private def mcBlkEntry (_ : ℕ) (i : ℕ) : ℕ := i
private def mcBlkKeepFn (z : ℕ × ℕ) : (ℕ × ℕ) × ℕ := (z, z.2)
private noncomputable def mcBlkKeepRegion :
    VerifiedRegion (fun z : ℕ × ℕ => (z, mcBlkEntry z.1 z.2)) :=
  (verified_action(mcBlkKeepFn)).congr (fun _ => rfl)
private noncomputable def mcBlkKeepTree :
    InvariantProgram mcBlkKeepRegion.plan.kernel := .infer _
private noncomputable def mcBlkKeepBound :
    OutputBound (fun z : ℕ × ℕ => (z, mcBlkEntry z.1 z.2)) :=
  Classical.choice
    (mcBlkKeepRegion.code.outputBound (ht := mcBlkKeepRegion.growth)
      mcBlkKeepRegion.plan.correct)
private noncomputable def mcBlkPlan :
    Algorithm (fun m : ℕ => (m, (List.range m).map (mcBlkEntry m))) :=
  OwnedTabulate.plan mcBlkEntry mcBlkKeepRegion.plan (fun m => m)
private instance : Growth mcBlkPlan.cost := by
  letI := mcBlkKeepRegion.growth
  change Growth (fun m : ℕ =>
    m + 1 + OwnedTabulate.traverseWork mcBlkEntry mcBlkKeepRegion.plan (fun m => m) m)
  unfold OwnedTabulate.traverseWork
  infer_instance
private noncomputable def mcBlkTree : InvariantProgram mcBlkPlan.kernel :=
  OwnedTabulate.tree mcBlkEntry mcBlkKeepRegion.plan (fun m => m)
    mcBlkKeepRegion.code mcBlkKeepTree mcBlkKeepBound
private noncomputable def mcBlkRegion :
    VerifiedRegion (fun m : ℕ => (m, (List.range m).map (mcBlkEntry m))) :=
  VerifiedRegion.ofPlan mcBlkPlan (compile_invariant_region(mcBlkTree))

private def mcDirEntry (_ : ℕ) (e : ℕ) : ℕ × ℕ × ℕ := (e * 3, 3, 2)
private def mcDirKeepFn (z : ℕ × ℕ) : (ℕ × ℕ) × (ℕ × ℕ × ℕ) := (z, mcDirEntry z.1 z.2)
private noncomputable def mcDirKeepRegion :
    VerifiedRegion (fun z : ℕ × ℕ => (z, mcDirEntry z.1 z.2)) :=
  (verified_action(mcDirKeepFn)).congr (fun _ => rfl)
private noncomputable def mcDirKeepTree :
    InvariantProgram mcDirKeepRegion.plan.kernel := .infer _
private noncomputable def mcDirKeepBound :
    OutputBound (fun z : ℕ × ℕ => (z, mcDirEntry z.1 z.2)) :=
  Classical.choice
    (mcDirKeepRegion.code.outputBound (ht := mcDirKeepRegion.growth)
      mcDirKeepRegion.plan.correct)
private noncomputable def mcDirPlan :
    Algorithm (fun m : ℕ => (m, (List.range m).map (mcDirEntry m))) :=
  OwnedTabulate.plan mcDirEntry mcDirKeepRegion.plan (fun m => m)
private instance : Growth mcDirPlan.cost := by
  letI := mcDirKeepRegion.growth
  change Growth (fun m : ℕ =>
    m + 1 + OwnedTabulate.traverseWork mcDirEntry mcDirKeepRegion.plan (fun m => m) m)
  unfold OwnedTabulate.traverseWork
  infer_instance
private noncomputable def mcDirTree : InvariantProgram mcDirPlan.kernel :=
  OwnedTabulate.tree mcDirEntry mcDirKeepRegion.plan (fun m => m)
    mcDirKeepRegion.code mcDirKeepTree mcDirKeepBound
private noncomputable def mcDirRegion :
    VerifiedRegion (fun m : ℕ => (m, (List.range m).map (mcDirEntry m))) :=
  VerifiedRegion.ofPlan mcDirPlan (compile_invariant_region(mcDirTree))

private abbrev McHdr := ℕ × ℕ × ℕ × ℕ × ℕ

/-- Pure front function mapping `(Code.encode x.1.sections, tapeLen)` to
`((edgeCoreInstance 1 _ _ A (minCostToEdge x)).toParsed R, store)`. -/
def minCostFront (inp : List ℕ × ℕ) : ParsedCore × CircuitStore :=
  let s := inp.1
  let n := s.getD 3 0
  let m := s.getD 4 0
  let U := s.getD 5 0
  let eps := s.getD 6 0
  let delta := s.getD 7 0
  let edges := (List.range m).map (mcEdgeEntry (s, n, m, U))
  let dems := demandList (s, n, m)
  let rows := (List.range (3 * m)).map (mcRowEntry (s, n, m, U))
  let blks := (List.range m).map (mcBlkEntry m)
  let dir := (List.range m).map (mcDirEntry m)
  ((((n, m, m, m), (U, eps, delta)), (1, 1), (2 * (2 + n + m + U), 1, 5),
    edges, dems, blks), (3, dir, rows))

private def mcFrontOpen (inp : List ℕ × ℕ) : (List ℕ × ℕ × ℕ × ℕ) × McHdr :=
  let s := inp.1
  let n := s.getD 3 0
  let m := s.getD 4 0
  let U := s.getD 5 0
  let eps := s.getD 6 0
  let delta := s.getD 7 0
  ((s, n, m, U), (n, m, U, eps, delta))

private def mcFrontToDem (z : ((List ℕ × ℕ × ℕ × ℕ) × List ParsedEdge) × McHdr) :
    (List ℕ × ℕ × ℕ) × (List ParsedEdge × McHdr) :=
  ((z.1.1.1, z.2.1, z.2.2.1), (z.1.2, z.2))

private def mcFrontToRows
    (z : ((List ℕ × ℕ × ℕ) × List Parts) × (List ParsedEdge × McHdr)) :
    ((List ℕ × ℕ × ℕ × ℕ) × ℕ) × (List Parts × List ParsedEdge × McHdr) :=
  let h := z.2.2
  (((z.1.1.1, h.1, h.2.1, h.2.2.1), 3 * h.2.1), (z.1.2, z.2.1, h))

private def mcFrontToBlk
    (z : (((List ℕ × ℕ × ℕ × ℕ) × ℕ) × List Rational.RatRow) ×
      (List Parts × List ParsedEdge × McHdr)) :
    ℕ × (List Rational.RatRow × List Parts × List ParsedEdge × McHdr) :=
  (z.2.2.2.2.1, (z.1.2, z.2))

private def mcFrontToDir
    (z : (ℕ × List ℕ) × (List Rational.RatRow × List Parts × List ParsedEdge × McHdr)) :
    ℕ × (List ℕ × List Rational.RatRow × List Parts × List ParsedEdge × McHdr) :=
  (z.1.1, (z.1.2, z.2))

private def mcFrontClose
    (z : (ℕ × List (ℕ × ℕ × ℕ)) ×
      (List ℕ × List Rational.RatRow × List Parts × List ParsedEdge × McHdr)) :
    ParsedCore × CircuitStore :=
  let h := z.2.2.2.2.2
  let n := h.1
  let m := h.2.1
  let U := h.2.2.1
  let eps := h.2.2.2.1
  let delta := h.2.2.2.2
  ((((n, m, m, m), (U, eps, delta)), (1, 1), (2 * (2 + n + m + U), 1, 5),
    z.2.2.2.2.1, z.2.2.2.1, z.2.1),
   (3, z.1.2, z.2.2.1))

/-- Compiled `O(n + m + 1)` front codec for `MinCostInput`. -/
noncomputable def minCostFrontRegion : VerifiedRegion minCostFront :=
  ((((((((((verified_action(mcFrontOpen)).thenDo
    (mcEdgeRegion.first _)).thenDo
    (verified_action(mcFrontToDem))).thenDo
    (demandListRegion.first _)).thenDo
    (verified_action(mcFrontToRows))).thenDo
    (mcRowRegion.first _)).thenDo
    (verified_action(mcFrontToBlk))).thenDo
    (mcBlkRegion.first _)).thenDo
    (verified_action(mcFrontToDir))).thenDo
    (mcDirRegion.first _)).thenDo
    (verified_action(mcFrontClose)) |>.congr (fun _ => rfl)

theorem minCostFrontRegion_cost (inp : List ℕ × ℕ) :
    let n := inp.1.getD 3 0
    let m := inp.1.getD 4 0
    minCostFrontRegion.plan.cost inp =
      6 * m + 4 + (6 * n + 4) + (6 * (3 * m) + 4) + (6 * m + 4) + (6 * m + 4) + 6 := by
  intro n m
  have h1 : mcEdgeRegion.plan.cost (inp.1, n, m, inp.1.getD 5 0) = 6 * m + 4 :=
    ownedTabulate_action_cost (fun x : List ℕ × ℕ × ℕ × ℕ => x.2.2.1)
      mcEdgeEntry mcEdgeKeepRegion.plan (fun _ => rfl) (inp.1, n, m, inp.1.getD 5 0)
  have h2 := demandListRegion_cost (inp.1, n, m)
  have h3 : mcRowRegion.plan.cost ((inp.1, n, m, inp.1.getD 5 0), 3 * m) = 6 * (3 * m) + 4 :=
    ownedTabulate_action_cost (fun x : (List ℕ × ℕ × ℕ × ℕ) × ℕ => x.2)
      mcRowEntry2 mcRowKeepRegion.plan (fun _ => rfl)
      ((inp.1, n, m, inp.1.getD 5 0), 3 * m)
  have h4 : mcBlkRegion.plan.cost m = 6 * m + 4 :=
    ownedTabulate_action_cost (fun m : ℕ => m) mcBlkEntry mcBlkKeepRegion.plan (fun _ => rfl) m
  have h5 : mcDirRegion.plan.cost m = 6 * m + 4 :=
    ownedTabulate_action_cost (fun m : ℕ => m) mcDirEntry mcDirKeepRegion.plan (fun _ => rfl) m
  change ((((((((((1 + mcEdgeRegion.plan.cost _) + 1) + demandListRegion.plan.cost _) + 1) +
    mcRowRegion.plan.cost _) + 1) + mcBlkRegion.plan.cost _) + 1) +
    mcDirRegion.plan.cost _) + 1) = _
  dsimp only [mcFrontOpen, mcFrontToDem, mcFrontToRows, mcFrontToBlk, mcFrontToDir]
  rw [h1, h2, h3, h4, h5]
  dsimp only
  omega

theorem minCostFront_eq (A : ℕ) (x : MinCostInput) (tapeLen : ℕ) :
    minCostFront (Formalgo.Code.encode (Value := ℕ) x.1.sections, tapeLen) =
      ((edgeCoreInstance 1 le_rfl (by decide) A (minCostToEdge x)).toParsed (PublicInput.R x),
       (edgeCoreInstance 1 le_rfl (by decide) A (minCostToEdge x)).store) := by
  let s := Formalgo.Code.encode (Value := ℕ) x.1.sections
  let extra : List (List (List ℕ)) := [List.ofFn fun e : Fin x.1.m => NetData.signed (x.1.cost e)]
  have hsec : x.1.sections = x.1.toNetData.sections ++ extra := rfl
  have hhdr := netHeader_getD x.1.toNetData extra
  rw [← hsec] at hhdr
  have hdem := demandList_eq x.1.toNetData extra
  rw [← hsec] at hdem
  have hedg : (List.range x.1.m).map (mcEdgeEntry (s, x.1.n, x.1.m, x.1.U)) =
      List.ofFn fun e : Fin x.1.m =>
        ((((minCostToEdgeData x.1).tail e).val, ((minCostToEdgeData x.1).head e).val),
         ((((minCostToEdgeData x.1).lower e).toNat, (-(minCostToEdgeData x.1).lower e).toNat),
          (((minCostToEdgeData x.1).upper e).toNat, (-(minCostToEdgeData x.1).upper e).toNat),
          (((minCostToEdgeData x.1).start e).toNat, (-(minCostToEdgeData x.1).start e).toNat)),
         (e.val, x.1.U)) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      have hi : i < x.1.m := by simpa using h1
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      have he := netEdge_getD x.1.toNetData extra ⟨i, hi⟩
      rw [← hsec] at he
      have hc := minCost_cost_getD x.1 ⟨i, hi⟩
      dsimp only [netEnd] at hc
      unfold mcEdgeEntry
      dsimp only [s]
      rw [he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2.1,
        he.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2, hc.2]
      by_cases hneg : x.1.cost ⟨i, hi⟩ < 0
      · have hne : (-x.1.cost ⟨i, hi⟩).toNat ≠ 0 := (signed_neg_iff _).mpr hneg
        rw [if_neg hne]
        simp [minCostToEdgeData, hneg]
      · have heq : (-x.1.cost ⟨i, hi⟩).toNat = 0 := by omega
        rw [if_pos heq]
        simp [minCostToEdgeData, hneg]
  have hrows : (List.range (3 * x.1.m)).map (mcRowEntry (s, x.1.n, x.1.m, x.1.U)) =
      (edgeStore 1 (minCostToEdge x)).2.2 := by
    have hflat : (edgeStore 1 (minCostToEdge x)).2.2 =
        ((List.ofFn fun e : Fin x.1.m =>
          edgeRatRows 1 x.1.U (x.1.cost e).natAbs).flatten) := rfl
    rw [hflat]
    have hlen : ((List.ofFn fun e : Fin x.1.m =>
        edgeRatRows 1 x.1.U (x.1.cost e).natAbs).flatten).length = 3 * x.1.m := by
      rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
      have : ∀ e : Fin x.1.m, (edgeRatRows 1 x.1.U (x.1.cost e).natAbs).length = 3 :=
        fun _ => rfl
      simp only [Function.comp, this, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, Nat.mul_comm]
    apply List.ext_getElem
    · simp [hlen]
    · intro idx h1 h2
      have hidx : idx < 3 * x.1.m := by simpa using h1
      simp only [List.getElem_map, List.getElem_range]
      let e : ℕ := idx / 3
      let r : ℕ := idx - 3 * e
      have he_lt : e < x.1.m := by omega
      have hr_lt : r < 3 := by omega
      have hidx_eq : idx = e * 3 + r := by omega
      have hgetFlat : ∀ {k : ℕ} (f : Fin k → List Rational.RatRow) (stride : ℕ)
          (hf : ∀ i, (f i).length = stride) (e0 : Fin k) (r0 : ℕ) (hr : r0 < stride)
          (hbound : e0.val * stride + r0 < (List.ofFn f).flatten.length),
          (List.ofFn f).flatten[e0.val * stride + r0]'hbound =
            (f e0)[r0]'(by rw [hf e0]; exact hr) := by
        intro k f stride hf e0 r0 hr hbound
        induction k with
        | zero => exact Fin.elim0 e0
        | succ k ih =>
          simp only [List.ofFn_succ, List.flatten_cons] at hbound ⊢
          cases e0 using Fin.cases with
          | zero =>
            simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add] at hbound ⊢
            rw [List.getElem_append_left (by rw [hf 0]; exact hr)]
          | succ e' =>
            simp only [Fin.val_succ, Nat.add_mul, Nat.one_mul] at hbound ⊢
            have hge : (f 0).length ≤ e'.val * stride + stride + r0 := by rw [hf 0]; omega
            rw [List.getElem_append_right hge]
            have hsub : e'.val * stride + stride + r0 - (f 0).length = e'.val * stride + r0 := by
              rw [hf 0]; omega
            simp only [hsub]
            exact ih (fun i => f i.succ) (fun i => hf i.succ) e' _
      have hlenE : (edgeRatRows 1 x.1.U (x.1.cost ⟨e, he_lt⟩).natAbs).length = 3 := rfl
      have hget : ((List.ofFn fun e0 : Fin x.1.m =>
          edgeRatRows 1 x.1.U (x.1.cost e0).natAbs).flatten)[idx]'h2 =
          (edgeRatRows 1 x.1.U (x.1.cost ⟨e, he_lt⟩).natAbs)[r]'(by rw [hlenE]; exact hr_lt) := by
        have hfl := hgetFlat (fun e0 : Fin x.1.m => edgeRatRows 1 x.1.U (x.1.cost e0).natAbs) 3
          (fun _ => rfl) ⟨e, he_lt⟩ r hr_lt (by rw [← hidx_eq]; exact h2)
        convert hfl using 2
      rw [hget]
      have hc := minCost_cost_getD x.1 ⟨e, he_lt⟩
      dsimp only [netEnd] at hc
      unfold mcRowEntry
      dsimp only [s]
      change (if r = 0 then _ else if r = 1 then _ else _) = _
      rw [hc.1, hc.2, signed_abs_eq]
      match r, hr_lt with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
  have hblks : (List.range x.1.m).map (mcBlkEntry x.1.m) =
      List.ofFn fun j : Fin x.1.m => j.val := by
    apply List.ext_getElem <;> simp [mcBlkEntry]
  have hdir : (List.range x.1.m).map (mcDirEntry x.1.m) =
      (edgeStore 1 (minCostToEdge x)).2.1 := by
    apply List.ext_getElem
    · simp [edgeStore, minCostToEdge, minCostToEdgeData]
    · intro i h1 h2
      simp [mcDirEntry, edgeStore]
  have harty :
      blockArity (id : Fin (minCostToEdgeData x.1).m → Fin (minCostToEdgeData x.1).m) = 1 :=
    blockArity_id (minCostToEdgeData x.1).m
  unfold minCostFront edgeCoreInstance CoreInstance.toParsed CoreInstance.arity
  dsimp only [s, id, minCostToEdge] at hedg hrows hdir ⊢
  rw [hhdr.1, hhdr.2.1, hhdr.2.2.1, hhdr.2.2.2.1, hhdr.2.2.2.2,
    hedg, hdem, hrows, hblks, hdir, harty]
  rfl

/-- `CoreProvider MinCostInput CircuitStore` whose `core x` is the edge-reversed
`edgeCoreInstance 1 _ _ A (minCostToEdge x)`. -/
theorem minCostProvider_exists :
    ∃ (A : ℕ) (P : CoreProvider MinCostInput CircuitStore),
      ∀ x : MinCostInput,
        P.core x = edgeCoreInstance 1 le_rfl (by decide) A (minCostToEdge x) := by
  obtain ⟨A, Pe, hPe⟩ := edgeProvider_of_region 1 le_rfl (by decide) edgeFront1Region
    (fun inp => by change 1 + edgeFrontWithPRegion.plan.cost (1, inp) ≤ _; omega)
  let C_front : ℕ := max Pe.C_front 100
  let d_front : ℕ := max Pe.d_front 2
  have hsz_basic : ∀ x : MinCostInput, x.1.n + x.1.m + 1 ≤ PublicInput.size x := by
    intro x
    change _ ≤ solverSize x.1.n x.1.m x.1.m 1 1 1 x.1.U x.1.eps
    unfold solverSize
    have h1 : x.1.m * 1 ^ 2 * (1 ^ 2 + 1) = 2 * x.1.m := by ring
    have hsq : 1 ≤ 1 * (Nat.sqrt (x.1.U / x.1.eps) + 1) := by omega
    rw [h1, Nat.mul_assoc]
    have := Nat.le_mul_of_pos_right (x.1.n + 2 * x.1.m + x.1.m * (1 + 1) + 1) hsq
    omega
  refine ⟨A, {
    evaluator := Pe.evaluator
    copyStore := Pe.copyStore
    measureStore := Pe.measureStore
    front := minCostFront
    frontRegion := minCostFrontRegion
    core := fun x => Pe.core (minCostToEdge x)
    C_front := C_front
    d_front := d_front
    C_eval := Pe.C_eval
    d_eval := Pe.d_eval
    C_κ := Pe.C_κ
    C_W₀ := Pe.C_W₀
    C_H := Pe.C_H
    d_H := Pe.d_H
    C_size := Pe.C_size
    minTape := fun _ => 0
    minTape_le := fun _ => Nat.zero_le _
    front_eq := fun x tapeLen _ => by
      rw [hPe]
      exact minCostFront_eq A x tapeLen
    front_cost := fun x tapeLen => by
      let extra : List (List (List ℕ)) :=
        [List.ofFn fun e : Fin x.1.m => NetData.signed (x.1.cost e)]
      have hsec : x.1.sections = x.1.toNetData.sections ++ extra := rfl
      have hhdr := netHeader_getD x.1.toNetData extra
      rw [← hsec] at hhdr
      have hc := minCostFrontRegion_cost (Formalgo.Code.encode (Value := ℕ) x.1.sections, tapeLen)
      dsimp only at hc
      rw [hhdr.1, hhdr.2.1] at hc
      have hsz := hsz_basic x
      have hlog : 1 ≤ (logScale x) ^ d_front := Nat.one_le_pow _ _ (by unfold logScale; omega)
      have hCf : 42 ≤ C_front := by unfold C_front; omega
      have hlin : minCostFrontRegion.plan.cost
          (Formalgo.Code.encode (Value := ℕ) x.1.sections, tapeLen) ≤
          42 * (x.1.n + x.1.m + 1) := by omega
      calc minCostFrontRegion.plan.cost _
          ≤ 42 * (x.1.n + x.1.m + 1) := hlin
        _ ≤ C_front * (PublicInput.size x + 1) := Nat.mul_le_mul hCf (by omega)
        _ ≤ C_front * (PublicInput.size x + 1) * (logScale x) ^ d_front :=
          Nat.le_mul_of_pos_right _ (by omega)
    implements := fun x => Pe.implements (minCostToEdge x)
    copyStore_cost := fun x => by
      have h := Pe.copyStore_cost (minCostToEdge x)
      have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
      calc Pe.copyStore.plan.cost (Pe.core (minCostToEdge x)).store
          ≤ Pe.C_front * (PublicInput.size x + 1) * (logScale x) ^ Pe.d_front := h
        _ ≤ C_front * (PublicInput.size x + 1) * (logScale x) ^ d_front :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (le_max_left _ _))
            (Nat.pow_le_pow_right hlog1 (le_max_left _ _))
    measureStore_cost := fun x => by
      have h := Pe.measureStore_cost (minCostToEdge x)
      have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
      calc Pe.measureStore.plan.cost (Pe.core (minCostToEdge x)).store
          ≤ Pe.C_front * (PublicInput.size x + 1) * (logScale x) ^ Pe.d_front := h
        _ ≤ C_front * (PublicInput.size x + 1) * (logScale x) ^ d_front :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (le_max_left _ _))
            (Nat.pow_le_pow_right hlog1 (le_max_left _ _))
    store_metric := fun x => by
      have h := Pe.store_metric (minCostToEdge x)
      exact h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
    queryWork_le := fun x W b => Pe.queryWork_le (minCostToEdge x) W b
    kappa_le := fun x => Pe.kappa_le (minCostToEdge x)
    W₀_le := fun x => Pe.W₀_le (minCostToEdge x)
    H_le := fun x W b => Pe.H_le (minCostToEdge x) W b
    R_two := fun x => Pe.R_two (minCostToEdge x)
    R_dims := fun x => Pe.R_dims (minCostToEdge x)
    R_curv := fun x => Pe.R_curv (minCostToEdge x)
    size_dom := fun x => Pe.size_dom (minCostToEdge x)
    size_le_R := fun x => Pe.size_le_R (minCostToEdge x)
    encode_len := fun x => by
      change (Formalgo.Code.encode (Value := ℕ) x.1.sections).length ≤ _
      rw [minCost_sections_length]
      have hsz := hsz_basic x
      have hlog : 1 ≤ (logScale x) ^ d_front := Nat.one_le_pow _ _ (by unfold logScale; omega)
      have hCf : 12 ≤ C_front := by unfold C_front; omega
      calc 11 + 12 * x.1.m + 3 * x.1.n
          ≤ 12 * (x.1.n + x.1.m + 1) := by omega
        _ ≤ C_front * (PublicInput.size x + 1) := Nat.mul_le_mul hCf (by omega)
        _ ≤ C_front * (PublicInput.size x + 1) * (logScale x) ^ d_front :=
          Nat.le_mul_of_pos_right _ (by omega)
    encode_metric := fun x => by
      let R := PublicInput.R x
      have hR : R = 2 * (2 + x.1.n + x.1.m + x.1.U) := rfl
      let S := R + PublicInput.size x + 2
      have hS_ge : 6 ≤ S := by dsimp only [S]; omega
      let cap := 20 * S ^ 2
      have h8 : 8 ≤ cap := by dsimp only [cap]; nlinarith
      have hn : x.1.n ≤ cap := by
        have : x.1.n ≤ S := by dsimp only [S]; omega
        dsimp only [cap]; nlinarith
      have hm : x.1.m ≤ cap := by
        have : x.1.m ≤ S := by dsimp only [S]; omega
        dsimp only [cap]; nlinarith
      have hU2 : x.1.U ^ 2 ≤ cap := by
        have hUS : x.1.U ≤ S := by dsimp only [S]; omega
        have hsq : x.1.U ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left hUS 2
        dsimp only [cap]; omega
      have hnet := netSections_fits x.1.toNetData x.2.net cap h8 hn hm hU2
      have hlen : (Formalgo.Code.encode (Value := ℕ) x.1.sections).length ≤ cap := by
        rw [minCost_sections_length]
        have hsum : 11 + 12 * x.1.m + 3 * x.1.n ≤ 15 * S := by dsimp only [S]; omega
        dsimp only [cap]; nlinarith
      have hfits : WordMetric.Fits cap x.1.sections := by
        refine WordMetric.list (by unfold MinCostData.sections NetData.sections; simp; omega) ?_
        intro sec hsec
        unfold MinCostData.sections at hsec
        rw [List.mem_append, List.mem_singleton] at hsec
        rcases hsec with hsec | rfl
        · exact hnet sec hsec
        · refine WordMetric.list (by simp only [List.length_ofFn]; exact hm) fun r hr => ?_
          rw [List.mem_ofFn] at hr
          obtain ⟨e, rfl⟩ := hr
          refine WordMetric.list
            (by simp only [NetData.signed, List.length_cons, List.length_nil]; omega) fun w hw => ?_
          have hsm : (x.1.cost e).natAbs ≤ x.1.U ^ 2 := x.2.cost_small e
          simp only [NetData.signed, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · exact WordMetric.nat (by omega)
          · exact WordMetric.nat (by omega)
      have hmet := WordMetric.metric_le hfits hlen
      have hCf : 20 ≤ C_front := by unfold C_front; omega
      have hpow : S ^ 2 ≤ S ^ d_front := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
      exact hmet.trans (Nat.mul_le_mul hCf hpow)
  }, fun x => congrFun hPe (minCostToEdge x)⟩

end BlockFlow.Word.Applications.Direct
