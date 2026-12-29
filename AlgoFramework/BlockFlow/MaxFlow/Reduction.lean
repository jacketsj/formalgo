import BlockFlow.MaxFlow.Problem
import BlockFlow.Core.Problem

/-!
# Max flow as a block-convex decision instance (task F1)

For a target value `F`, the reduced instance keeps the original edges (cost 0, bounds
`[0, u_e]`) and adds auxiliary edges of cost 1 and large capacity `Ubig`: `s → v` and `v → t`
for every vertex `v` (the `2n` edges `k < 2n`), then `s → t` and `t → s`. Demands are `−F`
at `s` and `F` at `t`. Every edge is its own group and block, with coefficient 1. A block's
cost is its load for auxiliary edges and 0 for original edges.

* `start` is an explicit strictly feasible starting flow (paper Thm 1.1's input).
* `OPT = 0` iff a flow of value `F` exists (soundness of the decision).
* An integral feasible point of cost `< 1` restricts to a flow of value `F` (used after
  binary rounding, which never increases cost).

Original capacities must be positive (zero-capacity edges are removed in F4).

Frozen (manager-written, PLAN D10).
-/

namespace BlockFlow.MaxFlow

open BlockFlow Finset

namespace Input

variable (P : Input)

/-- Tail of auxiliary edge `k`. -/
def auxTail (k : Fin (2 * P.n + 2)) : Fin P.n :=
  if k.val < P.n then P.s
  else if h : k.val < 2 * P.n then ⟨k.val - P.n, by omega⟩
  else if k.val = 2 * P.n then P.s else P.t

/-- Head of auxiliary edge `k`. -/
def auxHead (k : Fin (2 * P.n + 2)) : Fin P.n :=
  if h : k.val < P.n then ⟨k.val, h⟩
  else if k.val < 2 * P.n then P.t
  else if k.val = 2 * P.n then P.t else P.s

/-- The reduced graph: original edges, then auxiliary edges. -/
def redGraph : Digraph P.n (P.m + (2 * P.n + 2)) where
  tail := Fin.addCases P.G.tail P.auxTail
  head := Fin.addCases P.G.head P.auxHead

/-- Total capacity `Σ u_e`. -/
def capSum : ℕ := ∑ e, P.cap e

/-- The auxiliary capacity, large enough for the starting flow. -/
def Ubig (F : ℕ) : ℕ := 2 * (F + (P.n + 2) * (P.capSum + 2))

/-- Demands: `F` at `t`, `−F` at `s`, `0` elsewhere. -/
noncomputable def demandOf (F : ℕ) (v : Fin P.n) : ℝ :=
  if v = P.t then F else if v = P.s then -(F : ℝ) else 0

/-- Edge costs: auxiliary block `B` costs its load, original blocks cost nothing. -/
noncomputable def redCost (B : Fin (P.m + (2 * P.n + 2))) (z : Fin (P.m + (2 * P.n + 2)) → ℝ) :
    ℝ :=
  if P.m ≤ B.val then z B else 0

-- Sketch for the proof fields: lower_lt_upper: original `0 < cap e` (hcap), auxiliary
-- `0 < Ubig`. coeff_pos: 1 > 0. group_nonempty: group = id. cost_local: `redCost B` reads
-- only `z B`. cost_nonneg / convexity / continuity: `redCost B` is linear (a coordinate
-- projection or 0): `ConvexOn` of a linear map (`LinearMap.convexOn`/`convexOn_const`),
-- `continuous_apply`.
/-- The reduced block-convex instance for target value `F`. -/
noncomputable def reduced (F : ℕ) (hcap : ∀ e, 0 < P.cap e) : BlockInstance where
  n := P.n
  m := P.m + (2 * P.n + 2)
  J := P.m + (2 * P.n + 2)
  K := P.m + (2 * P.n + 2)
  G := P.redGraph
  lower := fun _ => 0
  upper := Fin.addCases (fun e => (P.cap e : ℝ)) (fun _ => (P.Ubig F : ℝ))
  demand := P.demandOf F
  group := id
  coeff := fun _ => 1
  block := id
  cost := P.redCost
  lower_lt_upper := by
    intro e
    refine Fin.addCases (motive := fun e =>
      (0 : ℝ) < Fin.addCases (fun e => (P.cap e : ℝ)) (fun _ => (P.Ubig F : ℝ)) e) ?_ ?_ e
    · intro i
      simp only [Fin.addCases_left]
      exact_mod_cast hcap i
    · intro k
      simp only [Fin.addCases_right]
      have hpos : 0 < P.Ubig F := by
        unfold Ubig
        positivity
      exact_mod_cast hpos
  coeff_pos := by intro _; norm_num
  group_nonempty := fun j => ⟨j, rfl⟩
  cost_local := by
    intro B x y h
    unfold redCost
    by_cases hB : P.m ≤ B.val
    · simp only [hB, if_true]
      exact h B rfl
    · simp [hB]
  cost_nonneg := by
    intro B x hx
    unfold redCost
    by_cases hB : P.m ≤ B.val
    · simp only [hB, if_true]
      exact hx B
    · simp [hB]
  cost_convex := by
    intro B
    have hconv : Convex ℝ (Nonneg (P.m + (2 * P.n + 2))) := by
      intro x hx y hy a b ha hb hab
      intro j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j))
    unfold redCost
    by_cases hB : P.m ≤ B.val
    · simp only [hB, if_true]
      simpa using (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (P.m + (2 * P.n + 2)) => ℝ) B).convexOn hconv
    · simp only [hB, if_false]
      exact convexOn_const 0 hconv
  cost_continuous := by
    intro B
    unfold redCost
    by_cases hB : P.m ≤ B.val
    · simp only [hB, if_true]
      simpa using (continuous_apply B :
        Continuous fun z : Fin (P.m + (2 * P.n + 2)) → ℝ => z B).continuousOn
    · simp only [hB, if_false]
      exact continuousOn_const

/-- Original inflow at half capacity. -/
noncomputable def imb (v : Fin P.n) : ℝ := P.G.inflow (fun e => (P.cap e : ℝ) / 2) v

/-- Starting flow on `s → v` (`k = v < n`). -/
noncomputable def inVal (v : Fin P.n) : ℝ :=
  if v = P.s ∨ v = P.t then 1 else max (-P.imb v) 0 + 1

/-- Starting flow on `v → t` (`k = n + v`). -/
noncomputable def outVal (v : Fin P.n) : ℝ :=
  if v = P.s ∨ v = P.t then 1 else max (P.imb v) 0 + 1

/-- Inflow at `t` before the bypass pair. -/
noncomputable def preT : ℝ :=
  P.imb P.t + (∑ v with v ≠ P.t, P.outVal v) + 1

/-- The explicit strictly feasible starting flow. -/
noncomputable def start (F : ℕ) : Fin (P.m + (2 * P.n + 2)) → ℝ :=
  Fin.addCases (fun e => (P.cap e : ℝ) / 2) fun k =>
    if h : k.val < P.n then P.inVal ⟨k.val, h⟩
    else if h' : k.val < 2 * P.n then P.outVal ⟨k.val - P.n, by omega⟩
    else if k.val = 2 * P.n then max ((F : ℝ) - P.preT) 0 + 1
    else max (P.preT - F) 0 + 1

variable (P : Input)

def auxInflow (P : Input) (g : Fin (2 * P.n + 2) → ℝ) (v : Fin P.n) : ℝ :=
  ∑ k : Fin (2 * P.n + 2),
    ((if P.auxHead k = v then g k else 0) - (if P.auxTail k = v then g k else 0))

lemma aux_head_A (i : Fin P.n) (h : i.val < 2 * P.n + 2) :
    P.auxHead ⟨i.val, h⟩ = i := by
  unfold auxHead
  simp [i.isLt]

lemma aux_tail_A (i : Fin P.n) (h : i.val < 2 * P.n + 2) :
    P.auxTail ⟨i.val, h⟩ = P.s := by
  unfold auxTail
  simp [i.isLt]

lemma aux_tail_B (i : Fin P.n) (h : P.n + i.val < 2 * P.n + 2) :
    P.auxTail ⟨P.n + i.val, h⟩ = i := by
  unfold auxTail
  have h1 : ¬ (P.n + i.val < P.n) := by omega
  have h2 : P.n + i.val < 2 * P.n := by omega
  simp [h1, h2]

lemma aux_head_B (i : Fin P.n) (h : P.n + i.val < 2 * P.n + 2) :
    P.auxHead ⟨P.n + i.val, h⟩ = P.t := by
  unfold auxHead
  have h1 : ¬ (P.n + i.val < P.n) := by omega
  have h2 : P.n + i.val < 2 * P.n := by omega
  simp [h1, h2]

lemma aux_tail_C0 (h : 2 * P.n < 2 * P.n + 2) :
    P.auxTail ⟨2 * P.n, h⟩ = P.s := by
  unfold auxTail
  have h1 : ¬ (2 * P.n < P.n) := by omega
  simp [h1]

lemma aux_head_C0 (h : 2 * P.n < 2 * P.n + 2) :
    P.auxHead ⟨2 * P.n, h⟩ = P.t := by
  unfold auxHead
  have h1 : ¬ (2 * P.n < P.n) := by omega
  simp [h1]

lemma aux_tail_C1 (h : 2 * P.n + 1 < 2 * P.n + 2) :
    P.auxTail ⟨2 * P.n + 1, h⟩ = P.t := by
  unfold auxTail
  have h1 : ¬ (2 * P.n + 1 < P.n) := by omega
  have h2 : ¬ (2 * P.n + 1 < 2 * P.n) := by omega
  simp [h1, h2]

lemma aux_head_C1 (h : 2 * P.n + 1 < 2 * P.n + 2) :
    P.auxHead ⟨2 * P.n + 1, h⟩ = P.s := by
  unfold auxHead
  have h1 : ¬ (2 * P.n + 1 < P.n) := by omega
  have h2 : ¬ (2 * P.n + 1 < 2 * P.n) := by omega
  simp [h1, h2]

lemma test_split (g : Fin (2 * P.n + 2) → ℝ) (v : Fin P.n) :
    P.auxInflow g v =
      (∑ i : Fin P.n, ((if i = v then g ⟨i.val, by omega⟩ else 0) -
        (if P.s = v then g ⟨i.val, by omega⟩ else 0))) +
      (∑ i : Fin P.n, ((if P.t = v then g ⟨P.n + i.val, by omega⟩ else 0) -
        (if i = v then g ⟨P.n + i.val, by omega⟩ else 0))) +
      ((if P.t = v then g ⟨2 * P.n, by omega⟩ else 0) -
        (if P.s = v then g ⟨2 * P.n, by omega⟩ else 0)) +
      ((if P.s = v then g ⟨2 * P.n + 1, by omega⟩ else 0) -
        (if P.t = v then g ⟨2 * P.n + 1, by omega⟩ else 0)) := by
  unfold auxInflow
  let e : Fin (P.n + (P.n + 2)) ≃ Fin (2 * P.n + 2) := finCongr (by omega)
  rw [← Equiv.sum_comp e]
  have hA : ∀ i : Fin P.n, e (Fin.castAdd (P.n + 2) i) = ⟨i.val, by omega⟩ := by
    intro i; apply Fin.ext; simp [e, finCongr_apply]
  have hB : ∀ i : Fin P.n, e (Fin.natAdd P.n (Fin.castAdd 2 i)) = ⟨P.n + i.val, by omega⟩ := by
    intro i; apply Fin.ext; simp [e, finCongr_apply]
  have hC0 : e (Fin.natAdd P.n (Fin.natAdd P.n (0 : Fin 2))) = ⟨2 * P.n, by omega⟩ := by
    apply Fin.ext; simp [e, finCongr_apply]; omega
  have hC1 : e (Fin.natAdd P.n (Fin.natAdd P.n (1 : Fin 2))) = ⟨2 * P.n + 1, by omega⟩ := by
    apply Fin.ext; simp [e, finCongr_apply]; omega
  rw [Fin.sum_univ_add]
  conv_lhs => arg 2; rw [Fin.sum_univ_add]
  simp only [hA, hB, hC0, hC1, Fin.sum_univ_two]
  simp only [aux_head_A, aux_tail_A, aux_head_B, aux_tail_B,
    aux_head_C0, aux_tail_C0, aux_head_C1, aux_tail_C1]
  ring


noncomputable def auxStart (P : Input) (F : ℕ) (k : Fin (2 * P.n + 2)) : ℝ :=
  if h : k.val < P.n then P.inVal ⟨k.val, h⟩
  else if h' : k.val < 2 * P.n then P.outVal ⟨k.val - P.n, by omega⟩
  else if k.val = 2 * P.n then max ((F : ℝ) - P.preT) 0 + 1
  else max (P.preT - F) 0 + 1

lemma start_eq_addCases (F : ℕ) :
    P.start F = Fin.addCases (fun e => (P.cap e : ℝ) / 2) (P.auxStart F) := rfl

lemma auxStart_A (F : ℕ) (i : Fin P.n) (h : i.val < 2 * P.n + 2) :
    P.auxStart F ⟨i.val, h⟩ = P.inVal i := by
  unfold auxStart
  simp [i.isLt]

lemma auxStart_B (F : ℕ) (i : Fin P.n) (h : P.n + i.val < 2 * P.n + 2) :
    P.auxStart F ⟨P.n + i.val, h⟩ = P.outVal i := by
  unfold auxStart
  have h1 : ¬ (P.n + i.val < P.n) := by omega
  have h2 : P.n + i.val < 2 * P.n := by omega
  simp [h1, h2]

lemma auxStart_C0 (F : ℕ) (h : 2 * P.n < 2 * P.n + 2) :
    P.auxStart F ⟨2 * P.n, h⟩ = max ((F : ℝ) - P.preT) 0 + 1 := by
  unfold auxStart
  have h1 : ¬ (2 * P.n < P.n) := by omega
  simp [h1]

lemma auxStart_C1 (F : ℕ) (h : 2 * P.n + 1 < 2 * P.n + 2) :
    P.auxStart F ⟨2 * P.n + 1, h⟩ = max (P.preT - F) 0 + 1 := by
  unfold auxStart
  have h1 : ¬ (2 * P.n + 1 < P.n) := by omega
  have h2 : ¬ (2 * P.n + 1 < 2 * P.n) := by omega
  simp [h1, h2]

lemma test_inflow_start (F : ℕ) (v : Fin P.n) :
    P.redGraph.inflow (P.start F) v = P.imb v + P.auxInflow (P.auxStart F) v := by
  unfold Digraph.inflow auxInflow imb
  rw [start_eq_addCases]
  rw [Fin.sum_univ_add]
  congr 1
  · -- original part
    apply Finset.sum_congr rfl
    intro e _
    simp [redGraph, auxTail, auxHead] -- ?
  · apply Finset.sum_congr rfl
    intro k _
    simp [redGraph]


lemma max_sub_max_self (a b : ℝ) : max (a - b) 0 - max (b - a) 0 = a - b := by
  rcases le_total (a - b) 0 with h | h
  · have hba : 0 ≤ b - a := by linarith
    rw [max_eq_right h, max_eq_left hba]
    ring
  · have hba : b - a ≤ 0 := by linarith
    rw [max_eq_left h, max_eq_right hba]
    ring

lemma add_max_neg_sub_max (x : ℝ) : x + max (-x) 0 - max x 0 = 0 := by
  rcases le_total 0 x with hx | hx
  · have hneg : max (-x) 0 = 0 := max_eq_right (by linarith)
    have hpos : max x 0 = x := max_eq_left hx
    rw [hneg, hpos]; ring
  · have hneg : max (-x) 0 = -x := max_eq_left (by linarith)
    have hpos : max x 0 = 0 := max_eq_right hx
    rw [hneg, hpos]; ring

lemma auxInflow_nonterminal (g : Fin (2 * P.n + 2) → ℝ) (v : Fin P.n)
    (hvs : v ≠ P.s) (hvt : v ≠ P.t) :
    P.auxInflow g v = g ⟨v.val, by omega⟩ - g ⟨P.n + v.val, by omega⟩ := by
  rw [test_split]
  have hsv : ¬ P.s = v := fun h => hvs h.symm
  have htv : ¬ P.t = v := fun h => hvt h.symm
  simp [hsv, htv, Finset.sum_ite_eq']
  ring

lemma auxInflow_t (g : Fin (2 * P.n + 2) → ℝ) :
    P.auxInflow g P.t =
      g ⟨P.t.val, by omega⟩ +
      (∑ i : Fin P.n, g ⟨P.n + i.val, by omega⟩) -
      g ⟨P.n + P.t.val, by omega⟩ +
      g ⟨2 * P.n, by omega⟩ - g ⟨2 * P.n + 1, by omega⟩ := by
  rw [test_split]
  have hst : ¬ P.s = P.t := P.s_ne_t
  simp [hst, Finset.sum_sub_distrib]
  ring

lemma inflow_start_nonterminal (F : ℕ) (v : Fin P.n)
    (hvs : v ≠ P.s) (hvt : v ≠ P.t) :
    P.redGraph.inflow (P.start F) v =
      P.imb v + (max (-P.imb v) 0 + 1) - (max (P.imb v) 0 + 1) := by
  rw [test_inflow_start, auxInflow_nonterminal P (P.auxStart F) v hvs hvt]
  simp only [auxStart_A, auxStart_B]
  unfold inVal outVal
  have hs : ¬ v = P.s := hvs
  have ht : ¬ v = P.t := hvt
  simp [hs, ht]
  ring

lemma inflow_start_nonterminal_zero (F : ℕ) (v : Fin P.n)
    (hvs : v ≠ P.s) (hvt : v ≠ P.t) :
    P.redGraph.inflow (P.start F) v = 0 := by
  rw [inflow_start_nonterminal P F v hvs hvt]
  have := add_max_neg_sub_max (P.imb v)
  linarith

lemma sum_ne_outVal (P : Input) :
    (∑ v : Fin P.n, P.outVal v) =
      P.outVal P.t + ∑ v with v ≠ P.t, P.outVal v := by
  rw [← Finset.add_sum_erase Finset.univ P.outVal (Finset.mem_univ P.t)]
  congr 1
  rw [Finset.filter_ne']

lemma inflow_start_t (F : ℕ) :
    P.redGraph.inflow (P.start F) P.t = (F : ℝ) := by
  rw [test_inflow_start, auxInflow_t P (P.auxStart F)]
  simp only [auxStart_A, auxStart_B, auxStart_C0, auxStart_C1]
  have hsum := sum_ne_outVal P
  have hin_t : P.inVal P.t = 1 := by unfold inVal; simp
  have hout_t : P.outVal P.t = 1 := by unfold outVal; simp
  have hmax : max ((F : ℝ) - P.preT) 0 - max (P.preT - F) 0 = (F : ℝ) - P.preT :=
    max_sub_max_self (F : ℝ) P.preT
  rw [hin_t, hout_t]
  rw [hsum]
  unfold preT at *
  linarith

lemma capSum_nonneg : 0 ≤ (P.capSum : ℝ) := by
  unfold capSum
  positivity

lemma abs_imb_le (v : Fin P.n) : |P.imb v| ≤ (P.capSum : ℝ) / 2 := by
  unfold imb Digraph.inflow capSum
  calc |∑ e, ((if P.G.head e = v then (P.cap e : ℝ) / 2 else 0) -
        (if P.G.tail e = v then (P.cap e : ℝ) / 2 else 0))|
      ≤ ∑ e, |((if P.G.head e = v then (P.cap e : ℝ) / 2 else 0) -
        (if P.G.tail e = v then (P.cap e : ℝ) / 2 else 0))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e, (P.cap e : ℝ) / 2 := by
        apply Finset.sum_le_sum
        intro e _
        have hc : (0 : ℝ) ≤ (P.cap e : ℝ) / 2 := by positivity
        by_cases hh : P.G.head e = v <;> by_cases ht : P.G.tail e = v <;>
          simp [hh, ht, abs_of_nonneg hc] <;> linarith
    _ = (∑ e, (P.cap e : ℝ)) / 2 := by rw [Finset.sum_div]
    _ = ((∑ e, P.cap e : ℕ) : ℝ) / 2 := by push_cast; rfl

lemma inVal_pos (v : Fin P.n) : 0 < P.inVal v := by
  unfold inVal
  split_ifs with h
  · norm_num
  · have : (0 : ℝ) ≤ max (-P.imb v) 0 := le_max_right _ _
    linarith

lemma outVal_pos (v : Fin P.n) : 0 < P.outVal v := by
  unfold outVal
  split_ifs with h
  · norm_num
  · have : (0 : ℝ) ≤ max (P.imb v) 0 := le_max_right _ _
    linarith

lemma inVal_le (v : Fin P.n) : P.inVal v ≤ (P.capSum : ℝ) / 2 + 1 := by
  unfold inVal
  by_cases hv : v = P.s ∨ v = P.t
  · simp [hv]
    have := capSum_nonneg P
    linarith
  · simp [hv]
    have h1 := abs_imb_le P v
    have h2 : -P.imb v ≤ |P.imb v| := neg_le_abs (P.imb v)
    have h3 : (0 : ℝ) ≤ |P.imb v| := abs_nonneg (P.imb v)
    have hC : (0 : ℝ) ≤ (P.capSum : ℝ) / 2 + 1 := by
      have := capSum_nonneg P; linarith
    constructor
    · linarith
    · linarith

lemma outVal_le (v : Fin P.n) : P.outVal v ≤ (P.capSum : ℝ) / 2 + 1 := by
  unfold outVal
  by_cases hv : v = P.s ∨ v = P.t
  · simp [hv]
    have := capSum_nonneg P
    linarith
  · simp [hv]
    have h1 := abs_imb_le P v
    have h2 : P.imb v ≤ |P.imb v| := le_abs_self (P.imb v)
    have h3 : (0 : ℝ) ≤ |P.imb v| := abs_nonneg (P.imb v)
    have hC : (0 : ℝ) ≤ (P.capSum : ℝ) / 2 + 1 := by
      have := capSum_nonneg P; linarith
    constructor
    · linarith
    · linarith

lemma preT_le : P.preT ≤ (P.n + 1) * ((P.capSum : ℝ) / 2 + 1) + 1 := by
  unfold preT
  have hsum : (∑ v with v ≠ P.t, P.outVal v) ≤ ∑ v : Fin P.n, P.outVal v := by
    apply Finset.sum_le_univ_sum_of_nonneg
    intro v
    exact le_of_lt (outVal_pos P v)
  have hsum2 : (∑ v : Fin P.n, P.outVal v) ≤
      ∑ v : Fin P.n, ((P.capSum : ℝ) / 2 + 1) := by
    apply Finset.sum_le_sum
    intro v _
    exact outVal_le P v
  have hsum3 : (∑ v : Fin P.n, ((P.capSum : ℝ) / 2 + 1)) =
      (P.n : ℝ) * ((P.capSum : ℝ) / 2 + 1) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    simp [Fintype.card_fin]
  have himb : P.imb P.t ≤ (P.capSum : ℝ) / 2 := by
    have := abs_imb_le P P.t
    have := le_abs_self (P.imb P.t)
    linarith
  have hC : (0 : ℝ) ≤ (P.capSum : ℝ) / 2 + 1 := by
    have := capSum_nonneg P; linarith
  have hn : (0 : ℝ) ≤ P.n := by positivity
  nlinarith

lemma preT_abs_le : |P.preT| ≤ (P.n + 1) * ((P.capSum : ℝ) / 2 + 1) + 1 := by
  apply abs_le.mpr
  constructor
  · -- -preT <= B
    unfold preT
    have hsum : (∑ v with v ≠ P.t, P.outVal v) ≤ ∑ v : Fin P.n, P.outVal v := by
      apply Finset.sum_le_univ_sum_of_nonneg
      intro v
      exact le_of_lt (outVal_pos P v)
    have hsum2 : (∑ v : Fin P.n, P.outVal v) ≤
        ∑ v : Fin P.n, ((P.capSum : ℝ) / 2 + 1) := by
      apply Finset.sum_le_sum
      intro v _
      exact outVal_le P v
    have hsum3 : (∑ v : Fin P.n, ((P.capSum : ℝ) / 2 + 1)) =
        (P.n : ℝ) * ((P.capSum : ℝ) / 2 + 1) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      simp [Fintype.card_fin]
    have himb : -P.imb P.t ≤ (P.capSum : ℝ) / 2 := by
      have := abs_imb_le P P.t
      have := neg_le_abs (P.imb P.t)
      linarith
    have hSnn : 0 ≤ ∑ v with v ≠ P.t, P.outVal v := by
      apply Finset.sum_nonneg
      intro v _
      exact le_of_lt (outVal_pos P v)
    have hn : (0 : ℝ) ≤ P.n := by positivity
    have hC : (0 : ℝ) ≤ (P.capSum : ℝ) / 2 + 1 := by
      have := capSum_nonneg P; linarith
    nlinarith
  · exact preT_le P

lemma Ubig_cast (F : ℕ) :
    (P.Ubig F : ℝ) = 2 * ((F : ℝ) + ((P.n : ℝ) + 2) * ((P.capSum : ℝ) + 2)) := by
  unfold Ubig
  push_cast
  ring

lemma bound_base :
    (P.n + 1) * ((P.capSum : ℝ) / 2 + 1) + 2 <
      2 * (((P.n : ℝ) + 2) * ((P.capSum : ℝ) + 2)) := by
  have hc := capSum_nonneg P
  have hn : (0 : ℝ) ≤ P.n := by positivity
  nlinarith [mul_nonneg hn hc]

lemma bound_lt_Ubig (F : ℕ) :
    (P.n + 1) * ((P.capSum : ℝ) / 2 + 1) + 2 < (P.Ubig F : ℝ) := by
  rw [Ubig_cast]
  have hb := bound_base P
  have hF : (0 : ℝ) ≤ F := by positivity
  nlinarith

lemma F_add_abs_preT_lt (F : ℕ) :
    (F : ℝ) + |P.preT| + 1 < (P.Ubig F : ℝ) := by
  have hpre := preT_abs_le P
  have hb := bound_base P
  rw [Ubig_cast]
  have hF : (0 : ℝ) ≤ F := by positivity
  nlinarith

lemma C_lt_Ubig (F : ℕ) :
    (P.capSum : ℝ) / 2 + 1 < (P.Ubig F : ℝ) := by
  rw [Ubig_cast]
  have hc := capSum_nonneg P
  have hn : (0 : ℝ) ≤ P.n := by positivity
  have hF : (0 : ℝ) ≤ F := by positivity
  nlinarith [mul_nonneg hn hc, mul_nonneg hF hc]

lemma auxStart_pos (F : ℕ) (k : Fin (2 * P.n + 2)) : 0 < P.auxStart F k := by
  unfold auxStart
  split_ifs with h1 h2 h3
  · exact inVal_pos P _
  · exact outVal_pos P _
  · have : (0:ℝ) ≤ max ((F : ℝ) - P.preT) 0 := le_max_right _ _
    linarith
  · have : (0:ℝ) ≤ max (P.preT - F) 0 := le_max_right _ _
    linarith

lemma auxStart_lt_Ubig (F : ℕ) (k : Fin (2 * P.n + 2)) :
    P.auxStart F k < (P.Ubig F : ℝ) := by
  unfold auxStart
  split_ifs with h1 h2 h3
  · have := inVal_le P ⟨k.val, h1⟩
    have := C_lt_Ubig P F
    linarith
  · have := outVal_le P ⟨k.val - P.n, by omega⟩
    have := C_lt_Ubig P F
    linarith
  · have hmax : max ((F : ℝ) - P.preT) 0 ≤ (F : ℝ) + |P.preT| := by
      apply max_le
      · have := neg_le_abs P.preT
        linarith
      · have hF : (0 : ℝ) ≤ F := by positivity
        have := abs_nonneg P.preT
        linarith
    have := F_add_abs_preT_lt P F
    linarith
  · have hmax : max (P.preT - (F : ℝ)) 0 ≤ (F : ℝ) + |P.preT| := by
      apply max_le
      · have := le_abs_self P.preT
        have hF : (0 : ℝ) ≤ F := by positivity
        linarith
      · have hF : (0 : ℝ) ≤ F := by positivity
        have := abs_nonneg P.preT
        linarith
    have := F_add_abs_preT_lt P F
    linarith

lemma demandOf_s (F : ℕ) : P.demandOf F P.s = -(F : ℝ) := by
  unfold demandOf
  simp [P.s_ne_t]

lemma demandOf_t (F : ℕ) : P.demandOf F P.t = (F : ℝ) := by
  unfold demandOf
  simp

lemma demandOf_other (F : ℕ) (v : Fin P.n) (hvs : v ≠ P.s) (hvt : v ≠ P.t) :
    P.demandOf F v = 0 := by
  unfold demandOf
  simp [hvs, hvt]

lemma sum_ne_s (f : Fin P.n → ℝ) :
    (∑ v : Fin P.n, f v) = f P.s + ∑ v with v ≠ P.s, f v := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ P.s)]
  congr 1
  rw [Finset.filter_ne']

lemma sum_demandOf (F : ℕ) : (∑ v : Fin P.n, P.demandOf F v) = 0 := by
  rw [sum_ne_s P (P.demandOf F), demandOf_s P F]
  have hrest : (∑ v with v ≠ P.s, P.demandOf F v) = (F : ℝ) := by
    rw [Finset.sum_eq_single P.t]
    · exact demandOf_t P F
    · intro v hv hvt
      have hvs : v ≠ P.s := (Finset.mem_filter.mp hv).2
      exact demandOf_other P F v hvs hvt
    · intro hmem
      exfalso
      apply hmem
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => P.s_ne_t h.symm⟩
  rw [hrest]
  ring

lemma inflow_start_s (F : ℕ) : P.redGraph.inflow (P.start F) P.s = -(F : ℝ) := by
  have htot : P.redGraph.inflow (P.start F) P.s +
      ∑ v with v ≠ P.s, P.redGraph.inflow (P.start F) v = 0 := by
    rw [← sum_ne_s P (fun v => P.redGraph.inflow (P.start F) v)]
    exact P.redGraph.sum_inflow (P.start F)
  have hrest : (∑ v with v ≠ P.s, P.redGraph.inflow (P.start F) v) = (F : ℝ) := by
    have hcongr : (∑ v with v ≠ P.s, P.redGraph.inflow (P.start F) v) =
        ∑ v with v ≠ P.s, P.demandOf F v := by
      apply Finset.sum_congr rfl
      intro v hv
      have hvs : v ≠ P.s := (Finset.mem_filter.mp hv).2
      by_cases hvt : v = P.t
      · subst v; rw [inflow_start_t P F, demandOf_t P F]
      · rw [inflow_start_nonterminal_zero P F v hvs hvt, demandOf_other P F v hvs hvt]
    rw [hcongr]
    have hdem := sum_demandOf P F
    rw [sum_ne_s P (P.demandOf F), demandOf_s P F] at hdem
    linarith
  linarith


variable {P}

-- Sketch: bounds: original `0 < u/2 < u`; auxiliary values are ≥ 1 and < Ubig
-- (|imb v| ≤ capSum/2, |preT| ≤ capSum/2 + n(capSum/2 + 1) + 1, F ≤ Ubig/2). Balance: for
-- v ∉ {s,t}, inflow = imb v + inVal v − outVal v = imb v + max(−imb,0) − max(imb,0) = 0
-- (split the reduced inflow sum with `Fin.sum_univ_add` into original and auxiliary parts;
-- the auxiliary edges touching v are exactly k = v (s → v) and k = n + v (v → t), loops
-- contribute 0). At t: inflow = preT + (bypass s→t) − (t→s) = preT + (F − preT) = F. At s:
-- the total inflow is 0 (`Digraph.sum_inflow`) and the other demands sum to F, so s gets −F.
/-- The starting flow is strictly feasible. -/
theorem start_strict (F : ℕ) (hcap : ∀ e, 0 < P.cap e) :
    (P.reduced F hcap).StrictlyFeasible (P.start F) := by
  constructor
  · intro e
    refine Fin.addCases (motive := fun e =>
      (P.reduced F hcap).lower e < P.start F e ∧
        P.start F e < (P.reduced F hcap).upper e) ?_ ?_ e
    · intro i
      simp only [reduced, start, Fin.addCases_left]
      have hc : (0 : ℝ) < (P.cap i : ℝ) := by exact_mod_cast hcap i
      constructor <;> linarith
    · intro k
      simp only [reduced, start, Fin.addCases_right]
      exact ⟨auxStart_pos P F k, auxStart_lt_Ubig P F k⟩
  · intro v
    by_cases hvs : v = P.s
    · subst v
      show P.redGraph.inflow (P.start F) P.s = P.demandOf F P.s
      rw [inflow_start_s P F, demandOf_s P F]
    · by_cases hvt : v = P.t
      · subst v
        show P.redGraph.inflow (P.start F) P.t = P.demandOf F P.t
        rw [inflow_start_t P F, demandOf_t P F]
      · show P.redGraph.inflow (P.start F) v = P.demandOf F v
        rw [inflow_start_nonterminal_zero P F v hvs hvt, demandOf_other P F v hvs hvt]


-- Sketch: lower bounds are 0, so `objective g = Σ_B redCost B (load g) = Σ_{aux k} g (aux k)`
-- (load = g since group = id, coeff = 1, lower = 0; `Fin.sum_univ_add`).
/-- The objective is the total auxiliary flow. -/
theorem objective_eq (F : ℕ) (hcap : ∀ e, 0 < P.cap e) (g : Fin (P.m + (2 * P.n + 2)) → ℝ) :
    (P.reduced F hcap).objective g = ∑ k : Fin (2 * P.n + 2), g (Fin.natAdd P.m k) := by
  change (P.reduced F hcap).totalCost ((P.reduced F hcap).load g) = _
  have hload : ∀ j : Fin (P.m + (2 * P.n + 2)),
      (P.reduced F hcap).load g j = g j := by
    intro j
    change (∑ e with (id e : Fin (P.m + (2 * P.n + 2))) = j,
      (1 : ℝ) * (g e - 0)) = g j
    simp only [id_eq, mul_one, sub_zero]
    rw [Finset.sum_filter]
    rw [Finset.sum_ite_eq']
    simp
  have hcost : ∀ B : Fin (P.m + (2 * P.n + 2)),
      (P.reduced F hcap).cost B ((P.reduced F hcap).load g) =
        if P.m ≤ B.val then g B else 0 := by
    intro B
    change P.redCost B ((P.reduced F hcap).load g) = _
    unfold redCost
    rw [hload B]
  have htc : (P.reduced F hcap).totalCost ((P.reduced F hcap).load g) =
      ∑ B : Fin (P.m + (2 * P.n + 2)),
        (P.reduced F hcap).cost B ((P.reduced F hcap).load g) := rfl
  rw [htc]
  have hsum1 : (∑ B : Fin (P.m + (2 * P.n + 2)),
      (P.reduced F hcap).cost B ((P.reduced F hcap).load g)) =
      ∑ B : Fin (P.m + (2 * P.n + 2)), (if P.m ≤ B.val then g B else 0) := by
    apply Finset.sum_congr rfl
    intro B _
    exact hcost B
  rw [hsum1]
  rw [Fin.sum_univ_add]
  have hzero : (∑ i : Fin P.m, if P.m ≤ (Fin.castAdd (2 * P.n + 2) i).val then
      g (Fin.castAdd (2 * P.n + 2) i) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    simp [i.isLt]
  have haux : (∑ k : Fin (2 * P.n + 2),
      if P.m ≤ (Fin.natAdd P.m k).val then g (Fin.natAdd P.m k) else 0) =
      ∑ k : Fin (2 * P.n + 2), g (Fin.natAdd P.m k) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [if_pos (by simp)]
  rw [hzero, haux, zero_add]


lemma redGraph_inflow_ext (P : Input) (fr : Fin P.m → ℝ) (v : Fin P.n) :
    P.redGraph.inflow (Fin.addCases fr (fun _ : Fin (2 * P.n + 2) => (0 : ℝ))) v =
      P.G.inflow fr v := by
  let ext : Fin (P.m + (2 * P.n + 2)) → ℝ :=
    Fin.addCases fr (fun _ : Fin (2 * P.n + 2) => (0 : ℝ))
  change P.redGraph.inflow ext v = P.G.inflow fr v
  unfold Digraph.inflow
  rw [Fin.sum_univ_add]
  have hleft : (∑ i : Fin P.m,
      ((if P.redGraph.head (Fin.castAdd (2 * P.n + 2) i) = v then
          ext (Fin.castAdd (2 * P.n + 2) i) else 0) -
        (if P.redGraph.tail (Fin.castAdd (2 * P.n + 2) i) = v then
          ext (Fin.castAdd (2 * P.n + 2) i) else 0))) =
      ∑ e : Fin P.m, ((if P.G.head e = v then fr e else 0) -
        (if P.G.tail e = v then fr e else 0)) := by
    apply Finset.sum_congr rfl
    intro e _
    simp [redGraph, ext]
  have hright : (∑ k : Fin (2 * P.n + 2),
      ((if P.redGraph.head (Fin.natAdd P.m k) = v then
          ext (Fin.natAdd P.m k) else 0) -
        (if P.redGraph.tail (Fin.natAdd P.m k) = v then
          ext (Fin.natAdd P.m k) else 0))) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    simp [redGraph, ext]
  rw [hleft, hright, add_zero]

lemma inflow_natCast (P : Input) (f : Fin P.m → ℕ) (v : Fin P.n) :
    P.G.inflow (fun e => (f e : ℝ)) v =
      ((P.G.inflow (fun e => (f e : ℤ)) v : ℤ) : ℝ) := by
  unfold Digraph.inflow
  push_cast
  rfl

lemma inflow_intCast (P : Input) (z : Fin P.m → ℤ) (v : Fin P.n) :
    P.G.inflow (fun e => (z e : ℝ)) v =
      ((P.G.inflow z v : ℤ) : ℝ) := by
  unfold Digraph.inflow
  push_cast
  rfl

-- Sketch: (→) a flow f of value F extends by zeros on auxiliary edges to a feasible point of
-- objective 0 (conservation from IsFlow; at t the inflow is the value F; at s use
-- `sum_inflow`); objective ≥ 0 on feasible points (`objective_nonneg`), so OPT = 0
-- (`OPT_le`, `exists_optimal`). (←) An optimal point of objective 0 has all auxiliary flows
-- 0 (each ≥ 0 with sum 0), so its original part is a feasible real flow of value F; its
-- integrality is NOT automatic, so this direction goes through `flow_of_integral` after
-- rounding — prove only (→) here as stated, plus `OPT_pos_of_not_feasible` below.
/-- A flow of value `F` gives `OPT = 0`. -/
theorem OPT_eq_zero (F : ℕ) (hcap : ∀ e, 0 < P.cap e) (h : P.Feasible F) :
    (P.reduced F hcap).OPT = 0 := by
  rcases h with ⟨f, hf, hval⟩
  change P.G.inflow (fun e => (f e : ℤ)) P.t = (F : ℤ) at hval
  let fr : Fin P.m → ℝ := fun e => (f e : ℝ)
  let g : Fin (P.m + (2 * P.n + 2)) → ℝ :=
    Fin.addCases fr (fun _ : Fin (2 * P.n + 2) => (0 : ℝ))
  have hg_left : ∀ e : Fin P.m, g (Fin.castAdd (2 * P.n + 2) e) = fr e := by
    intro e; simp [g]
  have hg_right : ∀ k : Fin (2 * P.n + 2), g (Fin.natAdd P.m k) = 0 := by
    intro k; simp [g]
  have hred_inflow : ∀ v : Fin P.n, P.redGraph.inflow g v = P.G.inflow fr v := by
    intro v
    exact redGraph_inflow_ext P fr v
  have hreal : ∀ v : Fin P.n,
      P.G.inflow fr v = ((P.G.inflow (fun e => (f e : ℤ)) v : ℤ) : ℝ) := by
    intro v
    exact inflow_natCast P f v
  have hfeas : (P.reduced F hcap).Feasible g := by
    constructor
    · intro e
      refine Fin.addCases (motive := fun e =>
        (0 : ℝ) ≤ g e ∧ g e ≤ (P.reduced F hcap).upper e) ?_ ?_ e
      · intro i
        rw [hg_left i]
        simp only [reduced, Fin.addCases_left, fr]
        constructor
        · positivity
        · exact_mod_cast hf.1 i
      · intro k
        rw [hg_right k]
        simp only [reduced, Fin.addCases_right]
        constructor
        · norm_num
        · have hpos : 0 < P.Ubig F := by
            unfold Ubig
            positivity
          exact_mod_cast (le_of_lt hpos)
    · intro v
      change P.redGraph.inflow g v = P.demandOf F v
      by_cases hvs : v = P.s
      · subst v
        rw [hred_inflow, demandOf_s P F]
        have hrest : (∑ w with w ≠ P.s, P.G.inflow fr w) = (F : ℝ) := by
          have hcongr : (∑ w with w ≠ P.s, P.G.inflow fr w) =
              ∑ w with w ≠ P.s, P.demandOf F w := by
            apply Finset.sum_congr rfl
            intro w hw
            have hws : w ≠ P.s := (Finset.mem_filter.mp hw).2
            by_cases hwt : w = P.t
            · subst w
              rw [hreal, demandOf_t P F, hval]
              norm_num
            · rw [hreal, hf.2 w hws hwt, demandOf_other P F w hws hwt]
              norm_num
          rw [hcongr]
          have hdem := sum_demandOf P F
          rw [sum_ne_s P (P.demandOf F), demandOf_s P F] at hdem
          linarith
        have htot := P.G.sum_inflow fr
        rw [sum_ne_s P (fun w => P.G.inflow fr w)] at htot
        rw [hrest] at htot
        linarith
      · by_cases hvt : v = P.t
        · subst v
          rw [hred_inflow, demandOf_t P F, hreal, hval]
          norm_num
        · rw [hred_inflow, demandOf_other P F v hvs hvt, hreal, hf.2 v hvs hvt]
          norm_num
  have hobj : (P.reduced F hcap).objective g = 0 := by
    rw [objective_eq (P := P) F hcap g]
    apply Finset.sum_eq_zero
    intro k _
    exact hg_right k
  have hOPTle : (P.reduced F hcap).OPT ≤ 0 := by
    have hle := (P.reduced F hcap).OPT_le hfeas
    rw [hobj] at hle
    exact hle
  obtain ⟨x, hx, hxopt⟩ := (P.reduced F hcap).exists_optimal ⟨g, hfeas⟩
  have hxnn := (P.reduced F hcap).objective_nonneg (fun e => (hx.1 e).1)
  rw [hxopt] at hxnn
  linarith

-- Sketch: contrapositive of OPT_eq_zero is not enough (OPT could be 0 without an integral
-- flow); instead state the decision certificate this way: positivity of a lower bound on
-- OPT rules out feasibility, by OPT_eq_zero.
/-- Decision soundness: a positive lower bound on `OPT` certifies infeasibility. -/
theorem not_feasible_of_lower_bound (F : ℕ) (hcap : ∀ e, 0 < P.cap e) {c : ℝ}
    (hc : 0 < c) (hle : c ≤ (P.reduced F hcap).OPT) : ¬ P.Feasible F := by
  intro hf
  have hOPT := OPT_eq_zero (P := P) F hcap hf
  linarith

-- Sketch: all auxiliary values are integers in [0, Ubig] with sum < 1, hence all 0
-- (an integer sum of nonnegative integers < 1 is 0). Then f e := (y (castAdd e)).toNat is
-- within capacities (bounds), conserved off the terminals and has value F at t (the
-- auxiliary edges carry nothing, so the reduced inflow equals the original inflow; push casts
-- ℤ → ℝ).
/-- After rounding: an integral feasible point of total auxiliary flow `< 1` restricts to a
flow of value `F`. -/
theorem flow_of_integral (F : ℕ) (hcap : ∀ e, 0 < P.cap e)
    (y : Fin (P.m + (2 * P.n + 2)) → ℤ)
    (hfeas : (P.reduced F hcap).Feasible (fun e => (y e : ℝ)))
    (hcost : ∑ k : Fin (2 * P.n + 2), (y (Fin.natAdd P.m k) : ℝ) < 1) :
    P.IsFlow (fun e => (y (Fin.castAdd _ e)).toNat) ∧
      P.value (fun e => (y (Fin.castAdd _ e)).toNat) = F := by
  let z : Fin P.m → ℤ := fun e => y (Fin.castAdd (2 * P.n + 2) e)
  have hy_nonneg : ∀ e : Fin (P.m + (2 * P.n + 2)), 0 ≤ y e := by
    intro e
    have h := (hfeas.1 e).1
    simp only [reduced] at h
    exact_mod_cast h
  have hy_orig_le_cap : ∀ e : Fin P.m, z e ≤ (P.cap e : ℤ) := by
    intro e
    have h := (hfeas.1 (Fin.castAdd (2 * P.n + 2) e)).2
    simp only [reduced, Fin.addCases_left, z] at h
    exact_mod_cast h
  have hsum_nn : ∀ k ∈ (Finset.univ : Finset (Fin (2 * P.n + 2))),
      (0 : ℝ) ≤ (y (Fin.natAdd P.m k) : ℝ) := by
    intro k _
    exact Int.cast_nonneg (hy_nonneg (Fin.natAdd P.m k))
  have hy_aux_zero : ∀ k : Fin (2 * P.n + 2), y (Fin.natAdd P.m k) = 0 := by
    intro k
    have hnn : 0 ≤ y (Fin.natAdd P.m k) := hy_nonneg (Fin.natAdd P.m k)
    by_contra hne
    have hposZ : (1 : ℤ) ≤ y (Fin.natAdd P.m k) := by omega
    have hge1 : (1 : ℝ) ≤ (y (Fin.natAdd P.m k) : ℝ) := by exact_mod_cast hposZ
    have hterm_le_sum : (y (Fin.natAdd P.m k) : ℝ) ≤
        ∑ j : Fin (2 * P.n + 2), (y (Fin.natAdd P.m j) : ℝ) :=
      Finset.single_le_sum hsum_nn (Finset.mem_univ k)
    linarith
  have hy_ext : (fun e => (y e : ℝ)) =
      Fin.addCases (fun e => (z e : ℝ)) (fun _ : Fin (2 * P.n + 2) => (0 : ℝ)) := by
    funext e
    refine Fin.addCases (motive := fun e =>
      (y e : ℝ) = Fin.addCases (fun e => (z e : ℝ))
        (fun _ : Fin (2 * P.n + 2) => (0 : ℝ)) e) ?_ ?_ e
    · intro i
      simp [z]
    · intro k
      simp [hy_aux_zero k]
  have hred : ∀ v : Fin P.n,
      P.redGraph.inflow (fun e => (y e : ℝ)) v =
        P.G.inflow (fun e => (z e : ℝ)) v := by
    intro v
    rw [hy_ext]
    exact redGraph_inflow_ext P (fun e => (z e : ℝ)) v
  have hz_inflow_eq : ∀ v : Fin P.n,
      P.G.inflow (fun e => ((y (Fin.castAdd (2 * P.n + 2) e)).toNat : ℤ)) v =
        P.G.inflow z v := by
    intro v
    have hfun : (fun e => ((y (Fin.castAdd (2 * P.n + 2) e)).toNat : ℤ)) = z := by
      funext e
      exact Int.toNat_of_nonneg (hy_nonneg (Fin.castAdd (2 * P.n + 2) e))
    rw [hfun]
  constructor
  · constructor
    · intro e
      have hnonneg : 0 ≤ z e := hy_nonneg (Fin.castAdd (2 * P.n + 2) e)
      have hto : ((y (Fin.castAdd (2 * P.n + 2) e)).toNat : ℤ) = z e :=
        Int.toNat_of_nonneg hnonneg
      have hleZ : ((y (Fin.castAdd (2 * P.n + 2) e)).toNat : ℤ) ≤ (P.cap e : ℤ) := by
        rw [hto]
        exact hy_orig_le_cap e
      exact_mod_cast hleZ
    · intro v hvs hvt
      have hdem := hfeas.2 v
      change ((P.reduced F hcap).G.inflow (fun e => (y e : ℝ)) v) =
        (P.reduced F hcap).demand v at hdem
      simp only [reduced] at hdem
      have hredv : P.redGraph.inflow (fun e => (y e : ℝ)) v =
          ((P.G.inflow z v : ℤ) : ℝ) := by
        rw [hred v, inflow_intCast P z v]
      rw [hredv, demandOf_other P F v hvs hvt] at hdem
      have hint : P.G.inflow z v = 0 := Int.cast_eq_zero.mp hdem
      show P.G.inflow (fun e => ((y (Fin.castAdd (2 * P.n + 2) e)).toNat : ℤ)) v = 0
      rw [hz_inflow_eq v]
      exact hint
  · have hdem := hfeas.2 P.t
    change ((P.reduced F hcap).G.inflow (fun e => (y e : ℝ)) P.t) =
      (P.reduced F hcap).demand P.t at hdem
    simp only [reduced] at hdem
    have hredt : P.redGraph.inflow (fun e => (y e : ℝ)) P.t =
        ((P.G.inflow z P.t : ℤ) : ℝ) := by
      rw [hred P.t, inflow_intCast P z P.t]
    rw [hredt, demandOf_t P F] at hdem
    have hint : P.G.inflow z P.t = (F : ℤ) := Int.cast_inj.mp hdem
    show P.G.inflow (fun e => ((y (Fin.castAdd (2 * P.n + 2) e)).toNat : ℤ)) P.t = (F : ℤ)
    rw [hz_inflow_eq P.t]
    exact hint

end Input

end BlockFlow.MaxFlow
