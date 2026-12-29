import Formalgo.Algorithms.Flow.LLMUnchecked.MaxFlowSpec
import BlockFlow.Word.Applications.Direct.DualExports
import BlockFlow.Gen.BinaryRounding.EulerRound

set_option linter.all false

/-! # Mathematical core of exact integral minimum-cost flow via boosting

LLM-generated; not checked by a human.

Reduces exact integral minimum-cost flow on `(n, m, tail, head, cap, cost, dem)` with zero
starting-flow requirement to:
1. One feasibility call to exact `MaxFlow` (`feasNetwork`), detecting infeasibility unconditionally
   or returning an integral feasible flow `f₀`.
2. `T = O(log(m U))` boosting rounds on the augmented graph `G*` (`n + 1` vertices, `m + 2 n` edges,
   zero-capacity edges replaced by big-M self-loops at `v*`), each calling `tMinCostDual` at
   constant `ε = 1 / 4`, clamping & grid-rounding the accumulated dual potentials `p_t`, and
   applying deterministic `O((n + m) log(n + m + U))` Eulerian binary rounding (`roundBitsPlan`).
3. An `O(n + m)` exact integer duality-gap optimality check `cost(f) < dual(p) + 1`, certifying
   zero-error exact optimality.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace Formalgo.Algorithms.Flow.LLMUnchecked.ExactMinCost

open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.Word.Applications.Direct
open BlockFlow.Gen.BinaryRounding

/-! ## Helper: splitting `Fin (a + 2 * b)` and `Fin (n + 1)` sums cleanly -/

private lemma sum_fin_add2 {a b : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin (a + 2 * b) → M) :
    ∑ e : Fin (a + 2 * b), f e =
      (∑ i : Fin a, f ⟨i.val, by omega⟩) +
      (∑ i : Fin b, f ⟨a + i.val, by omega⟩) +
      (∑ i : Fin b, f ⟨a + b + i.val, by omega⟩) := by
  have heq : a + 2 * b = (a + b) + b := by omega
  let e1 : Fin ((a + b) + b) ≃ Fin (a + 2 * b) := (Fin.castOrderIso heq.symm).toEquiv
  rw [← Fintype.sum_equiv e1 (fun i => f (e1 i)) f (fun _ => rfl)]
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  rfl

private lemma sum_fin_succ_last {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin (n + 1) → M) :
    ∑ v : Fin (n + 1), f v =
      (∑ v : Fin n, f ⟨v.val, by omega⟩) + f ⟨n, by omega⟩ := by
  rw [Fin.sum_univ_castSucc]
  rfl

/-! ## 1. Integral min-cost flow data and basic definitions -/

/-- Integral minimum-cost flow instance on `Fin n` with `m` directed edges. -/
structure ExactMCData where
  n : ℕ
  m : ℕ
  tail : Fin m → Fin n
  head : Fin m → Fin n
  cap : Fin m → ℕ
  cost : Fin m → ℤ
  dem : Fin n → ℤ

namespace ExactMCData

variable (d : ExactMCData)

def netIn (f : Fin d.m → ℤ) (v : Fin d.n) : ℤ :=
  ∑ e : Fin d.m, ((if d.head e = v then f e else 0) - (if d.tail e = v then f e else 0))

def Feasible (f : Fin d.m → ℕ) : Prop :=
  (∀ e : Fin d.m, f e ≤ d.cap e) ∧ ∀ v : Fin d.n, d.netIn (fun e => (f e : ℤ)) v = d.dem v

def flowCost (f : Fin d.m → ℤ) : ℤ :=
  ∑ e : Fin d.m, d.cost e * f e

def U : ℕ :=
  max 1 (max (Finset.univ.sup d.cap)
    (max (Finset.univ.sup fun e => (d.cost e).natAbs)
      (Finset.univ.sup fun v => (d.dem v).natAbs)))

theorem U_pos : 1 ≤ d.U := le_max_left _ _

theorem cap_le_U (e : Fin d.m) : d.cap e ≤ d.U :=
  (Finset.le_sup (f := d.cap) (Finset.mem_univ e)).trans
    ((le_max_left _ _).trans (le_max_right _ _))

theorem cost_abs_le_U (e : Fin d.m) : (d.cost e).natAbs ≤ d.U :=
  (Finset.le_sup (f := fun e => (d.cost e).natAbs) (Finset.mem_univ e)).trans
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

theorem dem_abs_le_U (v : Fin d.n) : (d.dem v).natAbs ≤ d.U :=
  (Finset.le_sup (f := fun v => (d.dem v).natAbs) (Finset.mem_univ v)).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

theorem cost_bounds (e : Fin d.m) : -(d.U : ℤ) ≤ d.cost e ∧ d.cost e ≤ (d.U : ℤ) := by
  have := d.cost_abs_le_U e; omega

theorem dem_bounds (v : Fin d.n) : -(d.U : ℤ) ≤ d.dem v ∧ d.dem v ≤ (d.U : ℤ) := by
  have := d.dem_abs_le_U v; omega

theorem sum_netIn_eq_zero (f : Fin d.m → ℤ) : ∑ v : Fin d.n, d.netIn f v = 0 := by
  unfold netIn
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  simp [Finset.sum_sub_distrib]

theorem sum_dem_eq_zero_of_feasible {f : Fin d.m → ℕ} (hf : d.Feasible f) :
    ∑ v : Fin d.n, d.dem v = 0 := by
  have h : ∑ v : Fin d.n, d.dem v = ∑ v : Fin d.n, d.netIn (fun e => (f e : ℤ)) v :=
    Finset.sum_congr rfl fun v _ => (hf.2 v).symm
  rw [h, d.sum_netIn_eq_zero]

theorem flowCost_abs_le {f : Fin d.m → ℕ} (hcap : ∀ e, f e ≤ d.cap e) :
    -(d.m * d.U ^ 2 : ℤ) ≤ d.flowCost (fun e => (f e : ℤ)) ∧
    d.flowCost (fun e => (f e : ℤ)) ≤ (d.m * d.U ^ 2 : ℤ) := by
  have hterm : ∀ e : Fin d.m, -((d.U ^ 2 : ℕ) : ℤ) ≤ d.cost e * (f e : ℤ) ∧
      d.cost e * (f e : ℤ) ≤ ((d.U ^ 2 : ℕ) : ℤ) := fun e => by
    have h1 : (f e : ℤ) ≤ d.U := by exact_mod_cast (hcap e).trans (d.cap_le_U e)
    have ⟨hlo, hhi⟩ := d.cost_bounds e
    have hf0 : (0 : ℤ) ≤ f e := Nat.cast_nonneg _
    push_cast
    constructor <;> nlinarith
  unfold flowCost
  have hlo : ∑ _e : Fin d.m, -((d.U ^ 2 : ℕ) : ℤ) ≤ ∑ e : Fin d.m, d.cost e * (f e : ℤ) :=
    Finset.sum_le_sum fun e _ => (hterm e).1
  have hhi : ∑ e : Fin d.m, d.cost e * (f e : ℤ) ≤ ∑ _e : Fin d.m, ((d.U ^ 2 : ℕ) : ℤ) :=
    Finset.sum_le_sum fun e _ => (hterm e).2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlo hhi
  push_cast at hlo hhi
  exact ⟨by linarith, by linarith⟩

noncomputable def dualObj (p : Fin d.n → ℝ) : ℝ :=
  (∑ v : Fin d.n, p v * (d.dem v : ℝ)) +
    ∑ e : Fin d.m, (d.cap e : ℝ) * min 0 ((d.cost e : ℝ) + p (d.tail e) - p (d.head e))

theorem dualObj_le_flowCost (p : Fin d.n → ℝ) {g : Fin d.m → ℕ} (hg : d.Feasible g) :
    d.dualObj p ≤ (d.flowCost (fun e => (g e : ℤ)) : ℝ) := by
  have hpb : ∑ v : Fin d.n, p v * (d.dem v : ℝ) =
      ∑ e : Fin d.m, (p (d.head e) - p (d.tail e)) * (g e : ℝ) := by
    have h1 : ∑ v : Fin d.n, p v * (d.dem v : ℝ) =
        ∑ v : Fin d.n, p v * (d.netIn (fun e => (g e : ℤ)) v : ℝ) :=
      Finset.sum_congr rfl fun v _ => by rw [hg.2 v]
    rw [h1]
    unfold netIn
    simp_rw [Int.cast_sum, Int.cast_sub, Int.cast_ite, Int.cast_natCast, Int.cast_zero,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hh : ∑ v : Fin d.n, p v * (if d.head e = v then (g e : ℝ) else 0) =
        p (d.head e) * (g e : ℝ) := by
      rw [Finset.sum_eq_single (d.head e)] <;> simp (config := { contextual := true }) [Ne.symm]
    have ht : ∑ v : Fin d.n, p v * (if d.tail e = v then (g e : ℝ) else 0) =
        p (d.tail e) * (g e : ℝ) := by
      rw [Finset.sum_eq_single (d.tail e)] <;> simp (config := { contextual := true }) [Ne.symm]
    rw [hh, ht]; ring
  unfold dualObj flowCost
  rw [hpb, Int.cast_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  simp only [Int.cast_mul, Int.cast_natCast]
  set r : ℝ := (d.cost e : ℝ) + p (d.tail e) - p (d.head e)
  have hge0 : (0 : ℝ) ≤ g e := Nat.cast_nonneg _
  have hleCap : (g e : ℝ) ≤ d.cap e := by exact_mod_cast hg.1 e
  have hmin : (d.cap e : ℝ) * min 0 r ≤ r * (g e : ℝ) := by
    by_cases hr : 0 ≤ r
    · rw [min_eq_left hr, mul_zero]; exact mul_nonneg hr hge0
    · rw [min_eq_right (le_of_not_ge hr)]; nlinarith
  dsimp only [r] at hmin
  linarith

theorem optimal_of_dual_gap_lt_one {f : Fin d.m → ℕ} (hf : d.Feasible f)
    (p : Fin d.n → ℝ) (hgap : (d.flowCost (fun e => (f e : ℤ)) : ℝ) < d.dualObj p + 1) :
    ∀ g : Fin d.m → ℕ, d.Feasible g →
      d.flowCost (fun e => (f e : ℤ)) ≤ d.flowCost (fun e => (g e : ℤ)) := by
  intro g hg
  have hdual := d.dualObj_le_flowCost p hg
  have hlt : (d.flowCost (fun e => (f e : ℤ)) : ℝ) < (d.flowCost (fun e => (g e : ℤ)) : ℝ) + 1 := by
    linarith
  have hltZ : d.flowCost (fun e => (f e : ℤ)) < d.flowCost (fun e => (g e : ℤ)) + 1 := by
    exact_mod_cast hlt
  omega

/-! ## 2. Step 1: Exact feasibility reduction to `MaxFlow.Network` -/

def posDemSum : ℕ := ∑ v : Fin d.n, (d.dem v).toNat
def negDemSum : ℕ := ∑ v : Fin d.n, (-d.dem v).toNat

theorem posDemSum_eq_negDemSum (hsum : ∑ v : Fin d.n, d.dem v = 0) :
    d.posDemSum = d.negDemSum := by
  have hZ : (d.posDemSum : ℤ) - (d.negDemSum : ℤ) = ∑ v : Fin d.n, d.dem v := by
    unfold posDemSum negDemSum; push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => by omega
  omega

def feasNetwork : Formalgo.Algorithms.MaxFlow.Network where
  n := d.n + 2
  m := d.m + 2 * d.n
  tail e :=
    if h1 : e.val < d.m then ⟨(d.tail ⟨e.val, h1⟩).val, by omega⟩
    else if h2 : e.val < d.m + d.n then ⟨d.n, by omega⟩
    else ⟨e.val - (d.m + d.n), by omega⟩
  head e :=
    if h1 : e.val < d.m then ⟨(d.head ⟨e.val, h1⟩).val, by omega⟩
    else if h2 : e.val < d.m + d.n then ⟨e.val - d.m, by omega⟩
    else ⟨d.n + 1, by omega⟩
  capacity e :=
    if h1 : e.val < d.m then d.cap ⟨e.val, h1⟩
    else if h2 : e.val < d.m + d.n then (-d.dem ⟨e.val - d.m, by omega⟩).toNat
    else (d.dem ⟨e.val - (d.m + d.n), by omega⟩).toNat
  source := ⟨d.n, by omega⟩
  sink := ⟨d.n + 1, by omega⟩
  distinct := by simp

private theorem feasNetwork_netIn_sink (f : Fin d.feasNetwork.m → ℕ) :
    d.feasNetwork.netIn f d.feasNetwork.sink =
      ∑ v : Fin d.n, (f ⟨d.m + d.n + v.val, by simp [feasNetwork]; omega⟩ : ℤ) := by
  have hm : d.feasNetwork.m = d.m + 2 * d.n := rfl
  unfold Formalgo.Algorithms.MaxFlow.Network.netIn
  change ∑ e : Fin (d.m + 2 * d.n),
    ((if d.feasNetwork.head ⟨e.val, by rw [hm]; exact e.isLt⟩ = d.feasNetwork.sink then
      (f ⟨e.val, by rw [hm]; exact e.isLt⟩ : ℤ) else 0) -
     (if d.feasNetwork.tail ⟨e.val, by rw [hm]; exact e.isLt⟩ = d.feasNetwork.sink then
      (f ⟨e.val, by rw [hm]; exact e.isLt⟩ : ℤ) else 0)) = _
  rw [sum_fin_add2]
  have hp1 : ∀ i : Fin d.m,
      ((if d.feasNetwork.head ⟨i.val, by omega⟩ = d.feasNetwork.sink then
        (f ⟨i.val, by omega⟩ : ℤ) else 0) -
       (if d.feasNetwork.tail ⟨i.val, by omega⟩ = d.feasNetwork.sink then
        (f ⟨i.val, by omega⟩ : ℤ) else 0)) = 0 := fun i => by
    have hh : d.feasNetwork.head ⟨i.val, by omega⟩ ≠ d.feasNetwork.sink := by
      unfold feasNetwork; dsimp only; rw [dif_pos i.isLt]; simp [Fin.ext_iff]; omega
    have ht : d.feasNetwork.tail ⟨i.val, by omega⟩ ≠ d.feasNetwork.sink := by
      unfold feasNetwork; dsimp only; rw [dif_pos i.isLt]; simp [Fin.ext_iff]; omega
    simp [hh, ht]
  have hp2 : ∀ i : Fin d.n,
      ((if d.feasNetwork.head ⟨d.m + i.val, by omega⟩ = d.feasNetwork.sink then
        (f ⟨d.m + i.val, by omega⟩ : ℤ) else 0) -
       (if d.feasNetwork.tail ⟨d.m + i.val, by omega⟩ = d.feasNetwork.sink then
        (f ⟨d.m + i.val, by omega⟩ : ℤ) else 0)) = 0 := fun i => by
    have hh : d.feasNetwork.head ⟨d.m + i.val, by omega⟩ ≠ d.feasNetwork.sink := by
      unfold feasNetwork; dsimp only; rw [dif_neg (by omega), dif_pos (by omega)]
      simp [Fin.ext_iff]; omega
    have ht : d.feasNetwork.tail ⟨d.m + i.val, by omega⟩ ≠ d.feasNetwork.sink := by
      unfold feasNetwork; dsimp only; rw [dif_neg (by omega), dif_pos (by omega)]
      simp [Fin.ext_iff]
    simp [hh, ht]
  have hp3 : ∀ i : Fin d.n,
      ((if d.feasNetwork.head ⟨d.m + d.n + i.val, by omega⟩ = d.feasNetwork.sink then
        (f ⟨d.m + d.n + i.val, by omega⟩ : ℤ) else 0) -
       (if d.feasNetwork.tail ⟨d.m + d.n + i.val, by omega⟩ = d.feasNetwork.sink then
        (f ⟨d.m + d.n + i.val, by omega⟩ : ℤ) else 0)) =
      (f ⟨d.m + d.n + i.val, by simp [feasNetwork]; omega⟩ : ℤ) := fun i => by
    have hh : d.feasNetwork.head ⟨d.m + d.n + i.val, by omega⟩ = d.feasNetwork.sink := by
      unfold feasNetwork; dsimp only; rw [dif_neg (by omega), dif_neg (by omega)]
    have ht : d.feasNetwork.tail ⟨d.m + d.n + i.val, by omega⟩ ≠ d.feasNetwork.sink := by
      unfold feasNetwork; dsimp only; rw [dif_neg (by omega), dif_neg (by omega)]
      simp [Fin.ext_iff]; omega
    simp [hh, ht]
  dsimp only
  rw [Finset.sum_eq_zero fun i _ => hp1 i, Finset.sum_eq_zero fun i _ => hp2 i, zero_add, zero_add]
  exact Finset.sum_congr rfl fun i _ => hp3 i

private theorem feasNetwork_netIn_orig (f : Fin d.feasNetwork.m → ℕ) (v : Fin d.n) :
    d.feasNetwork.netIn f ⟨v.val, by simp [feasNetwork]; omega⟩ =
      d.netIn (fun e => (f ⟨e.val, by simp [feasNetwork]; omega⟩ : ℤ)) v +
        (f ⟨d.m + v.val, by simp [feasNetwork]; omega⟩ : ℤ) -
        (f ⟨d.m + d.n + v.val, by simp [feasNetwork]; omega⟩ : ℤ) := by
  have hm : d.feasNetwork.m = d.m + 2 * d.n := rfl
  unfold Formalgo.Algorithms.MaxFlow.Network.netIn netIn
  change ∑ e : Fin (d.m + 2 * d.n),
    ((if d.feasNetwork.head ⟨e.val, by rw [hm]; exact e.isLt⟩ = ⟨v.val, by simp [feasNetwork]; omega⟩ then
      (f ⟨e.val, by rw [hm]; exact e.isLt⟩ : ℤ) else 0) -
     (if d.feasNetwork.tail ⟨e.val, by rw [hm]; exact e.isLt⟩ = ⟨v.val, by simp [feasNetwork]; omega⟩ then
      (f ⟨e.val, by rw [hm]; exact e.isLt⟩ : ℤ) else 0)) = _
  rw [sum_fin_add2]
  dsimp only
  have hp1 : ∑ i : Fin d.m,
      ((if d.feasNetwork.head ⟨i.val, by omega⟩ = ⟨v.val, by simp [feasNetwork]; omega⟩ then
        (f ⟨i.val, by omega⟩ : ℤ) else 0) -
       (if d.feasNetwork.tail ⟨i.val, by omega⟩ = ⟨v.val, by simp [feasNetwork]; omega⟩ then
        (f ⟨i.val, by omega⟩ : ℤ) else 0)) =
      ∑ e : Fin d.m, ((if d.head e = v then (f ⟨e.val, by simp [feasNetwork]; omega⟩ : ℤ) else 0) -
        (if d.tail e = v then (f ⟨e.val, by simp [feasNetwork]; omega⟩ : ℤ) else 0)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hh : (d.feasNetwork.head ⟨i.val, by omega⟩ = ⟨v.val, by simp [feasNetwork]; omega⟩) ↔
        d.head i = v := by unfold feasNetwork; dsimp only; rw [dif_pos i.isLt]; simp [Fin.ext_iff]
    have ht : (d.feasNetwork.tail ⟨i.val, by omega⟩ = ⟨v.val, by simp [feasNetwork]; omega⟩) ↔
        d.tail i = v := by unfold feasNetwork; dsimp only; rw [dif_pos i.isLt]; simp [Fin.ext_iff]
    simp [hh, ht]
  have hp2 : ∑ i : Fin d.n,
      ((if d.feasNetwork.head ⟨d.m + i.val, by omega⟩ = ⟨v.val, by simp [feasNetwork]; omega⟩ then
        (f ⟨d.m + i.val, by omega⟩ : ℤ) else 0) -
       (if d.feasNetwork.tail ⟨d.m + i.val, by omega⟩ = ⟨v.val, by simp [feasNetwork]; omega⟩ then
        (f ⟨d.m + i.val, by omega⟩ : ℤ) else 0)) =
      (f ⟨d.m + v.val, by simp [feasNetwork]; omega⟩ : ℤ) := by
    rw [Finset.sum_eq_single v]
    · have hh : d.feasNetwork.head ⟨d.m + v.val, by omega⟩ = ⟨v.val, by simp [feasNetwork]; omega⟩ := by
        unfold feasNetwork; dsimp only; rw [dif_neg (by omega), dif_pos (by omega)]; simp [Fin.ext_iff]
      have ht : d.feasNetwork.tail ⟨d.m + v.val, by omega⟩ ≠ ⟨v.val, by simp [feasNetwork]; omega⟩ := by
        unfold feasNetwork; dsimp only; rw [dif_neg (by omega), dif_pos (by omega)]
        simp [Fin.ext_iff]; omega
      simp [hh, ht]
    · intro i _ hne
      have hh : d.feasNetwork.head ⟨d.m + i.val, by omega⟩ ≠ ⟨v.val, by simp [feasNetwork]; omega⟩ := by
        unfold feasNetwork; dsimp only; rw [dif_neg (by omega), dif_pos (by omega)]
        simp [Fin.ext_iff]; exact Fin.val_ne_of_ne hne
      have ht : d.feasNetwork.tail ⟨d.m + i.val, by omega⟩ ≠ ⟨v.val, by simp [feasNetwork]; omega⟩ := by
        unfold feasNetwork; dsimp only; rw [dif_neg (by omega), dif_pos (by omega)]
        simp [Fin.ext_iff]; omega
      simp [hh, ht]
    · intro h; exact absurd (Finset.mem_univ v) h
  have hp3 : ∑ i : Fin d.n,
      ((if d.feasNetwork.head ⟨d.m + d.n + i.val, by omega⟩ = ⟨v.val, by simp [feasNetwork]; omega⟩ then
        (f ⟨d.m + d.n + i.val, by omega⟩ : ℤ) else 0) -
       (if d.feasNetwork.tail ⟨d.m + d.n + i.val, by omega⟩ = ⟨v.val, by simp [feasNetwork]; omega⟩ then
        (f ⟨d.m + d.n + i.val, by omega⟩ : ℤ) else 0)) =
      -(f ⟨d.m + d.n + v.val, by simp [feasNetwork]; omega⟩ : ℤ) := by
    rw [Finset.sum_eq_single v]
    · have hh : d.feasNetwork.head ⟨d.m + d.n + v.val, by omega⟩ ≠ ⟨v.val, by simp [feasNetwork]; omega⟩ := by
        unfold feasNetwork; dsimp only; rw [dif_neg (by omega), dif_neg (by omega)]
        simp [Fin.ext_iff]; omega
      have ht : d.feasNetwork.tail ⟨d.m + d.n + v.val, by omega⟩ = ⟨v.val, by simp [feasNetwork]; omega⟩ := by
        unfold feasNetwork; dsimp only; rw [dif_neg (by omega), dif_neg (by omega)]; simp [Fin.ext_iff]
      simp [hh, ht]
    · intro i _ hne
      have hh : d.feasNetwork.head ⟨d.m + d.n + i.val, by omega⟩ ≠ ⟨v.val, by simp [feasNetwork]; omega⟩ := by
        unfold feasNetwork; dsimp only; rw [dif_neg (by omega), dif_neg (by omega)]
        simp [Fin.ext_iff]; omega
      have ht : d.feasNetwork.tail ⟨d.m + d.n + i.val, by omega⟩ ≠ ⟨v.val, by simp [feasNetwork]; omega⟩ := by
        unfold feasNetwork; dsimp only; rw [dif_neg (by omega), dif_neg (by omega)]
        simp [Fin.ext_iff]; exact Fin.val_ne_of_ne hne
      simp [hh, ht]
    · intro h; exact absurd (Finset.mem_univ v) h
  rw [hp1, hp2, hp3]; omega

theorem feasNetwork_of_feasible {g : Fin d.m → ℕ} (hg : d.Feasible g) :
    ∃ f : Fin d.feasNetwork.m → ℕ,
      d.feasNetwork.feasible f ∧ d.feasNetwork.netIn f d.feasNetwork.sink = (d.posDemSum : ℤ) := by
  let f : Fin d.feasNetwork.m → ℕ := fun e =>
    if h1 : e.val < d.m then g ⟨e.val, h1⟩
    else if h2 : e.val < d.m + d.n then (-d.dem ⟨e.val - d.m, by omega⟩).toNat
    else (d.dem ⟨e.val - (d.m + d.n), by have hlt := e.isLt; unfold feasNetwork at hlt; dsimp only at hlt; omega⟩).toNat
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro e
    dsimp only [f, feasNetwork]
    split_ifs with h1 h2
    · exact hg.1 ⟨e.val, h1⟩
    · exact le_rfl
    · exact le_rfl
  · intro v hvs hvt
    have hvlt : v.val < d.n := by
      have h1 : v.val ≠ d.n := fun h => hvs (Fin.ext h)
      have h2 : v.val ≠ d.n + 1 := fun h => hvt (Fin.ext h)
      have h3 := v.isLt; unfold feasNetwork at h3; dsimp only at h3; omega
    have hv_eq : v = ⟨v.val, by unfold feasNetwork; dsimp only; omega⟩ := Fin.ext rfl
    rw [hv_eq, d.feasNetwork_netIn_orig f ⟨v.val, hvlt⟩]
    have horig : (fun e : Fin d.m => (f ⟨e.val, by simp [feasNetwork]; omega⟩ : ℤ)) =
        fun e => (g e : ℤ) := funext fun e => by dsimp only [f]; rw [dif_pos e.isLt]
    rw [horig, hg.2 ⟨v.val, hvlt⟩]
    have hs : f ⟨d.m + v.val, by simp [feasNetwork]; omega⟩ = (-d.dem ⟨v.val, hvlt⟩).toNat := by
      dsimp only [f]; rw [dif_neg (by omega), dif_pos (by omega)]; simp
    have ht : f ⟨d.m + d.n + v.val, by simp [feasNetwork]; omega⟩ =
        (d.dem ⟨v.val, hvlt⟩).toNat := by
      dsimp only [f]; rw [dif_neg (by omega), dif_neg (by omega)]; simp
    rw [hs, ht]; omega
  · rw [d.feasNetwork_netIn_sink f]
    unfold posDemSum; push_cast
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [f]; rw [dif_neg (by omega), dif_neg (by omega)]; simp

theorem infeasible_of_feasNetwork_lt {val : ℕ} {flows labels : List ℕ}
    (hopt : d.feasNetwork.optimal val flows labels) (hlt : val < d.posDemSum) :
    ¬ ∃ g : Fin d.m → ℕ, d.Feasible g := by
  rintro ⟨g, hg⟩
  obtain ⟨f, hfeas, hval⟩ := d.feasNetwork_of_feasible hg
  have hmax := hopt.2.1.2 f hfeas
  rw [hval, hopt.2.2.1] at hmax
  omega

theorem feasible_of_feasNetwork_eq (hsum : ∑ v : Fin d.n, d.dem v = 0)
    {f : Fin d.feasNetwork.m → ℕ} (hf : d.feasNetwork.feasible f)
    (hval : (d.posDemSum : ℤ) ≤ d.feasNetwork.netIn f d.feasNetwork.sink) :
    d.Feasible (fun e => f ⟨e.val, by simp [feasNetwork]; omega⟩) := by
  have hdem_le : ∀ v : Fin d.n,
      f ⟨d.m + d.n + v.val, by simp [feasNetwork]; omega⟩ ≤ (d.dem v).toNat := fun v => by
    have hc := hf.1 ⟨d.m + d.n + v.val, by simp [feasNetwork]; omega⟩
    have heq : d.feasNetwork.capacity ⟨d.m + d.n + v.val, by simp [feasNetwork]; omega⟩ =
        (d.dem v).toNat := by
      unfold feasNetwork; dsimp only; rw [dif_neg (by omega), dif_neg (by omega)]; simp
    rwa [heq] at hc
  have hsup_le : ∀ v : Fin d.n,
      f ⟨d.m + v.val, by simp [feasNetwork]; omega⟩ ≤ (-d.dem v).toNat := fun v => by
    have hc := hf.1 ⟨d.m + v.val, by simp [feasNetwork]; omega⟩
    have heq : d.feasNetwork.capacity ⟨d.m + v.val, by simp [feasNetwork]; omega⟩ =
        (-d.dem v).toNat := by
      unfold feasNetwork; dsimp only; rw [dif_neg (by omega), dif_pos (by omega)]; simp
    rwa [heq] at hc
  have hdem_eq : ∀ v : Fin d.n,
      f ⟨d.m + d.n + v.val, by simp [feasNetwork]; omega⟩ = (d.dem v).toNat := by
    rw [d.feasNetwork_netIn_sink] at hval
    have hsum_le : ∑ v : Fin d.n, f ⟨d.m + d.n + v.val, by simp [feasNetwork]; omega⟩ =
        ∑ v : Fin d.n, (d.dem v).toNat :=
      le_antisymm (Finset.sum_le_sum fun v _ => hdem_le v) (by exact_mod_cast hval)
    intro v; by_contra hne
    have hstrict := Finset.sum_lt_sum (fun u _ => hdem_le u)
      ⟨v, Finset.mem_univ v, lt_of_le_of_ne (hdem_le v) hne⟩
    omega
  have hbal : ∀ v : Fin d.n,
      d.netIn (fun e => (f ⟨e.val, by simp [feasNetwork]; omega⟩ : ℤ)) v +
        (f ⟨d.m + v.val, by simp [feasNetwork]; omega⟩ : ℤ) = ((d.dem v).toNat : ℤ) := fun v => by
    have h0 := hf.2 ⟨v.val, by simp [feasNetwork]; omega⟩
      (by simp [feasNetwork, Fin.ext_iff]; omega) (by simp [feasNetwork, Fin.ext_iff]; omega)
    rw [d.feasNetwork_netIn_orig f v, hdem_eq v] at h0; omega
  have hsup_eq : ∀ v : Fin d.n,
      f ⟨d.m + v.val, by simp [feasNetwork]; omega⟩ = (-d.dem v).toNat := by
    have htot : (∑ v : Fin d.n, (f ⟨d.m + v.val, by simp [feasNetwork]; omega⟩ : ℤ)) =
        (d.negDemSum : ℤ) := by
      have h1 : ∑ v : Fin d.n,
          (d.netIn (fun e => (f ⟨e.val, by simp [feasNetwork]; omega⟩ : ℤ)) v +
            (f ⟨d.m + v.val, by simp [feasNetwork]; omega⟩ : ℤ)) = (d.posDemSum : ℤ) := by
        rw [Finset.sum_congr rfl fun v _ => hbal v]; unfold posDemSum; push_cast; rfl
      rw [Finset.sum_add_distrib, d.sum_netIn_eq_zero, zero_add,
        d.posDemSum_eq_negDemSum hsum] at h1
      exact h1
    have hnat : ∑ v : Fin d.n, f ⟨d.m + v.val, by simp [feasNetwork]; omega⟩ =
        ∑ v : Fin d.n, (-d.dem v).toNat := by exact_mod_cast htot
    intro v; by_contra hne
    have hstrict := Finset.sum_lt_sum (fun u _ => hsup_le u)
      ⟨v, Finset.mem_univ v, lt_of_le_of_ne (hsup_le v) hne⟩
    omega
  refine ⟨fun e => ?_, fun v => ?_⟩
  · have hc := hf.1 ⟨e.val, by simp [feasNetwork]; omega⟩
    have heq : d.feasNetwork.capacity ⟨e.val, by simp [feasNetwork]; omega⟩ = d.cap e := by
      unfold feasNetwork; dsimp only; rw [dif_pos e.isLt]
    rwa [heq] at hc
  · have hb := hbal v; rw [hsup_eq v] at hb
    have hdm : ((d.dem v).toNat : ℤ) - ((-d.dem v).toNat : ℤ) = d.dem v := by omega
    linarith

/-! ## 3. Step 2: Augmented graph `G*` (`n + 1` vertices, `m + 2 n` edges) -/

def Mbig : ℕ := 2 * d.m * d.U ^ 2 + 2
def Cstar : ℕ := (2 * d.m + d.n + 2) * d.U + 2
def nStar : ℕ := d.n + 1
def mStar : ℕ := d.m + 2 * d.n

def vOrig (v : Fin d.n) : Fin d.nStar := ⟨v.val, by unfold nStar; omega⟩
def vStar : Fin d.nStar := ⟨d.n, by simp [nStar]⟩
def eOrig (e : Fin d.m) : Fin d.mStar := ⟨e.val, by simp [mStar]; omega⟩
def eAuxIn (v : Fin d.n) : Fin d.mStar := ⟨d.m + v.val, by simp [mStar]; omega⟩
def eAuxOut (v : Fin d.n) : Fin d.mStar := ⟨d.m + d.n + v.val, by simp [mStar]; omega⟩

@[simp] lemma vOrig_ne_vStar (v : Fin d.n) : d.vOrig v ≠ d.vStar := by
  simp [vOrig, vStar, Fin.ext_iff]; omega

@[simp] lemma vStar_ne_vOrig (v : Fin d.n) : d.vStar ≠ d.vOrig v := (d.vOrig_ne_vStar v).symm

@[simp] lemma vOrig_inj (u v : Fin d.n) : d.vOrig u = d.vOrig v ↔ u = v := by
  simp [vOrig, Fin.ext_iff]

lemma sum_mStar {M : Type*} [AddCommMonoid M] (f : Fin d.mStar → M) :
    ∑ e : Fin d.mStar, f e =
      (∑ i : Fin d.m, f (d.eOrig i)) +
      (∑ i : Fin d.n, f (d.eAuxIn i)) +
      (∑ i : Fin d.n, f (d.eAuxOut i)) := by
  change ∑ e : Fin (d.m + 2 * d.n), f e = _
  rw [sum_fin_add2]; rfl

lemma sum_nStar {M : Type*} [AddCommMonoid M] (f : Fin d.nStar → M) :
    ∑ v : Fin d.nStar, f v = (∑ v : Fin d.n, f (d.vOrig v)) + f d.vStar := by
  change ∑ v : Fin (d.n + 1), f v = _
  rw [sum_fin_succ_last]; rfl

def tailStar (e : Fin d.mStar) : Fin d.nStar :=
  if h1 : e.val < d.m then
    if 0 < d.cap ⟨e.val, h1⟩ then d.vOrig (d.tail ⟨e.val, h1⟩) else d.vStar
  else if h2 : e.val < d.m + d.n then d.vStar
  else d.vOrig ⟨e.val - (d.m + d.n), by have := e.isLt; simp [mStar] at *; omega⟩

def headStar (e : Fin d.mStar) : Fin d.nStar :=
  if h1 : e.val < d.m then
    if 0 < d.cap ⟨e.val, h1⟩ then d.vOrig (d.head ⟨e.val, h1⟩) else d.vStar
  else if h2 : e.val < d.m + d.n then d.vOrig ⟨e.val - d.m, by omega⟩
  else d.vStar

def capStar (e : Fin d.mStar) : ℕ :=
  if h1 : e.val < d.m then if 0 < d.cap ⟨e.val, h1⟩ then d.cap ⟨e.val, h1⟩ else 1
  else d.Cstar

def costStar (e : Fin d.mStar) : ℤ :=
  if h1 : e.val < d.m then if 0 < d.cap ⟨e.val, h1⟩ then d.cost ⟨e.val, h1⟩ else (d.Mbig : ℤ)
  else (d.Mbig : ℤ)

def demStar (v : Fin d.nStar) : ℤ :=
  if h : v.val < d.n then d.dem ⟨v.val, h⟩ else 0

def graphStar : BlockFlow.Digraph d.nStar d.mStar := ⟨d.tailStar, d.headStar⟩

@[simp] lemma tailStar_eOrig (i : Fin d.m) :
    d.tailStar (d.eOrig i) = if 0 < d.cap i then d.vOrig (d.tail i) else d.vStar := by
  unfold tailStar eOrig; dsimp only; rw [dif_pos i.isLt]

@[simp] lemma headStar_eOrig (i : Fin d.m) :
    d.headStar (d.eOrig i) = if 0 < d.cap i then d.vOrig (d.head i) else d.vStar := by
  unfold headStar eOrig; dsimp only; rw [dif_pos i.isLt]

@[simp] lemma tailStar_eAuxIn (v : Fin d.n) : d.tailStar (d.eAuxIn v) = d.vStar := by
  unfold tailStar eAuxIn; dsimp only; rw [dif_neg (by omega), dif_pos (by omega)]

@[simp] lemma headStar_eAuxIn (v : Fin d.n) : d.headStar (d.eAuxIn v) = d.vOrig v := by
  unfold headStar eAuxIn; dsimp only; rw [dif_neg (by omega), dif_pos (by omega)]; simp

@[simp] lemma tailStar_eAuxOut (v : Fin d.n) : d.tailStar (d.eAuxOut v) = d.vOrig v := by
  unfold tailStar eAuxOut; dsimp only; rw [dif_neg (by omega), dif_neg (by omega)]; simp

@[simp] lemma headStar_eAuxOut (v : Fin d.n) : d.headStar (d.eAuxOut v) = d.vStar := by
  unfold headStar eAuxOut; dsimp only; rw [dif_neg (by omega), dif_neg (by omega)]

@[simp] lemma capStar_eOrig (i : Fin d.m) :
    d.capStar (d.eOrig i) = if 0 < d.cap i then d.cap i else 1 := by
  unfold capStar eOrig; dsimp only; rw [dif_pos i.isLt]

@[simp] lemma capStar_eAuxIn (v : Fin d.n) : d.capStar (d.eAuxIn v) = d.Cstar := by
  unfold capStar eAuxIn; dsimp only; rw [dif_neg (by omega)]

@[simp] lemma capStar_eAuxOut (v : Fin d.n) : d.capStar (d.eAuxOut v) = d.Cstar := by
  unfold capStar eAuxOut; dsimp only; rw [dif_neg (by omega)]

@[simp] lemma costStar_eOrig (i : Fin d.m) :
    d.costStar (d.eOrig i) = if 0 < d.cap i then d.cost i else (d.Mbig : ℤ) := by
  unfold costStar eOrig; dsimp only; rw [dif_pos i.isLt]

@[simp] lemma costStar_eAuxIn (v : Fin d.n) : d.costStar (d.eAuxIn v) = (d.Mbig : ℤ) := by
  unfold costStar eAuxIn; dsimp only; rw [dif_neg (by omega)]

@[simp] lemma costStar_eAuxOut (v : Fin d.n) : d.costStar (d.eAuxOut v) = (d.Mbig : ℤ) := by
  unfold costStar eAuxOut; dsimp only; rw [dif_neg (by omega)]

@[simp] lemma demStar_vOrig (v : Fin d.n) : d.demStar (d.vOrig v) = d.dem v := by
  unfold demStar vOrig; dsimp only; rw [dif_pos v.isLt]

@[simp] lemma demStar_vStar : d.demStar d.vStar = 0 := by
  unfold demStar vStar; dsimp only; rw [dif_neg (by omega)]

theorem capStar_pos (e : Fin d.mStar) : 1 ≤ d.capStar e := by
  unfold capStar Cstar; split_ifs <;> omega

theorem capStar_le_Cstar (e : Fin d.mStar) : d.capStar e ≤ d.Cstar := by
  unfold capStar Cstar
  split_ifs with h1 h2
  · have := d.cap_le_U ⟨e.val, h1⟩; have := d.U_pos; nlinarith
  · omega
  · exact le_rfl

theorem costStar_abs_le_Mbig (e : Fin d.mStar) : (d.costStar e).natAbs ≤ d.Mbig := by
  unfold costStar Mbig
  split_ifs with h1 h2
  · have := d.cost_abs_le_U ⟨e.val, h1⟩; have := d.U_pos
    have : 1 ≤ d.m := by omega
    nlinarith
  · omega
  · omega

noncomputable def costStarReal (f : Fin d.mStar → ℝ) : ℝ :=
  ∑ e : Fin d.mStar, (d.costStar e : ℝ) * f e

def costStarInt (f : Fin d.mStar → ℤ) : ℤ :=
  ∑ e : Fin d.mStar, d.costStar e * f e

def FeasibleStarR (f : Fin d.mStar → ℝ) : Prop :=
  (∀ e : Fin d.mStar, 0 ≤ f e ∧ f e ≤ (d.capStar e : ℝ)) ∧
    ∀ v : Fin d.nStar, d.graphStar.inflow f v = (d.demStar v : ℝ)

def FeasibleStarZ (f : Fin d.mStar → ℤ) : Prop :=
  (∀ e : Fin d.mStar, 0 ≤ f e ∧ f e ≤ (d.capStar e : ℤ)) ∧
    ∀ v : Fin d.nStar, d.graphStar.inflow f v = d.demStar v

noncomputable def dualStar (p : Fin d.nStar → ℝ) : ℝ :=
  (∑ v : Fin d.nStar, p v * (d.demStar v : ℝ)) +
    ∑ e : Fin d.mStar,
      (d.capStar e : ℝ) * min 0 ((d.costStar e : ℝ) + p (d.tailStar e) - p (d.headStar e))

theorem dualStar_le_costStarReal (p : Fin d.nStar → ℝ) {g : Fin d.mStar → ℝ}
    (hg : d.FeasibleStarR g) :
    d.dualStar p ≤ d.costStarReal g := by
  have hpb : ∑ v : Fin d.nStar, p v * (d.demStar v : ℝ) =
      ∑ e : Fin d.mStar, (p (d.headStar e) - p (d.tailStar e)) * g e := by
    have h1 : ∑ v : Fin d.nStar, p v * (d.demStar v : ℝ) =
        ∑ v : Fin d.nStar, p v * d.graphStar.inflow g v :=
      Finset.sum_congr rfl fun v _ => by rw [hg.2 v]
    rw [h1]; exact d.graphStar.sum_mul_inflow p g
  unfold dualStar costStarReal
  rw [hpb, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  set r : ℝ := (d.costStar e : ℝ) + p (d.tailStar e) - p (d.headStar e)
  have hmin : (d.capStar e : ℝ) * min 0 r ≤ r * g e := by
    by_cases hr : 0 ≤ r
    · rw [min_eq_left hr, mul_zero]; exact mul_nonneg hr (hg.1 e).1
    · rw [min_eq_right (le_of_not_ge hr)]; nlinarith [(hg.1 e).2]
  dsimp only [r] at hmin; linarith

private lemma graphStar_inflow_orig {R : Type*} [AddCommGroup R] (f : Fin d.mStar → R)
    (v : Fin d.n) :
    d.graphStar.inflow f (d.vOrig v) =
      (∑ i : Fin d.m, if 0 < d.cap i then
        ((if d.head i = v then f (d.eOrig i) else 0) -
         (if d.tail i = v then f (d.eOrig i) else 0)) else 0) +
      f (d.eAuxIn v) - f (d.eAuxOut v) := by
  unfold BlockFlow.Digraph.inflow graphStar; dsimp only
  rw [d.sum_mStar]
  have hp1 : ∑ i : Fin d.m,
      ((if d.headStar (d.eOrig i) = d.vOrig v then f (d.eOrig i) else 0) -
       (if d.tailStar (d.eOrig i) = d.vOrig v then f (d.eOrig i) else 0)) =
      ∑ i : Fin d.m, if 0 < d.cap i then
        ((if d.head i = v then f (d.eOrig i) else 0) -
         (if d.tail i = v then f (d.eOrig i) else 0)) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hc : 0 < d.cap i <;> simp [hc]
  have hp2 : ∑ i : Fin d.n,
      ((if d.headStar (d.eAuxIn i) = d.vOrig v then f (d.eAuxIn i) else 0) -
       (if d.tailStar (d.eAuxIn i) = d.vOrig v then f (d.eAuxIn i) else 0)) =
      f (d.eAuxIn v) := by
    rw [Finset.sum_eq_single v] <;> simp (config := { contextual := true })
  have hp3 : ∑ i : Fin d.n,
      ((if d.headStar (d.eAuxOut i) = d.vOrig v then f (d.eAuxOut i) else 0) -
       (if d.tailStar (d.eAuxOut i) = d.vOrig v then f (d.eAuxOut i) else 0)) =
      -f (d.eAuxOut v) := by
    rw [Finset.sum_eq_single v] <;> simp (config := { contextual := true })
  rw [hp1, hp2, hp3, sub_eq_add_neg]

private lemma graphStar_inflow_vStar {R : Type*} [AddCommGroup R] (f : Fin d.mStar → R) :
    d.graphStar.inflow f d.vStar = ∑ i : Fin d.n, (f (d.eAuxOut i) - f (d.eAuxIn i)) := by
  unfold BlockFlow.Digraph.inflow graphStar; dsimp only
  rw [d.sum_mStar]
  have hp1 : ∑ i : Fin d.m,
      ((if d.headStar (d.eOrig i) = d.vStar then f (d.eOrig i) else 0) -
       (if d.tailStar (d.eOrig i) = d.vStar then f (d.eOrig i) else 0)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hc : 0 < d.cap i <;> simp [hc]
  have hp2 : ∑ i : Fin d.n,
      ((if d.headStar (d.eAuxIn i) = d.vStar then f (d.eAuxIn i) else 0) -
       (if d.tailStar (d.eAuxIn i) = d.vStar then f (d.eAuxIn i) else 0)) =
      ∑ i : Fin d.n, -f (d.eAuxIn i) := by
    refine Finset.sum_congr rfl fun i _ => by simp
  have hp3 : ∑ i : Fin d.n,
      ((if d.headStar (d.eAuxOut i) = d.vStar then f (d.eAuxOut i) else 0) -
       (if d.tailStar (d.eAuxOut i) = d.vStar then f (d.eAuxOut i) else 0)) =
      ∑ i : Fin d.n, f (d.eAuxOut i) := by
    refine Finset.sum_congr rfl fun i _ => by simp
  rw [hp1, zero_add, hp2, hp3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by abel

def extendFlow (f : Fin d.m → ℕ) : Fin d.mStar → ℤ := fun e =>
  if h : e.val < d.m then (f ⟨e.val, h⟩ : ℤ) else 0

@[simp] lemma extendFlow_eOrig (f : Fin d.m → ℕ) (i : Fin d.m) : d.extendFlow f (d.eOrig i) = (f i : ℤ) := by
  unfold extendFlow eOrig; dsimp only; rw [dif_pos i.isLt]

@[simp] lemma extendFlow_eAuxIn (f : Fin d.m → ℕ) (v : Fin d.n) : d.extendFlow f (d.eAuxIn v) = 0 := by
  unfold extendFlow eAuxIn; dsimp only; rw [dif_neg (by omega)]

@[simp] lemma extendFlow_eAuxOut (f : Fin d.m → ℕ) (v : Fin d.n) : d.extendFlow f (d.eAuxOut v) = 0 := by
  unfold extendFlow eAuxOut; dsimp only; rw [dif_neg (by omega)]

def isNonOrigEdge (e : Fin d.mStar) : Bool :=
  if h : e.val < d.m then decide (d.cap ⟨e.val, h⟩ = 0) else true

@[simp] lemma isNonOrigEdge_eAuxIn (v : Fin d.n) : d.isNonOrigEdge (d.eAuxIn v) = true := by
  unfold isNonOrigEdge eAuxIn; dsimp only; rw [dif_neg (by omega)]

@[simp] lemma isNonOrigEdge_eAuxOut (v : Fin d.n) : d.isNonOrigEdge (d.eAuxOut v) = true := by
  unfold isNonOrigEdge eAuxOut; dsimp only; rw [dif_neg (by omega)]

lemma isNonOrigEdge_eOrig_of_zero {i : Fin d.m} (h : d.cap i = 0) :
    d.isNonOrigEdge (d.eOrig i) = true := by
  unfold isNonOrigEdge eOrig; dsimp only; rw [dif_pos i.isLt]; simp [h]

theorem extendFlow_feasible {f : Fin d.m → ℕ} (hf : d.Feasible f) :
    d.FeasibleStarZ (d.extendFlow f) ∧
    d.costStarInt (d.extendFlow f) = d.flowCost (fun e => (f e : ℤ)) ∧
    ∀ e : Fin d.mStar, d.isNonOrigEdge e = true → d.extendFlow f e = 0 := by
  have hzero : ∀ e : Fin d.mStar, d.isNonOrigEdge e = true → d.extendFlow f e = 0 := by
    intro e he; unfold isNonOrigEdge at he; unfold extendFlow
    split_ifs at he ⊢ with h1
    · simp only [decide_eq_true_eq] at he; have := hf.1 ⟨e.val, h1⟩; omega
    · rfl
  refine ⟨⟨?_, ?_⟩, ?_, hzero⟩
  · intro e; unfold extendFlow capStar
    split_ifs with h1 h2
    · exact ⟨Nat.cast_nonneg _, by exact_mod_cast hf.1 ⟨e.val, h1⟩⟩
    · have : f ⟨e.val, h1⟩ = 0 := by have := hf.1 ⟨e.val, h1⟩; omega
      simp [this]
    · exact ⟨le_rfl, Nat.cast_nonneg _⟩
  · intro v
    by_cases hv : v.val < d.n
    · have hv_eq : v = d.vOrig ⟨v.val, hv⟩ := Fin.ext rfl
      rw [hv_eq, d.graphStar_inflow_orig, d.demStar_vOrig, ← hf.2 ⟨v.val, hv⟩]
      simp only [extendFlow_eAuxIn, extendFlow_eAuxOut, add_zero, sub_zero, extendFlow_eOrig]
      unfold netIn
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hc : 0 < d.cap i
      · simp [hc]
      · have hf0 : f i = 0 := by have := hf.1 i; omega
        simp [hc, hf0]
    · have hv_eq : v = d.vStar := Fin.ext (by have := v.isLt; simp [nStar, vStar] at *; omega)
      subst hv_eq
      rw [d.graphStar_inflow_vStar, d.demStar_vStar]
      simp
  · unfold costStarInt flowCost
    rw [d.sum_mStar]
    simp only [extendFlow_eAuxIn, extendFlow_eAuxOut, mul_zero, Finset.sum_const_zero, add_zero,
      extendFlow_eOrig, costStar_eOrig]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hc : 0 < d.cap i
    · simp [hc]
    · have hf0 : f i = 0 := by have := hf.1 i; omega
      simp [hc, hf0]

theorem restrict_of_costStarInt_le {f : Fin d.mStar → ℤ} (hf : d.FeasibleStarZ f)
    (hcost : d.costStarInt f ≤ (d.m * d.U ^ 2 : ℤ)) :
    (∀ e : Fin d.mStar, d.isNonOrigEdge e = true → f e = 0) ∧
    d.Feasible (fun e => (f (d.eOrig e)).toNat) ∧
    d.flowCost (fun e => ((f (d.eOrig e)).toNat : ℤ)) = d.costStarInt f := by
  have hzero : ∀ e : Fin d.mStar, d.isNonOrigEdge e = true → f e = 0 := by
    intro e0 he0; by_contra hne
    have hf_pos : 1 ≤ f e0 := by have := (hf.1 e0).1; omega
    have hcost_e0 : d.costStar e0 = (d.Mbig : ℤ) := by
      unfold isNonOrigEdge at he0; unfold costStar
      split_ifs at he0 ⊢ with h1 h2
      · simp only [decide_eq_true_eq] at he0; omega
      · rfl
      · rfl
    have hsplit : d.costStarInt f =
        d.costStar e0 * f e0 + ∑ e ∈ Finset.univ.erase e0, d.costStar e * f e :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ e0)).symm
    have hterm : ∀ e : Fin d.mStar,
        (if e.val < d.m then -((d.U ^ 2 : ℕ) : ℤ) else 0) ≤ d.costStar e * f e := fun e => by
      have hfe0 : 0 ≤ f e := (hf.1 e).1
      have hfe_cap : f e ≤ (d.capStar e : ℤ) := (hf.1 e).2
      unfold costStar
      split_ifs with h1 h2
      · have hcap_eq : d.capStar e = d.cap ⟨e.val, h1⟩ := by unfold capStar; rw [dif_pos h1, if_pos h2]
        rw [hcap_eq] at hfe_cap
        have ⟨hc_lo, _⟩ := d.cost_bounds ⟨e.val, h1⟩
        have hfe_U : f e ≤ (d.U : ℤ) := hfe_cap.trans (by exact_mod_cast d.cap_le_U ⟨e.val, h1⟩)
        push_cast; nlinarith
      · have : (0 : ℤ) ≤ (d.Mbig : ℤ) * f e := mul_nonneg (Nat.cast_nonneg _) hfe0
        have : (0 : ℤ) ≤ ((d.U ^ 2 : ℕ) : ℤ) := Nat.cast_nonneg _; linarith
      · exact mul_nonneg (Nat.cast_nonneg _) hfe0
    have hrest : -(d.m * d.U ^ 2 : ℤ) ≤ ∑ e ∈ Finset.univ.erase e0, d.costStar e * f e := by
      have h1 : ∑ e ∈ Finset.univ.erase e0, (if e.val < d.m then -((d.U ^ 2 : ℕ) : ℤ) else 0) ≤
          ∑ e ∈ Finset.univ.erase e0, d.costStar e * f e := Finset.sum_le_sum fun e _ => hterm e
      have h2 : ∑ e : Fin d.mStar, (if e.val < d.m then -((d.U ^ 2 : ℕ) : ℤ) else 0) ≤
          ∑ e ∈ Finset.univ.erase e0, (if e.val < d.m then -((d.U ^ 2 : ℕ) : ℤ) else 0) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e0)]
        have : (if e0.val < d.m then -((d.U ^ 2 : ℕ) : ℤ) else 0) ≤ 0 := by
          split_ifs
          · have : (0 : ℤ) ≤ ((d.U ^ 2 : ℕ) : ℤ) := Nat.cast_nonneg _; linarith
          · exact le_rfl
        linarith
      have h3 : ∑ e : Fin d.mStar, (if e.val < d.m then -((d.U ^ 2 : ℕ) : ℤ) else 0) =
          -(d.m * d.U ^ 2 : ℤ) := by
        rw [d.sum_mStar]
        have ha : ∑ i : Fin d.m, (if (d.eOrig i).val < d.m then -((d.U ^ 2 : ℕ) : ℤ) else 0) =
            -(d.m * d.U ^ 2 : ℤ) := by
          have : ∑ i : Fin d.m, (if (d.eOrig i).val < d.m then -((d.U ^ 2 : ℕ) : ℤ) else 0) =
              ∑ _i : Fin d.m, -((d.U ^ 2 : ℕ) : ℤ) :=
            Finset.sum_congr rfl fun i _ => by simp [eOrig]
          rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
        have hb : ∑ i : Fin d.n, (if (d.eAuxIn i).val < d.m then -((d.U ^ 2 : ℕ) : ℤ) else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [eAuxIn]
        have hc : ∑ i : Fin d.n, (if (d.eAuxOut i).val < d.m then -((d.U ^ 2 : ℕ) : ℤ) else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [eAuxOut, show ¬ (d.m + d.n + i.val < d.m) by omega]
        rw [ha, hb, hc]; ring
      linarith
    have hMge : (d.Mbig : ℤ) ≤ d.costStar e0 * f e0 := by rw [hcost_e0]; nlinarith [Nat.zero_le d.Mbig]
    unfold Mbig at hMge; push_cast at hMge; linarith
  have htoNat : ∀ e : Fin d.m, ((f (d.eOrig e)).toNat : ℤ) = f (d.eOrig e) := fun e =>
    Int.toNat_of_nonneg (hf.1 (d.eOrig e)).1
  refine ⟨hzero, ⟨?_, ?_⟩, ?_⟩
  · intro e
    by_cases hc : 0 < d.cap e
    · have h0 := (hf.1 (d.eOrig e)).1
      have hcap := (hf.1 (d.eOrig e)).2
      rw [d.capStar_eOrig, if_pos hc] at hcap
      exact Int.toNat_le.mpr hcap
    · have h0 := hzero (d.eOrig e) (d.isNonOrigEdge_eOrig_of_zero (by omega))
      simp [h0]
  · intro v
    have hbal := hf.2 (d.vOrig v)
    rw [d.graphStar_inflow_orig, d.demStar_vOrig, hzero (d.eAuxIn v) (d.isNonOrigEdge_eAuxIn v),
      hzero (d.eAuxOut v) (d.isNonOrigEdge_eAuxOut v), add_zero, sub_zero] at hbal
    rw [← hbal]; unfold netIn
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only; rw [htoNat i]
    by_cases hc : 0 < d.cap i
    · simp [hc]
    · have h0 := hzero (d.eOrig i) (d.isNonOrigEdge_eOrig_of_zero (by omega))
      simp [hc, h0]
  · unfold flowCost costStarInt
    rw [d.sum_mStar]
    have haux1 : ∑ i : Fin d.n, d.costStar (d.eAuxIn i) * f (d.eAuxIn i) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hzero _ (d.isNonOrigEdge_eAuxIn i), mul_zero]
    have haux2 : ∑ i : Fin d.n, d.costStar (d.eAuxOut i) * f (d.eAuxOut i) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hzero _ (d.isNonOrigEdge_eAuxOut i), mul_zero]
    rw [haux1, haux2, add_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only; rw [htoNat i, d.costStar_eOrig]
    by_cases hc : 0 < d.cap i
    · simp [hc]
    · have h0 := hzero (d.eOrig i) (d.isNonOrigEdge_eOrig_of_zero (by omega))
      simp [h0]

/-! ## 4. Potential shift, clamping to `[-Mbig, Mbig]`, and fixed-grid rounding -/

theorem dualStar_shift (hsum : ∑ v : Fin d.n, d.dem v = 0)
    (p : Fin d.nStar → ℝ) (c : ℝ) :
    d.dualStar (fun v => p v - c) = d.dualStar p := by
  unfold dualStar
  congr 1
  · have hdem : ∑ v : Fin d.nStar, (d.demStar v : ℝ) = 0 := by
      rw [d.sum_nStar]; simp only [demStar_vStar, Int.cast_zero, add_zero, demStar_vOrig]
      exact_mod_cast hsum
    have hrew : ∑ v : Fin d.nStar, (p v - c) * (d.demStar v : ℝ) =
        (∑ v : Fin d.nStar, p v * (d.demStar v : ℝ)) - c * ∑ v : Fin d.nStar, (d.demStar v : ℝ) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hrew, hdem, mul_zero, sub_zero]
  · refine Finset.sum_congr rfl fun e _ => by ring_nf

noncomputable def clampPot (p : Fin d.nStar → ℝ) : Fin d.nStar → ℝ := fun v =>
  if v = d.vStar then 0 else max (-(d.Mbig : ℝ)) (min (d.Mbig : ℝ) (p v))

private lemma min_zero_lipschitz (a b : ℝ) : min 0 b - min 0 a ≤ |b - a| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [min_eq_left ha, min_eq_left hb, sub_self]; exact abs_nonneg _
  · rw [min_eq_left ha, min_eq_right hb]; linarith [neg_le_abs (b - a)]
  · rw [min_eq_right ha, min_eq_left hb]; linarith [le_abs_self (b - a)]
  · rw [min_eq_right ha, min_eq_right hb]; exact le_abs_self (b - a)

private lemma sum_if_orig_const (c : ℝ) :
    ∑ e : Fin d.mStar, (if e.val < d.m then c else 0) = (d.m : ℝ) * c := by
  rw [d.sum_mStar]
  have ha : ∑ i : Fin d.m, (if (d.eOrig i).val < d.m then c else 0) = (d.m : ℝ) * c := by
    have : ∑ i : Fin d.m, (if (d.eOrig i).val < d.m then c else 0) = ∑ _i : Fin d.m, c :=
      Finset.sum_congr rfl fun i _ => by simp [eOrig]
    rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hb : ∑ i : Fin d.n, (if (d.eAuxIn i).val < d.m then c else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [eAuxIn]
  have hc : ∑ i : Fin d.n, (if (d.eAuxOut i).val < d.m then c else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [eAuxOut, show ¬ (d.m + d.n + i.val < d.m) by omega]
  rw [ha, hb, hc]; ring

private lemma dualStar_clamp_single (p : Fin d.nStar → ℝ) (hvStar : p d.vStar = 0)
    (v0 : Fin d.n) :
    let p' : Fin d.nStar → ℝ := fun v =>
      if v = d.vOrig v0 then max (-(d.Mbig : ℝ)) (min (d.Mbig : ℝ) (p (d.vOrig v0))) else p v
    d.dualStar p ≤ d.dualStar p' := by
  intro p'
  have hMnn : (0 : ℝ) ≤ d.Mbig := Nat.cast_nonneg _
  have hdem_abs : |(d.dem v0 : ℝ)| ≤ (d.U : ℝ) := by
    have ⟨hlo, hhi⟩ := d.dem_bounds v0
    exact abs_le.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  by_cases hgt : (d.Mbig : ℝ) < p (d.vOrig v0)
  · have hp'_val : p' (d.vOrig v0) = (d.Mbig : ℝ) := by
      simp [p', min_eq_left hgt.le, max_eq_right (by linarith : -(d.Mbig : ℝ) ≤ d.Mbig)]
    set Δ : ℝ := p (d.vOrig v0) - d.Mbig
    have hΔpos : 0 < Δ := by linarith
    have hdem_diff : (∑ v : Fin d.nStar, p v * (d.demStar v : ℝ)) -
        (∑ v : Fin d.nStar, p' v * (d.demStar v : ℝ)) ≤ Δ * (d.U : ℝ) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (d.vOrig v0)]
      · rw [hp'_val, d.demStar_vOrig]
        have : p (d.vOrig v0) * (d.dem v0 : ℝ) - (d.Mbig : ℝ) * (d.dem v0 : ℝ) = Δ * (d.dem v0 : ℝ) := by
          dsimp only [Δ]; ring
        rw [this]
        exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hdem_abs) hΔpos.le
      · intro v _ hne; simp [p', hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have heIn_gain : (d.capStar (d.eAuxIn v0) : ℝ) *
          min 0 ((d.costStar (d.eAuxIn v0) : ℝ) + p (d.tailStar (d.eAuxIn v0)) - p (d.headStar (d.eAuxIn v0))) -
        (d.capStar (d.eAuxIn v0) : ℝ) *
          min 0 ((d.costStar (d.eAuxIn v0) : ℝ) + p' (d.tailStar (d.eAuxIn v0)) - p' (d.headStar (d.eAuxIn v0))) =
        -(Δ * (d.Cstar : ℝ)) := by
      simp only [tailStar_eAuxIn, headStar_eAuxIn, capStar_eAuxIn, costStar_eAuxIn, Int.cast_natCast,
        hvStar, show p' d.vStar = 0 by simp [p', hvStar], hp'_val, add_zero, sub_self, min_self,
        mul_zero, sub_zero]
      rw [min_eq_right (by linarith)]; dsimp only [Δ]; ring
    have hother : ∀ e ∈ Finset.univ.erase (d.eAuxIn v0),
        (d.capStar e : ℝ) * min 0 ((d.costStar e : ℝ) + p (d.tailStar e) - p (d.headStar e)) -
        (d.capStar e : ℝ) * min 0 ((d.costStar e : ℝ) + p' (d.tailStar e) - p' (d.headStar e)) ≤
        if e.val < d.m then 2 * Δ * (d.U : ℝ) else 0 := by
      intro e he
      have hne_eIn : e ≠ d.eAuxIn v0 := (Finset.mem_erase.mp he).1
      by_cases h1 : e.val < d.m
      · rw [if_pos h1]
        have he_eq : e = d.eOrig ⟨e.val, h1⟩ := Fin.ext rfl
        rw [he_eq]
        by_cases hcap0 : 0 < d.cap ⟨e.val, h1⟩
        · have hcap_le : (d.capStar (d.eOrig ⟨e.val, h1⟩) : ℝ) ≤ (d.U : ℝ) := by
            rw [d.capStar_eOrig, if_pos hcap0]; exact_mod_cast d.cap_le_U ⟨e.val, h1⟩
          have hdiff : ∀ v : Fin d.nStar, |p v - p' v| ≤ Δ := fun v => by
            by_cases hv : v = d.vOrig v0
            · subst hv; rw [hp'_val, abs_of_pos hΔpos]
            · simp [p', hv, hΔpos.le]
          have harg : |((d.costStar (d.eOrig ⟨e.val, h1⟩) : ℝ) + p (d.tailStar (d.eOrig ⟨e.val, h1⟩)) -
                p (d.headStar (d.eOrig ⟨e.val, h1⟩))) -
              ((d.costStar (d.eOrig ⟨e.val, h1⟩) : ℝ) + p' (d.tailStar (d.eOrig ⟨e.val, h1⟩)) -
                p' (d.headStar (d.eOrig ⟨e.val, h1⟩)))| ≤ 2 * Δ := by
            have hrew : ((d.costStar (d.eOrig ⟨e.val, h1⟩) : ℝ) + p (d.tailStar (d.eOrig ⟨e.val, h1⟩)) -
                  p (d.headStar (d.eOrig ⟨e.val, h1⟩))) -
                ((d.costStar (d.eOrig ⟨e.val, h1⟩) : ℝ) + p' (d.tailStar (d.eOrig ⟨e.val, h1⟩)) -
                  p' (d.headStar (d.eOrig ⟨e.val, h1⟩))) =
                (p (d.tailStar (d.eOrig ⟨e.val, h1⟩)) - p' (d.tailStar (d.eOrig ⟨e.val, h1⟩))) -
                (p (d.headStar (d.eOrig ⟨e.val, h1⟩)) - p' (d.headStar (d.eOrig ⟨e.val, h1⟩))) := by ring
            rw [hrew]
            exact (abs_sub _ _).trans (by
              linarith [hdiff (d.tailStar (d.eOrig ⟨e.val, h1⟩)), hdiff (d.headStar (d.eOrig ⟨e.val, h1⟩))])
          have hlip := (min_zero_lipschitz _ _).trans harg
          have hmul := mul_le_mul_of_nonneg_left hlip (Nat.cast_nonneg (d.capStar (d.eOrig ⟨e.val, h1⟩)))
          nlinarith
        · simp [hcap0]; positivity
      · rw [if_neg h1]
        by_cases h2 : e.val < d.m + d.n
        · have he_eq : e = d.eAuxIn ⟨e.val - d.m, by omega⟩ := Fin.ext (by simp [eAuxIn]; omega)
          rw [he_eq] at hne_eIn ⊢
          have hvne : (⟨e.val - d.m, by omega⟩ : Fin d.n) ≠ v0 := fun h => hne_eIn (by rw [h])
          simp only [tailStar_eAuxIn, headStar_eAuxIn]
          rw [show p' d.vStar = p d.vStar by simp [p'],
            show p' (d.vOrig ⟨e.val - d.m, by omega⟩) = p (d.vOrig ⟨e.val - d.m, by omega⟩) by simp [p', hvne],
            sub_self]
        · have hvlt : e.val - (d.m + d.n) < d.n := by have := e.isLt; simp [mStar] at *; omega
          have he_eq : e = d.eAuxOut ⟨e.val - (d.m + d.n), hvlt⟩ := Fin.ext (by simp [eAuxOut]; omega)
          rw [he_eq]; simp only [tailStar_eAuxOut, headStar_eAuxOut, costStar_eAuxOut, Int.cast_natCast]
          by_cases ht : (⟨e.val - (d.m + d.n), hvlt⟩ : Fin d.n) = v0
          · rw [ht, hvStar, show p' d.vStar = 0 by simp [p', hvStar], hp'_val, sub_zero, sub_zero,
              min_eq_left (by linarith), min_eq_left (by linarith)]; simp
          · rw [show p' d.vStar = p d.vStar by simp [p'],
              show p' (d.vOrig ⟨e.val - (d.m + d.n), hvlt⟩) = p (d.vOrig ⟨e.val - (d.m + d.n), hvlt⟩) by
                simp [p', ht], sub_self]
    have hsum_edges : (∑ e : Fin d.mStar,
        (d.capStar e : ℝ) * min 0 ((d.costStar e : ℝ) + p (d.tailStar e) - p (d.headStar e))) -
        (∑ e : Fin d.mStar,
        (d.capStar e : ℝ) * min 0 ((d.costStar e : ℝ) + p' (d.tailStar e) - p' (d.headStar e))) ≤
        -(Δ * (d.Cstar : ℝ)) + (d.m : ℝ) * (2 * Δ * (d.U : ℝ)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ (d.eAuxIn v0)), heIn_gain]
      have h1 := Finset.sum_le_sum hother
      have h2 : ∑ e ∈ Finset.univ.erase (d.eAuxIn v0), (if e.val < d.m then 2 * Δ * (d.U : ℝ) else 0) ≤
          ∑ e : Fin d.mStar, (if e.val < d.m then 2 * Δ * (d.U : ℝ) else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _ => by split_ifs <;> positivity)
      rw [d.sum_if_orig_const] at h2; linarith
    have hCstar : (2 * d.m + 1) * (d.U : ℝ) ≤ (d.Cstar : ℝ) := by
      unfold Cstar; push_cast; nlinarith [Nat.zero_le d.n, Nat.zero_le d.U]
    unfold dualStar; nlinarith
  · by_cases hlt : p (d.vOrig v0) < -(d.Mbig : ℝ)
    · have hp'_val : p' (d.vOrig v0) = -(d.Mbig : ℝ) := by
        simp [p', min_eq_right (by linarith : p (d.vOrig v0) ≤ d.Mbig), max_eq_left hlt.le]
      set Δ : ℝ := -(d.Mbig : ℝ) - p (d.vOrig v0)
      have hΔpos : 0 < Δ := by linarith
      have hdem_diff : (∑ v : Fin d.nStar, p v * (d.demStar v : ℝ)) -
          (∑ v : Fin d.nStar, p' v * (d.demStar v : ℝ)) ≤ Δ * (d.U : ℝ) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (d.vOrig v0)]
        · rw [hp'_val, d.demStar_vOrig]
          have : p (d.vOrig v0) * (d.dem v0 : ℝ) - -(d.Mbig : ℝ) * (d.dem v0 : ℝ) = Δ * (-(d.dem v0 : ℝ)) := by
            dsimp only [Δ]; ring
          rw [this]
          exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hdem_abs) hΔpos.le
        · intro v _ hne; simp [p', hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have heOut_gain : (d.capStar (d.eAuxOut v0) : ℝ) *
            min 0 ((d.costStar (d.eAuxOut v0) : ℝ) + p (d.tailStar (d.eAuxOut v0)) - p (d.headStar (d.eAuxOut v0))) -
          (d.capStar (d.eAuxOut v0) : ℝ) *
            min 0 ((d.costStar (d.eAuxOut v0) : ℝ) + p' (d.tailStar (d.eAuxOut v0)) - p' (d.headStar (d.eAuxOut v0))) =
          -(Δ * (d.Cstar : ℝ)) := by
        simp only [tailStar_eAuxOut, headStar_eAuxOut, capStar_eAuxOut, costStar_eAuxOut, Int.cast_natCast,
          hvStar, show p' d.vStar = 0 by simp [p', hvStar], hp'_val, sub_zero, add_neg_cancel,
          min_self, mul_zero]
        rw [min_eq_right (by linarith)]; dsimp only [Δ]; ring
      have hother : ∀ e ∈ Finset.univ.erase (d.eAuxOut v0),
          (d.capStar e : ℝ) * min 0 ((d.costStar e : ℝ) + p (d.tailStar e) - p (d.headStar e)) -
          (d.capStar e : ℝ) * min 0 ((d.costStar e : ℝ) + p' (d.tailStar e) - p' (d.headStar e)) ≤
          if e.val < d.m then 2 * Δ * (d.U : ℝ) else 0 := by
        intro e he
        have hne_eOut : e ≠ d.eAuxOut v0 := (Finset.mem_erase.mp he).1
        by_cases h1 : e.val < d.m
        · rw [if_pos h1]
          have he_eq : e = d.eOrig ⟨e.val, h1⟩ := Fin.ext rfl
          rw [he_eq]
          by_cases hcap0 : 0 < d.cap ⟨e.val, h1⟩
          · have hcap_le : (d.capStar (d.eOrig ⟨e.val, h1⟩) : ℝ) ≤ (d.U : ℝ) := by
              rw [d.capStar_eOrig, if_pos hcap0]; exact_mod_cast d.cap_le_U ⟨e.val, h1⟩
            have hdiff : ∀ v : Fin d.nStar, |p v - p' v| ≤ Δ := fun v => by
              by_cases hv : v = d.vOrig v0
              · subst hv; rw [hp'_val, show p (d.vOrig v0) - -(d.Mbig : ℝ) = -Δ by dsimp only [Δ]; ring,
                  abs_neg, abs_of_pos hΔpos]
              · simp [p', hv, hΔpos.le]
            have harg : |((d.costStar (d.eOrig ⟨e.val, h1⟩) : ℝ) + p (d.tailStar (d.eOrig ⟨e.val, h1⟩)) -
                  p (d.headStar (d.eOrig ⟨e.val, h1⟩))) -
                ((d.costStar (d.eOrig ⟨e.val, h1⟩) : ℝ) + p' (d.tailStar (d.eOrig ⟨e.val, h1⟩)) -
                  p' (d.headStar (d.eOrig ⟨e.val, h1⟩)))| ≤ 2 * Δ := by
              have hrew : ((d.costStar (d.eOrig ⟨e.val, h1⟩) : ℝ) + p (d.tailStar (d.eOrig ⟨e.val, h1⟩)) -
                    p (d.headStar (d.eOrig ⟨e.val, h1⟩))) -
                  ((d.costStar (d.eOrig ⟨e.val, h1⟩) : ℝ) + p' (d.tailStar (d.eOrig ⟨e.val, h1⟩)) -
                    p' (d.headStar (d.eOrig ⟨e.val, h1⟩))) =
                  (p (d.tailStar (d.eOrig ⟨e.val, h1⟩)) - p' (d.tailStar (d.eOrig ⟨e.val, h1⟩))) -
                  (p (d.headStar (d.eOrig ⟨e.val, h1⟩)) - p' (d.headStar (d.eOrig ⟨e.val, h1⟩))) := by ring
              rw [hrew]
              exact (abs_sub _ _).trans (by
                linarith [hdiff (d.tailStar (d.eOrig ⟨e.val, h1⟩)), hdiff (d.headStar (d.eOrig ⟨e.val, h1⟩))])
            have hlip := (min_zero_lipschitz _ _).trans harg
            have hmul := mul_le_mul_of_nonneg_left hlip (Nat.cast_nonneg (d.capStar (d.eOrig ⟨e.val, h1⟩)))
            nlinarith
          · simp [hcap0]; positivity
        · rw [if_neg h1]
          by_cases h2 : e.val < d.m + d.n
          · have he_eq : e = d.eAuxIn ⟨e.val - d.m, by omega⟩ := Fin.ext (by simp [eAuxIn]; omega)
            rw [he_eq]; simp only [tailStar_eAuxIn, headStar_eAuxIn, costStar_eAuxIn, Int.cast_natCast]
            by_cases hh : (⟨e.val - d.m, by omega⟩ : Fin d.n) = v0
            · rw [hh, hvStar, show p' d.vStar = 0 by simp [p', hvStar], hp'_val]
              simp only [add_zero, sub_neg_eq_add]
              rw [min_eq_left (by linarith), min_eq_left (by linarith)]; simp
            · rw [show p' d.vStar = p d.vStar by simp [p'],
                show p' (d.vOrig ⟨e.val - d.m, by omega⟩) = p (d.vOrig ⟨e.val - d.m, by omega⟩) by
                  simp [p', hh], sub_self]
          · have hvlt : e.val - (d.m + d.n) < d.n := by have := e.isLt; simp [mStar] at *; omega
            have he_eq : e = d.eAuxOut ⟨e.val - (d.m + d.n), hvlt⟩ := Fin.ext (by simp [eAuxOut]; omega)
            rw [he_eq] at hne_eOut ⊢
            have hvne : (⟨e.val - (d.m + d.n), hvlt⟩ : Fin d.n) ≠ v0 := fun h => hne_eOut (by rw [h])
            simp only [tailStar_eAuxOut, headStar_eAuxOut]
            rw [show p' d.vStar = p d.vStar by simp [p'],
              show p' (d.vOrig ⟨e.val - (d.m + d.n), hvlt⟩) = p (d.vOrig ⟨e.val - (d.m + d.n), hvlt⟩) by
                simp [p', hvne], sub_self]
      have hsum_edges : (∑ e : Fin d.mStar,
          (d.capStar e : ℝ) * min 0 ((d.costStar e : ℝ) + p (d.tailStar e) - p (d.headStar e))) -
          (∑ e : Fin d.mStar,
          (d.capStar e : ℝ) * min 0 ((d.costStar e : ℝ) + p' (d.tailStar e) - p' (d.headStar e))) ≤
          -(Δ * (d.Cstar : ℝ)) + (d.m : ℝ) * (2 * Δ * (d.U : ℝ)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ (d.eAuxOut v0)), heOut_gain]
        have h1 := Finset.sum_le_sum hother
        have h2 : ∑ e ∈ Finset.univ.erase (d.eAuxOut v0), (if e.val < d.m then 2 * Δ * (d.U : ℝ) else 0) ≤
            ∑ e : Fin d.mStar, (if e.val < d.m then 2 * Δ * (d.U : ℝ) else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun _ _ _ => by split_ifs <;> positivity)
        rw [d.sum_if_orig_const] at h2; linarith
      have hCstar : (2 * d.m + 1) * (d.U : ℝ) ≤ (d.Cstar : ℝ) := by
        unfold Cstar; push_cast; nlinarith [Nat.zero_le d.n, Nat.zero_le d.U]
      unfold dualStar; nlinarith
    · have hp'_eq : p' = p := by
        funext v; dsimp only [p']; split_ifs with hv
        · subst hv; rw [min_eq_right (le_of_not_gt hgt), max_eq_right (le_of_not_gt hlt)]
        · rfl
      rw [hp'_eq]

theorem dualStar_clampPot_ge (hsum : ∑ v : Fin d.n, d.dem v = 0) (p : Fin d.nStar → ℝ) :
    d.dualStar p ≤ d.dualStar (d.clampPot (fun v => p v - p d.vStar)) := by
  let q : Fin d.nStar → ℝ := fun v => p v - p d.vStar
  have hq0 : q d.vStar = 0 := sub_self _
  rw [(d.dualStar_shift hsum p (p d.vStar)).symm]
  suffices h : ∀ k (hk : k ≤ d.n),
      d.dualStar q ≤ d.dualStar (fun v =>
        if v.val < k then max (-(d.Mbig : ℝ)) (min (d.Mbig : ℝ) (q v)) else q v) by
    have hfin := h d.n le_rfl
    have heq : (fun v : Fin d.nStar =>
        if v.val < d.n then max (-(d.Mbig : ℝ)) (min (d.Mbig : ℝ) (q v)) else q v) =
        d.clampPot q := by
      funext v; unfold clampPot; by_cases hv : v = d.vStar
      · subst hv; simp [vStar, q]
      · have hlt : v.val < d.n := by
          have hv1 := v.isLt; unfold nStar at hv1
          have hv2 : v.val ≠ d.n := fun h => hv (Fin.ext h)
          omega
        simp [hv, hlt]
    rwa [heq] at hfin
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    let pk : Fin d.nStar → ℝ := fun v =>
      if v.val < k then max (-(d.Mbig : ℝ)) (min (d.Mbig : ℝ) (q v)) else q v
    have hpk0 : pk d.vStar = 0 := by simp [pk, vStar, q, show ¬ (d.n < k) by omega]
    have hstep := d.dualStar_clamp_single pk hpk0 ⟨k, by omega⟩
    have heq : (fun v : Fin d.nStar =>
        if v = d.vOrig ⟨k, by omega⟩ then
          max (-(d.Mbig : ℝ)) (min (d.Mbig : ℝ) (pk (d.vOrig ⟨k, by omega⟩)))
        else pk v) =
        (fun v : Fin d.nStar =>
          if v.val < k + 1 then max (-(d.Mbig : ℝ)) (min (d.Mbig : ℝ) (q v)) else q v) := by
      funext v
      by_cases hv : v = d.vOrig ⟨k, by omega⟩
      · subst hv; simp [pk, vOrig]
      · have hne : v.val ≠ k := fun h => hv (Fin.ext h)
        by_cases hlt : v.val < k
        · simp [hv, pk, hlt, show v.val < k + 1 by omega]
        · simp [hv, pk, hlt, show ¬ (v.val < k + 1) by omega]
    rw [heq] at hstep
    exact (ih (by omega)).trans hstep

def Qp : ℕ := 64 * (d.n * d.U + 2 * d.mStar * d.Cstar + 1)
theorem Qp_pos : 1 ≤ d.Qp := by unfold Qp; omega

theorem dualStar_round_ge (p p' : Fin d.nStar → ℝ)
    (hdiff : ∀ v : Fin d.nStar, |p v - p' v| ≤ 1 / (d.Qp : ℝ)) :
    d.dualStar p - 1 / 64 ≤ d.dualStar p' := by
  have hQp_pos : (0 : ℝ) < d.Qp := by exact_mod_cast d.Qp_pos
  have hdem : (∑ v : Fin d.nStar, p v * (d.demStar v : ℝ)) -
      (∑ v : Fin d.nStar, p' v * (d.demStar v : ℝ)) ≤ (d.n * d.U : ℝ) / d.Qp := by
    rw [← Finset.sum_sub_distrib, d.sum_nStar]
    simp only [demStar_vStar, Int.cast_zero, mul_zero, sub_self, add_zero, demStar_vOrig]
    calc ∑ v : Fin d.n, _ ≤ ∑ _v : Fin d.n, (d.U : ℝ) / d.Qp := by
          refine Finset.sum_le_sum fun v _ => ?_
          have ⟨hlo, hhi⟩ := d.dem_bounds v
          have hdu : |(d.dem v : ℝ)| ≤ (d.U : ℝ) := abs_le.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
          have hrew : p (d.vOrig v) * (d.dem v : ℝ) - p' (d.vOrig v) * (d.dem v : ℝ) =
              (p (d.vOrig v) - p' (d.vOrig v)) * (d.dem v : ℝ) := by ring
          rw [hrew]
          calc _ ≤ |_| := le_abs_self _
            _ = |_| * |_| := abs_mul _ _
            _ ≤ (1 / (d.Qp : ℝ)) * (d.U : ℝ) :=
                mul_le_mul (hdiff (d.vOrig v)) hdu (abs_nonneg _) (by positivity)
            _ = (d.U : ℝ) / d.Qp := by ring
      _ = (d.n * d.U : ℝ) / d.Qp := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hedges : (∑ e : Fin d.mStar,
      (d.capStar e : ℝ) * min 0 ((d.costStar e : ℝ) + p (d.tailStar e) - p (d.headStar e))) -
      (∑ e : Fin d.mStar,
      (d.capStar e : ℝ) * min 0 ((d.costStar e : ℝ) + p' (d.tailStar e) - p' (d.headStar e))) ≤
      (2 * d.mStar * d.Cstar : ℝ) / d.Qp := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ e : Fin d.mStar, _ ≤ ∑ _e : Fin d.mStar, (2 * (d.Cstar : ℝ)) / d.Qp := by
          refine Finset.sum_le_sum fun e _ => ?_
          have harg : |((d.costStar e : ℝ) + p (d.tailStar e) - p (d.headStar e)) -
              ((d.costStar e : ℝ) + p' (d.tailStar e) - p' (d.headStar e))| ≤ 2 / (d.Qp : ℝ) := by
            have hrew : ((d.costStar e : ℝ) + p (d.tailStar e) - p (d.headStar e)) -
                ((d.costStar e : ℝ) + p' (d.tailStar e) - p' (d.headStar e)) =
                (p (d.tailStar e) - p' (d.tailStar e)) - (p (d.headStar e) - p' (d.headStar e)) := by ring
            rw [hrew]
            have h2q : 1 / (d.Qp : ℝ) + 1 / (d.Qp : ℝ) = 2 / (d.Qp : ℝ) := by ring
            exact (abs_sub _ _).trans (by linarith [hdiff (d.tailStar e), hdiff (d.headStar e)])
          have hlip := (min_zero_lipschitz _ _).trans harg
          have hcap : (d.capStar e : ℝ) ≤ (d.Cstar : ℝ) := by exact_mod_cast d.capStar_le_Cstar e
          have h1 : (d.capStar e : ℝ) * (min 0 ((d.costStar e : ℝ) + p (d.tailStar e) - p (d.headStar e)) -
              min 0 ((d.costStar e : ℝ) + p' (d.tailStar e) - p' (d.headStar e))) ≤
              (d.capStar e : ℝ) * (2 / (d.Qp : ℝ)) :=
            mul_le_mul_of_nonneg_left hlip (Nat.cast_nonneg _)
          have h2 : (d.capStar e : ℝ) * (2 / (d.Qp : ℝ)) ≤ (d.Cstar : ℝ) * (2 / (d.Qp : ℝ)) :=
            mul_le_mul_of_nonneg_right hcap (by positivity)
          linarith [show (d.Cstar : ℝ) * (2 / (d.Qp : ℝ)) = 2 * (d.Cstar : ℝ) / d.Qp by ring]
      _ = (2 * d.mStar * d.Cstar : ℝ) / d.Qp := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hfrac : ((d.n * d.U : ℝ) + (2 * d.mStar * d.Cstar : ℝ)) / d.Qp ≤ 1 / 64 := by
    rw [div_le_div_iff₀ hQp_pos (by norm_num : (0 : ℝ) < 64)]
    unfold Qp; push_cast; linarith
  have hsum_add : (d.n * d.U : ℝ) / d.Qp + (2 * d.mStar * d.Cstar : ℝ) / d.Qp =
      ((d.n * d.U : ℝ) + (2 * d.mStar * d.Cstar : ℝ)) / d.Qp := by ring
  unfold dualStar; linarith

/-! ## 5. Step 3: Fixed-grid `MinCostInput` construction & golden boosting identity -/

def Qf : ℕ := 4 * (d.m + 2) * (d.mStar + 1)

theorem Qf_ge_two : 2 ≤ d.Qf := by
  unfold Qf; nlinarith [Nat.zero_le d.m, Nat.zero_le d.mStar]

def Usub : ℕ := d.Qp * d.Qf * (3 * d.mStar * d.Mbig * d.Cstar + 16)

theorem Usub_ge_16 : 16 ≤ d.Usub := by
  have h1 := d.Qp_pos; have h2 := d.Qf_ge_two
  have h12 : 1 ≤ d.Qp * d.Qf := Nat.mul_pos h1 (by omega)
  unfold Usub; nlinarith [Nat.zero_le (3 * d.mStar * d.Mbig * d.Cstar)]

def origStartVal (f : Fin d.mStar → ℤ) (e : Fin d.m) : ℤ :=
  if 0 < d.cap e then
    let fe := f (d.eOrig e)
    if fe = 0 then 1
    else if fe = (d.cap e : ℤ) then (d.Qf : ℤ) * (d.cap e : ℤ) - 1
    else (d.Qf : ℤ) * fe
  else 1

def origShiftVal (f : Fin d.mStar → ℤ) (e : Fin d.m) : ℤ :=
  if 0 < d.cap e then d.origStartVal f e - (d.Qf : ℤ) * f (d.eOrig e) else 0

def startDelta (f : Fin d.mStar → ℤ) (v : Fin d.n) : ℤ :=
  ∑ e : Fin d.m, ((if d.head e = v then d.origShiftVal f e else 0) -
    (if d.tail e = v then d.origShiftVal f e else 0))

def interiorStartNum (f : Fin d.mStar → ℤ) (e : Fin d.mStar) : ℤ :=
  if h1 : e.val < d.m then d.origStartVal f ⟨e.val, h1⟩
  else if h2 : e.val < d.m + d.n then (d.m + 1 : ℤ) + max 0 (-d.startDelta f ⟨e.val - d.m, by omega⟩)
  else (d.m + 1 : ℤ) + max 0 (d.startDelta f ⟨e.val - (d.m + d.n), by have := e.isLt; simp [mStar] at *; omega⟩)

@[simp] lemma interiorStartNum_eOrig (f : Fin d.mStar → ℤ) (i : Fin d.m) :
    d.interiorStartNum f (d.eOrig i) = d.origStartVal f i := by
  unfold interiorStartNum eOrig; dsimp only; rw [dif_pos i.isLt]

@[simp] lemma interiorStartNum_eAuxIn (f : Fin d.mStar → ℤ) (v : Fin d.n) :
    d.interiorStartNum f (d.eAuxIn v) = (d.m + 1 : ℤ) + max 0 (-d.startDelta f v) := by
  unfold interiorStartNum eAuxIn; dsimp only; rw [dif_neg (by omega), dif_pos (by omega)]; simp

@[simp] lemma interiorStartNum_eAuxOut (f : Fin d.mStar → ℤ) (v : Fin d.n) :
    d.interiorStartNum f (d.eAuxOut v) = (d.m + 1 : ℤ) + max 0 (d.startDelta f v) := by
  unfold interiorStartNum eAuxOut; dsimp only; rw [dif_neg (by omega), dif_neg (by omega)]; simp

def reducedCostNum (P : Fin d.nStar → ℤ) (e : Fin d.mStar) : ℤ :=
  (d.Qp : ℤ) * d.costStar e + P (d.tailStar e) - P (d.headStar e)

def boostMinCostData (f : Fin d.mStar → ℤ) (P : Fin d.nStar → ℤ) : MinCostData where
  n := d.nStar
  m := d.mStar
  U := d.Usub
  eps := d.Usub / 4
  delta := 1
  tail := d.tailStar
  head := d.headStar
  lower _ := 0
  upper e := (d.Usub : ℤ) * (d.capStar e : ℤ)
  start e := ((d.Usub / d.Qf : ℕ) : ℤ) * d.interiorStartNum f e
  demand v := (d.Usub : ℤ) * d.demStar v
  cost e := ((d.Usub / d.Qp : ℕ) : ℤ) * d.reducedCostNum P e

theorem Usub_mul_Qf : (d.Usub / d.Qf) * d.Qf = d.Usub := by
  unfold Usub
  rw [show d.Qp * d.Qf * (3 * d.mStar * d.Mbig * d.Cstar + 16) =
    (d.Qp * (3 * d.mStar * d.Mbig * d.Cstar + 16)) * d.Qf by ring]
  exact Nat.div_mul_cancel (Nat.dvd_mul_left _ _)

theorem Usub_mul_Qp : (d.Usub / d.Qp) * d.Qp = d.Usub := by
  unfold Usub
  rw [show d.Qp * d.Qf * (3 * d.mStar * d.Mbig * d.Cstar + 16) =
    (d.Qf * (3 * d.mStar * d.Mbig * d.Cstar + 16)) * d.Qp by ring]
  exact Nat.div_mul_cancel (Nat.dvd_mul_left _ _)

set_option maxHeartbeats 600000 in
theorem boostMinCostData_valid {f : Fin d.mStar → ℤ} (hf : d.FeasibleStarZ f)
    (hzero : ∀ e : Fin d.mStar, d.isNonOrigEdge e = true → f e = 0)
    {P : Fin d.nStar → ℤ} (hP : ∀ v : Fin d.nStar, (P v).natAbs ≤ d.Mbig * d.Qp) :
    (d.boostMinCostData f P).Valid := by
  have hUsub16 := d.Usub_ge_16
  have hQp1 := d.Qp_pos
  have hQf2 := d.Qf_ge_two
  have hUsub_pos_Q : 0 < d.Usub / d.Qf := by have := d.Usub_mul_Qf; nlinarith
  have hCstar_le_Usub : d.Cstar ≤ d.Usub := by
    have h1 : 1 ≤ d.Qp * d.Qf := Nat.mul_pos hQp1 (by omega)
    have hM1 : 1 ≤ d.Mbig := by unfold Mbig; omega
    by_cases hm0 : d.mStar = 0
    · unfold mStar at hm0
      have hm : d.m = 0 := by omega
      have hn : d.n = 0 := by omega
      have hUeq : d.U = 1 := by
        have h1' : Finset.univ.sup d.cap = 0 :=
          Nat.eq_zero_of_le_zero (Finset.sup_le fun e _ => Fin.elim0 (hm ▸ e))
        have h2' : (Finset.univ.sup fun e => (d.cost e).natAbs) = 0 :=
          Nat.eq_zero_of_le_zero (Finset.sup_le fun e _ => Fin.elim0 (hm ▸ e))
        have h3' : (Finset.univ.sup fun v => (d.dem v).natAbs) = 0 :=
          Nat.eq_zero_of_le_zero (Finset.sup_le fun v _ => Fin.elim0 (hn ▸ v))
        unfold U; rw [h1', h2', h3']; decide
      have hCeq : d.Cstar = 4 := by unfold Cstar; rw [hm, hn, hUeq]
      omega
    · unfold Usub
      have : d.Cstar ≤ 3 * d.mStar * d.Mbig * d.Cstar + 16 := by
        have hm1 : 1 ≤ d.mStar := by omega
        have h3 : 1 ≤ 3 * d.mStar * d.Mbig := by nlinarith
        nlinarith
      nlinarith
  have hMbig3_le_Usub : 3 * d.Mbig ≤ d.Usub := by
    have h1 : 1 ≤ d.Qp * d.Qf := Nat.mul_pos hQp1 (by omega)
    have hC1 : 1 ≤ d.Cstar := by unfold Cstar; omega
    by_cases hm0 : d.mStar = 0
    · unfold mStar at hm0; have hm : d.m = 0 := by omega
      have hMeq : d.Mbig = 2 := by unfold Mbig; rw [hm]; simp
      omega
    · unfold Usub
      have : 3 * d.Mbig ≤ 3 * d.mStar * d.Mbig * d.Cstar + 16 := by
        have : 1 ≤ d.mStar * d.Cstar := Nat.mul_pos (by omega) hC1
        nlinarith
      nlinarith
  have hU_le_Usub : d.U ≤ d.Usub :=
    (by unfold Cstar; nlinarith [d.U_pos] : d.U ≤ d.Cstar).trans hCstar_le_Usub
  have hdelta_abs : ∀ v : Fin d.n, |d.startDelta f v| ≤ 2 * (d.m : ℤ) := fun v => by
    unfold startDelta
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ j : Fin d.m,
        |(if d.head j = v then d.origShiftVal f j else 0) -
         (if d.tail j = v then d.origShiftVal f j else 0)| ≤ 2 := fun j => by
      have hsh : |d.origShiftVal f j| ≤ 1 := by
        by_cases hcj : 0 < d.cap j
        · simp only [origShiftVal, origStartVal, hcj, ite_true]
          by_cases h0 : f (d.eOrig j) = 0
          · simp [h0]
          · rw [if_neg h0]
            by_cases hhi : f (d.eOrig j) = (d.cap j : ℤ)
            · simp [hhi]
            · simp [hhi]
        · simp [origShiftVal, hcj]
      refine (abs_sub _ _).trans ?_
      have ha : |(if d.head j = v then d.origShiftVal f j else 0)| ≤ 1 := by
        split_ifs
        · exact hsh
        · simp
      have hb : |(if d.tail j = v then d.origShiftVal f j else 0)| ≤ 1 := by
        split_ifs
        · exact hsh
        · simp
      linarith
    calc ∑ j : Fin d.m, _ ≤ ∑ _j : Fin d.m, (2 : ℤ) := Finset.sum_le_sum fun j _ => hterm j
      _ = 2 * (d.m : ℤ) := by simp [mul_comm]
  have hint_num : ∀ e : Fin d.mStar,
      0 < d.interiorStartNum f e ∧ d.interiorStartNum f e < (d.Qf : ℤ) * (d.capStar e : ℤ) := by
    intro e
    by_cases h1 : e.val < d.m
    · have he_eq : e = d.eOrig ⟨e.val, h1⟩ := Fin.ext rfl
      rw [he_eq, d.interiorStartNum_eOrig, d.capStar_eOrig]
      unfold origStartVal
      by_cases hc : 0 < d.cap ⟨e.val, h1⟩
      · simp only [hc, ite_true]
        have hf_bnd := hf.1 (d.eOrig ⟨e.val, h1⟩)
        rw [d.capStar_eOrig, if_pos hc] at hf_bnd
        split_ifs with hz hhi
        · exact ⟨by omega, by nlinarith⟩
        · exact ⟨by nlinarith, by omega⟩
        · have hge1 : 1 ≤ f (d.eOrig ⟨e.val, h1⟩) := by omega
          have hle1 : f (d.eOrig ⟨e.val, h1⟩) + 1 ≤ (d.cap ⟨e.val, h1⟩ : ℤ) := by omega
          exact ⟨by nlinarith, by nlinarith⟩
      · simp only [hc, ite_false]; omega
    · by_cases h2 : e.val < d.m + d.n
      · have he_eq : e = d.eAuxIn ⟨e.val - d.m, by omega⟩ := Fin.ext (by simp [eAuxIn]; omega)
        rw [he_eq, d.interiorStartNum_eAuxIn, d.capStar_eAuxIn]
        have hdv := abs_le.mp (hdelta_abs ⟨e.val - d.m, by omega⟩)
        have hC2 : 2 ≤ d.Cstar := by unfold Cstar; omega
        have hQf_big : 4 * d.m + 4 ≤ d.Qf := by unfold Qf; nlinarith [Nat.zero_le d.mStar]
        constructor
        · have : (0 : ℤ) ≤ max 0 (-d.startDelta f ⟨e.val - d.m, by omega⟩) := le_max_left _ _; omega
        · have : max 0 (-d.startDelta f ⟨e.val - d.m, by omega⟩) ≤ 2 * (d.m : ℤ) :=
            max_le (by omega) (by omega)
          nlinarith
      · have hvlt : e.val - (d.m + d.n) < d.n := by have := e.isLt; simp [mStar] at *; omega
        have he_eq : e = d.eAuxOut ⟨e.val - (d.m + d.n), hvlt⟩ := Fin.ext (by simp [eAuxOut]; omega)
        rw [he_eq, d.interiorStartNum_eAuxOut, d.capStar_eAuxOut]
        have hdv := abs_le.mp (hdelta_abs ⟨e.val - (d.m + d.n), hvlt⟩)
        have hC2 : 2 ≤ d.Cstar := by unfold Cstar; omega
        have hQf_big : 4 * d.m + 4 ≤ d.Qf := by unfold Qf; nlinarith [Nat.zero_le d.mStar]
        constructor
        · have : (0 : ℤ) ≤ max 0 (d.startDelta f ⟨e.val - (d.m + d.n), hvlt⟩) := le_max_left _ _; omega
        · have : max 0 (d.startDelta f ⟨e.val - (d.m + d.n), hvlt⟩) ≤ 2 * (d.m : ℤ) :=
            max_le (by omega) (by omega)
          nlinarith
  have hbal_num : ∀ v : Fin d.nStar,
      d.graphStar.inflow (d.interiorStartNum f) v = (d.Qf : ℤ) * d.demStar v := by
    intro v
    suffices hdiff : d.graphStar.inflow (fun e => d.interiorStartNum f e - (d.Qf : ℤ) * f e) v = 0 by
      have hlin : d.graphStar.inflow (d.interiorStartNum f) v -
          (d.Qf : ℤ) * d.graphStar.inflow f v =
          d.graphStar.inflow (fun e => d.interiorStartNum f e - (d.Qf : ℤ) * f e) v := by
        unfold BlockFlow.Digraph.inflow
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
      rw [hf.2 v] at hlin; linarith
    by_cases hv : v.val < d.n
    · have hv_eq : v = d.vOrig ⟨v.val, hv⟩ := Fin.ext rfl
      rw [hv_eq, d.graphStar_inflow_orig]
      have horig : ∑ i : Fin d.m, (if 0 < d.cap i then
          ((if d.head i = ⟨v.val, hv⟩ then d.interiorStartNum f (d.eOrig i) -
              (d.Qf : ℤ) * f (d.eOrig i) else 0) -
           (if d.tail i = ⟨v.val, hv⟩ then d.interiorStartNum f (d.eOrig i) -
              (d.Qf : ℤ) * f (d.eOrig i) else 0)) else 0) =
          d.startDelta f ⟨v.val, hv⟩ := by
        unfold startDelta origShiftVal
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hc : 0 < d.cap i <;> simp [hc]
      rw [horig, d.interiorStartNum_eAuxIn, d.interiorStartNum_eAuxOut,
        hzero (d.eAuxIn _) (d.isNonOrigEdge_eAuxIn _),
        hzero (d.eAuxOut _) (d.isNonOrigEdge_eAuxOut _)]
      simp only [mul_zero, sub_zero]
      set s := d.startDelta f ⟨v.val, hv⟩
      rcases le_total 0 s with hs | hs
      · rw [max_eq_left (by omega), max_eq_right hs]; omega
      · rw [max_eq_right (by omega), max_eq_left hs]; omega
    · have hv_eq : v = d.vStar := Fin.ext (by have := v.isLt; simp [nStar, vStar] at *; omega)
      subst hv_eq
      rw [d.graphStar_inflow_vStar]
      have hterm : ∑ i : Fin d.n,
          ((d.interiorStartNum f (d.eAuxOut i) - (d.Qf : ℤ) * f (d.eAuxOut i)) -
           (d.interiorStartNum f (d.eAuxIn i) - (d.Qf : ℤ) * f (d.eAuxIn i))) =
          ∑ i : Fin d.n, d.startDelta f i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [d.interiorStartNum_eAuxIn, d.interiorStartNum_eAuxOut,
          hzero (d.eAuxIn i) (d.isNonOrigEdge_eAuxIn i),
          hzero (d.eAuxOut i) (d.isNonOrigEdge_eAuxOut i)]
        simp only [mul_zero, sub_zero]
        set s := d.startDelta f i
        rcases le_total 0 s with hs | hs
        · rw [max_eq_left (by omega : -s ≤ 0), max_eq_right hs]; omega
        · rw [max_eq_right (by omega : 0 ≤ -s), max_eq_left hs]; omega
      rw [hterm]; unfold startDelta; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun e _ => by simp [Finset.sum_sub_distrib]
  have hrc_abs : ∀ e : Fin d.mStar, (d.reducedCostNum P e).natAbs ≤ 3 * d.Mbig * d.Qp := fun e => by
    unfold reducedCostNum
    have h1 := d.costStar_abs_le_Mbig e
    have h2 := hP (d.tailStar e)
    have h3 := hP (d.headStar e)
    have h1' : -(d.Mbig : ℤ) ≤ d.costStar e ∧ d.costStar e ≤ d.Mbig := by omega
    have h2' : -((d.Mbig : ℤ) * (d.Qp : ℤ)) ≤ P (d.tailStar e) ∧
        P (d.tailStar e) ≤ (d.Mbig : ℤ) * (d.Qp : ℤ) := by
      have : ((d.Mbig * d.Qp : ℕ) : ℤ) = (d.Mbig : ℤ) * (d.Qp : ℤ) := by push_cast; rfl
      omega
    have h3' : -((d.Mbig : ℤ) * (d.Qp : ℤ)) ≤ P (d.headStar e) ∧
        P (d.headStar e) ≤ (d.Mbig : ℤ) * (d.Qp : ℤ) := by
      have : ((d.Mbig * d.Qp : ℕ) : ℤ) = (d.Mbig : ℤ) * (d.Qp : ℤ) := by push_cast; rfl
      omega
    have hQp0 : (0 : ℤ) ≤ d.Qp := Nat.cast_nonneg _
    have hlo : -((3 * d.Mbig * d.Qp : ℕ) : ℤ) ≤
        (d.Qp : ℤ) * d.costStar e + P (d.tailStar e) - P (d.headStar e) := by push_cast; nlinarith
    have hhi : (d.Qp : ℤ) * d.costStar e + P (d.tailStar e) - P (d.headStar e) ≤
        ((3 * d.Mbig * d.Qp : ℕ) : ℤ) := by push_cast; nlinarith
    have hbound : ((d.Qp : ℤ) * d.costStar e + P (d.tailStar e) - P (d.headStar e)).natAbs ≤
        3 * d.Mbig * d.Qp := by omega
    exact hbound
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by change 1 ≤ d.Usub / 4; omega, Nat.div_le_self _ _, le_rfl, by change 1 ≤ d.Usub; omega,
      fun _ => by simp [NetData.Small, boostMinCostData],
      fun e => by
        change ((d.Usub : ℤ) * (d.capStar e : ℤ)).natAbs ≤ d.Usub ^ 2
        rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, sq]
        exact Nat.mul_le_mul_left _ ((d.capStar_le_Cstar e).trans hCstar_le_Usub),
      fun e => by
        change (((d.Usub / d.Qf : ℕ) : ℤ) * d.interiorStartNum f e).natAbs ≤ d.Usub ^ 2
        have ⟨hlo, hhi⟩ := hint_num e
        have hpos : 0 ≤ ((d.Usub / d.Qf : ℕ) : ℤ) * d.interiorStartNum f e :=
          mul_nonneg (Nat.cast_nonneg _) hlo.le
        have hle : ((d.Usub / d.Qf : ℕ) : ℤ) * d.interiorStartNum f e ≤
            (d.Usub : ℤ) * (d.capStar e : ℤ) := by
          have h1 := mul_le_mul_of_nonneg_left hhi.le (Nat.cast_nonneg (α := ℤ) (d.Usub / d.Qf))
          have hmul : ((d.Usub / d.Qf : ℕ) : ℤ) * (d.Qf : ℤ) = (d.Usub : ℤ) := by
            exact_mod_cast d.Usub_mul_Qf
          have hassoc : ((d.Usub / d.Qf : ℕ) : ℤ) * ((d.Qf : ℤ) * (d.capStar e : ℤ)) =
              (d.Usub : ℤ) * (d.capStar e : ℤ) := by rw [← mul_assoc, hmul]
          linarith
        have h2 : (d.Usub : ℤ) * (d.capStar e : ℤ) ≤ (d.Usub ^ 2 : ℕ) := by
          have := Nat.mul_le_mul_left d.Usub ((d.capStar_le_Cstar e).trans hCstar_le_Usub)
          rw [← sq] at this; exact_mod_cast this
        omega,
      fun v => by
        change ((d.Usub : ℤ) * d.demStar v).natAbs ≤ d.Usub ^ 2
        rw [Int.natAbs_mul, Int.natAbs_natCast, sq]
        refine Nat.mul_le_mul_left _ ?_
        unfold demStar; split_ifs with hv
        · exact (d.dem_abs_le_U ⟨v.val, hv⟩).trans hU_le_Usub
        · simp,
      fun e => by
        change (0 : ℤ) < ((d.Usub / d.Qf : ℕ) : ℤ) * d.interiorStartNum f e ∧
          ((d.Usub / d.Qf : ℕ) : ℤ) * d.interiorStartNum f e < (d.Usub : ℤ) * (d.capStar e : ℤ)
        have ⟨hlo, hhi⟩ := hint_num e
        have hmul : ((d.Usub / d.Qf : ℕ) : ℤ) * (d.Qf : ℤ) = (d.Usub : ℤ) := by
          exact_mod_cast d.Usub_mul_Qf
        have hposZ : (0 : ℤ) < ((d.Usub / d.Qf : ℕ) : ℤ) := by exact_mod_cast hUsub_pos_Q
        refine ⟨mul_pos hposZ hlo, ?_⟩
        have h1 := mul_lt_mul_of_pos_left hhi hposZ
        have hassoc : ((d.Usub / d.Qf : ℕ) : ℤ) * ((d.Qf : ℤ) * (d.capStar e : ℤ)) =
            (d.Usub : ℤ) * (d.capStar e : ℤ) := by rw [← mul_assoc, hmul]
        linarith,
      fun v => by
        change d.graphStar.inflow (fun e => ((d.Usub / d.Qf : ℕ) : ℤ) * d.interiorStartNum f e) v =
          (d.Usub : ℤ) * d.demStar v
        have hlin : d.graphStar.inflow (fun e => ((d.Usub / d.Qf : ℕ) : ℤ) * d.interiorStartNum f e) v =
            ((d.Usub / d.Qf : ℕ) : ℤ) * d.graphStar.inflow (d.interiorStartNum f) v := by
          unfold BlockFlow.Digraph.inflow
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
        rw [hlin, hbal_num v, ← mul_assoc]
        have hmul : ((d.Usub / d.Qf : ℕ) : ℤ) * (d.Qf : ℤ) = (d.Usub : ℤ) := by
          exact_mod_cast d.Usub_mul_Qf
        rw [hmul]⟩
  · intro e
    change (((d.Usub / d.Qp : ℕ) : ℤ) * d.reducedCostNum P e).natAbs ≤ d.Usub ^ 2
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    have h1 := Nat.mul_le_mul_left (d.Usub / d.Qp) (hrc_abs e)
    have hrew : (d.Usub / d.Qp) * (3 * d.Mbig * d.Qp) = d.Usub * (3 * d.Mbig) := by
      have := d.Usub_mul_Qp; nlinarith
    rw [hrew] at h1
    exact h1.trans (by rw [sq]; exact Nat.mul_le_mul_left _ hMbig3_le_Usub)
  · unfold MinCostData.shiftedCost NetData.startFlow NetData.val boostMinCostData
    dsimp only
    have hUsub_posR : (0 : ℝ) < d.Usub := by exact_mod_cast (by omega : 0 < d.Usub)
    set UsubN : ℕ := d.Usub
    set UsubR : ℝ := (UsubN : ℝ)
    have hUsub_eq : (d.Usub : ℝ) = UsubR := rfl
    calc ∑ e : Fin d.mStar, _
        ≤ ∑ _e : Fin d.mStar, (3 * d.Mbig * d.Cstar : ℝ) := by
          refine Finset.sum_le_sum fun e _ => ?_
          have hrc_R : |((((UsubN / d.Qp : ℕ) : ℤ) * d.reducedCostNum P e : ℤ) : ℝ) / UsubR| ≤
              3 * (d.Mbig : ℝ) := by
            rw [abs_div, abs_of_pos hUsub_posR, div_le_iff₀ hUsub_posR]
            have h1 : (((((UsubN / d.Qp : ℕ) : ℤ) * d.reducedCostNum P e).natAbs : ℕ) : ℝ) ≤
                3 * (d.Mbig : ℝ) * UsubR := by
              rw [Int.natAbs_mul, Int.natAbs_natCast]
              have hle := Nat.mul_le_mul_left (UsubN / d.Qp) (hrc_abs e)
              have hrew : (UsubN / d.Qp) * (3 * d.Mbig * d.Qp) = 3 * d.Mbig * UsubN := by
                have := d.Usub_mul_Qp; change (UsubN / d.Qp) * d.Qp = UsubN at this; nlinarith
              rw [hrew] at hle
              exact (Nat.cast_le.mpr hle).trans_eq (by push_cast; rfl)
            have habs_eq : |((((UsubN / d.Qp : ℕ) : ℤ) * d.reducedCostNum P e : ℤ) : ℝ)| =
                (((((UsubN / d.Qp : ℕ) : ℤ) * d.reducedCostNum P e).natAbs : ℕ) : ℝ) := by
              rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
            rw [habs_eq]; exact h1
          have ⟨hlo, hhi⟩ := hint_num e
          have hmulR : ((UsubN / d.Qf : ℕ) : ℝ) * (d.Qf : ℝ) = UsubR := by
            have := congrArg (Nat.cast (R := ℝ)) d.Usub_mul_Qf; push_cast at this; exact this
          have hst_ge : (0 : ℝ) ≤ (((UsubN / d.Qf : ℕ) : ℤ) * d.interiorStartNum f e : ℤ) / UsubR :=
            div_nonneg (by
              have h0 : (0 : ℤ) ≤ ((UsubN / d.Qf : ℕ) : ℤ) * d.interiorStartNum f e :=
                mul_nonneg (Nat.cast_nonneg _) hlo.le
              have h0R : ((0 : ℤ) : ℝ) ≤ (((UsubN / d.Qf : ℕ) : ℤ) * d.interiorStartNum f e : ℤ) :=
                Int.cast_le.mpr h0
              simpa only [Int.cast_zero] using h0R) hUsub_posR.le
          have hst_le : ((((UsubN / d.Qf : ℕ) : ℤ) * d.interiorStartNum f e : ℤ) : ℝ) / UsubR ≤
              (d.capStar e : ℝ) := by
            rw [div_le_iff₀ hUsub_posR]
            have hhiR : (d.interiorStartNum f e : ℝ) ≤ (d.Qf : ℝ) * (d.capStar e : ℝ) := by
              have h : (d.interiorStartNum f e : ℝ) ≤ (((d.Qf : ℤ) * (d.capStar e : ℤ) : ℤ) : ℝ) :=
                Int.cast_le.mpr hhi.le
              simpa only [Int.cast_mul, Int.cast_natCast] using h
            have h1 : (((UsubN / d.Qf : ℕ) : ℝ) * (d.interiorStartNum f e : ℝ)) ≤
                ((UsubN / d.Qf : ℕ) : ℝ) * ((d.Qf : ℝ) * (d.capStar e : ℝ)) :=
              mul_le_mul_of_nonneg_left hhiR (Nat.cast_nonneg _)
            have hassoc : ((UsubN / d.Qf : ℕ) : ℝ) * ((d.Qf : ℝ) * (d.capStar e : ℝ)) =
                UsubR * (d.capStar e : ℝ) := by rw [← mul_assoc, hmulR]
            rw [Int.cast_mul, Int.cast_natCast]; linarith
          have hcapC : (d.capStar e : ℝ) ≤ (d.Cstar : ℝ) := by exact_mod_cast d.capStar_le_Cstar e
          split_ifs with hc
          · simp only [Int.cast_zero, zero_div, sub_zero]
            have hnn : (0 : ℝ) ≤ (((UsubN / d.Qp : ℕ) : ℤ) * d.reducedCostNum P e : ℤ) / UsubR :=
              div_nonneg (by exact_mod_cast hc) hUsub_posR.le
            rw [abs_of_nonneg hnn] at hrc_R; nlinarith
          · have hnn : (0 : ℝ) ≤ ((-(((UsubN / d.Qp : ℕ) : ℤ) * d.reducedCostNum P e) : ℤ) : ℝ) / UsubR :=
              div_nonneg (by
                have : (0 : ℤ) ≤ -(((UsubN / d.Qp : ℕ) : ℤ) * d.reducedCostNum P e) := by omega
                exact_mod_cast this) hUsub_posR.le
            have hneg_le : ((-(((UsubN / d.Qp : ℕ) : ℤ) * d.reducedCostNum P e) : ℤ) : ℝ) / UsubR ≤
                3 * (d.Mbig : ℝ) := by
              have := (abs_le.mp hrc_R).1; rw [Int.cast_neg, neg_div]; linarith
            have hup : (((UsubN : ℤ) * (d.capStar e : ℤ) : ℤ) : ℝ) / UsubR = (d.capStar e : ℝ) := by
              rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
              dsimp only [UsubR]; field_simp [hUsub_posR.ne']
            rw [hup]; nlinarith
      _ = (d.mStar : ℝ) * (3 * d.Mbig * d.Cstar : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (d.Usub : ℝ) := by
          unfold Usub; push_cast
          have h1 : (1 : ℝ) ≤ d.Qp * d.Qf := by exact_mod_cast Nat.mul_pos hQp1 (by omega)
          have hnn : (0 : ℝ) ≤ 3 * (d.mStar : ℝ) * (d.Mbig : ℝ) * (d.Cstar : ℝ) := by positivity
          nlinarith

theorem boostMinCostData_shiftedCost_eq (f : Fin d.mStar → ℤ) (P : Fin d.nStar → ℤ)
    {g : Fin d.mStar → ℝ} (hg : d.FeasibleStarR g) :
    let p : Fin d.nStar → ℝ := fun v => (P v : ℝ) / d.Qp
    (d.boostMinCostData f P).shiftedCost g = d.costStarReal g - d.dualStar p := by
  intro p
  have hQp_pos : (0 : ℝ) < d.Qp := by exact_mod_cast d.Qp_pos
  have hUsub_pos : (0 : ℝ) < d.Usub := by have := d.Usub_ge_16; exact_mod_cast (by omega : 0 < d.Usub)
  have hmulP : ((d.Usub / d.Qp : ℕ) : ℝ) * (d.Qp : ℝ) = (d.Usub : ℝ) := by
    exact_mod_cast d.Usub_mul_Qp
  have hcost_eq : ∀ e : Fin d.mStar,
      (((d.boostMinCostData f P).cost e : ℝ) / d.Usub) =
        (d.costStar e : ℝ) + p (d.tailStar e) - p (d.headStar e) := fun e => by
    dsimp only [boostMinCostData, reducedCostNum, p]
    simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_natCast]
    rw [← hmulP]
    have hdiv_pos : ((d.Usub / d.Qp : ℕ) : ℝ) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hmulP; linarith
    field_simp [hdiv_pos, hQp_pos.ne']
  have hpb : ∑ v : Fin d.nStar, p v * (d.demStar v : ℝ) =
      ∑ e : Fin d.mStar, (p (d.headStar e) - p (d.tailStar e)) * g e := by
    have h1 : ∑ v : Fin d.nStar, p v * (d.demStar v : ℝ) =
        ∑ v : Fin d.nStar, p v * d.graphStar.inflow g v :=
      Finset.sum_congr rfl fun v _ => by rw [hg.2 v]
    rw [h1]; exact d.graphStar.sum_mul_inflow p g
  unfold MinCostData.shiftedCost costStarReal dualStar
  rw [hpb, sub_add_eq_sub_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hc := hcost_eq e
  have hup : (d.boostMinCostData f P).val ((d.boostMinCostData f P).upper e) = (d.capStar e : ℝ) := by
    unfold NetData.val boostMinCostData; dsimp only; push_cast; field_simp [hUsub_pos.ne']
  have hlo : (d.boostMinCostData f P).val ((d.boostMinCostData f P).lower e) = 0 := by
    unfold NetData.val boostMinCostData; simp
  rw [hup, hlo]
  set r : ℝ := (d.costStar e : ℝ) + p (d.tailStar e) - p (d.headStar e)
  change (if 0 ≤ (d.boostMinCostData f P).cost e then
      ((d.boostMinCostData f P).cost e : ℝ) / d.Usub * (g e - 0)
    else ((-((d.boostMinCostData f P).cost e) : ℤ) : ℝ) / d.Usub * ((d.capStar e : ℝ) - g e)) = _
  split_ifs with hcz
  · have hr : 0 ≤ r := by rw [← hc]; exact div_nonneg (by exact_mod_cast hcz) hUsub_pos.le
    rw [min_eq_left hr, hc]; ring
  · have hr : r ≤ 0 := by
      rw [← hc]; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (by omega : (d.boostMinCostData f P).cost e ≤ 0)) hUsub_pos.le
    have hneg : ((-((d.boostMinCostData f P).cost e) : ℤ) : ℝ) / d.Usub = -r := by
      rw [← hc]; push_cast; ring
    rw [min_eq_right hr, hneg]; ring

theorem boostMinCostData_dual_eq (f : Fin d.mStar → ℤ) (P : Fin d.nStar → ℤ)
    (hv : (d.boostMinCostData f P).Valid) (q : Fin d.nStar → ℝ) :
    let p : Fin d.nStar → ℝ := fun v => (P v : ℝ) / d.Qp
    minCostDual ⟨d.boostMinCostData f P, hv⟩ q = d.dualStar (fun v => p v + q v) - d.dualStar p := by
  intro p
  have hQp_pos : (0 : ℝ) < d.Qp := by exact_mod_cast d.Qp_pos
  have hUsub_pos : (0 : ℝ) < d.Usub := by have := d.Usub_ge_16; exact_mod_cast (by omega : 0 < d.Usub)
  have hmulP : ((d.Usub / d.Qp : ℕ) : ℝ) * (d.Qp : ℝ) = (d.Usub : ℝ) := by
    exact_mod_cast d.Usub_mul_Qp
  have hcost_eq : ∀ e : Fin d.mStar,
      (((d.boostMinCostData f P).cost e : ℝ) / d.Usub) =
        (d.costStar e : ℝ) + p (d.tailStar e) - p (d.headStar e) := fun e => by
    dsimp only [boostMinCostData, reducedCostNum, p]
    simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_natCast]
    rw [← hmulP]
    have hdiv_pos : ((d.Usub / d.Qp : ℕ) : ℝ) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hmulP; linarith
    field_simp [hdiv_pos, hQp_pos.ne']
  have hup_eq : ∀ e : Fin d.mStar,
      (d.boostMinCostData f P).val ((d.boostMinCostData f P).upper e) = (d.capStar e : ℝ) := fun e => by
    unfold NetData.val boostMinCostData; dsimp only; push_cast; field_simp [hUsub_pos.ne']
  have hlo_eq : ∀ e : Fin d.mStar,
      (d.boostMinCostData f P).val ((d.boostMinCostData f P).lower e) = 0 := fun e => by
    unfold NetData.val boostMinCostData; simp
  have hdem_eq : ∀ v : Fin d.nStar,
      (d.boostMinCostData f P).val ((d.boostMinCostData f P).demand v) = (d.demStar v : ℝ) := fun v => by
    unfold NetData.val boostMinCostData; dsimp only; push_cast; field_simp [hUsub_pos.ne']
  have hlag : ∀ g : Fin d.mStar → ℝ,
      (d.boostMinCostData f P).shiftedCost g +
        ∑ v : Fin d.nStar, q v * ((d.boostMinCostData f P).val ((d.boostMinCostData f P).demand v) -
          (d.boostMinCostData f P).graph.inflow g v) =
      (∑ v : Fin d.nStar, (p v + q v) * (d.demStar v : ℝ)) - d.dualStar p +
        ∑ e : Fin d.mStar, ((d.costStar e : ℝ) + (p (d.tailStar e) + q (d.tailStar e)) -
          (p (d.headStar e) + q (d.headStar e))) * g e := fun g => by
    have hsh : (d.boostMinCostData f P).shiftedCost g =
        (∑ e : Fin d.mStar, ((d.costStar e : ℝ) + p (d.tailStar e) - p (d.headStar e)) * g e) -
        ∑ e : Fin d.mStar, (d.capStar e : ℝ) * min 0 ((d.costStar e : ℝ) + p (d.tailStar e) - p (d.headStar e)) := by
      unfold MinCostData.shiftedCost
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hup_eq e, hlo_eq e]
      have hc := hcost_eq e
      set r : ℝ := (d.costStar e : ℝ) + p (d.tailStar e) - p (d.headStar e)
      change (if 0 ≤ (d.boostMinCostData f P).cost e then
          ((d.boostMinCostData f P).cost e : ℝ) / d.Usub * (g e - 0)
        else ((-((d.boostMinCostData f P).cost e) : ℤ) : ℝ) / d.Usub * ((d.capStar e : ℝ) - g e)) = _
      split_ifs with hcz
      · have hr : 0 ≤ r := by rw [← hc]; exact div_nonneg (by exact_mod_cast hcz) hUsub_pos.le
        rw [min_eq_left hr, hc]; ring
      · have hr : r ≤ 0 := by
          rw [← hc]; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (by omega : (d.boostMinCostData f P).cost e ≤ 0)) hUsub_pos.le
        have hneg : ((-((d.boostMinCostData f P).cost e) : ℤ) : ℝ) / d.Usub = -r := by
          rw [← hc]; push_cast; ring
        rw [min_eq_right hr, hneg]; ring
    have hqin : ∑ v : Fin d.nStar, q v * ((d.boostMinCostData f P).val ((d.boostMinCostData f P).demand v) -
          (d.boostMinCostData f P).graph.inflow g v) =
        (∑ v : Fin d.nStar, q v * (d.demStar v : ℝ)) -
        ∑ e : Fin d.mStar, (q (d.headStar e) - q (d.tailStar e)) * g e := by
      simp_rw [hdem_eq, mul_sub, Finset.sum_sub_distrib]
      congr 1; exact d.graphStar.sum_mul_inflow q g
    rw [hsh, hqin]; unfold dualStar
    have hsum1 : ∑ v : Fin d.nStar, (p v + q v) * (d.demStar v : ℝ) =
        (∑ v : Fin d.nStar, p v * (d.demStar v : ℝ)) + ∑ v : Fin d.nStar, q v * (d.demStar v : ℝ) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
    have hsum2 : ∑ e : Fin d.mStar,
          ((d.costStar e : ℝ) + (p (d.tailStar e) + q (d.tailStar e)) -
            (p (d.headStar e) + q (d.headStar e))) * g e =
        (∑ e : Fin d.mStar, ((d.costStar e : ℝ) + p (d.tailStar e) - p (d.headStar e)) * g e) -
        ∑ e : Fin d.mStar, (q (d.headStar e) - q (d.tailStar e)) * g e := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun e _ => by ring
    linarith
  let x : MinCostInput := ⟨d.boostMinCostData f P, hv⟩
  let r : Fin d.mStar → ℝ := fun e =>
    (d.costStar e : ℝ) + (p (d.tailStar e) + q (d.tailStar e)) - (p (d.headStar e) + q (d.headStar e))
  apply le_antisymm
  · let gstar : Fin d.mStar → ℝ := fun e => if r e < 0 then (d.capStar e : ℝ) else 0
    have hgstar : ∀ e : Fin x.1.m, x.1.val (x.1.lower e) ≤ gstar e ∧ gstar e ≤ x.1.val (x.1.upper e) := fun e => by
      change (d.boostMinCostData f P).val ((d.boostMinCostData f P).lower e) ≤ gstar e ∧
        gstar e ≤ (d.boostMinCostData f P).val ((d.boostMinCostData f P).upper e)
      rw [hlo_eq e, hup_eq e]; dsimp only [gstar]; split_ifs
      · exact ⟨Nat.cast_nonneg _, le_rfl⟩
      · exact ⟨le_rfl, Nat.cast_nonneg _⟩
    have hle : minCostDual x q ≤
        (d.boostMinCostData f P).shiftedCost gstar +
          ∑ v : Fin d.nStar, q v * ((d.boostMinCostData f P).val ((d.boostMinCostData f P).demand v) -
            (d.boostMinCostData f P).graph.inflow gstar v) :=
      csInf_le (minCostDual_bddBelow x q) ⟨gstar, hgstar, rfl⟩
    rw [hlag gstar] at hle
    have hterm : ∑ e : Fin d.mStar, r e * gstar e =
        ∑ e : Fin d.mStar, (d.capStar e : ℝ) * min 0 (r e) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp only [gstar]; split_ifs with hlt
      · rw [min_eq_right hlt.le]; ring
      · rw [min_eq_left (le_of_not_gt hlt)]; ring
    dsimp only [r] at hterm
    rw [hterm] at hle
    have hd_eq : d.dualStar (fun v => p v + q v) =
        (∑ v : Fin d.nStar, (p v + q v) * (d.demStar v : ℝ)) +
          ∑ e : Fin d.mStar, (d.capStar e : ℝ) *
            min 0 ((d.costStar e : ℝ) + (p (d.tailStar e) + q (d.tailStar e)) -
              (p (d.headStar e) + q (d.headStar e))) := rfl
    linarith
  · refine le_csInf ⟨_, ⟨fun _ => 0, fun e => by
      change (d.boostMinCostData f P).val ((d.boostMinCostData f P).lower e) ≤ 0 ∧
        0 ≤ (d.boostMinCostData f P).val ((d.boostMinCostData f P).upper e)
      rw [hlo_eq e, hup_eq e]; exact ⟨le_rfl, Nat.cast_nonneg _⟩, rfl⟩⟩ ?_
    rintro _ ⟨g, hg, rfl⟩
    change d.dualStar (fun v => p v + q v) - d.dualStar p ≤
      (d.boostMinCostData f P).shiftedCost g +
        ∑ v : Fin d.nStar, q v * ((d.boostMinCostData f P).val ((d.boostMinCostData f P).demand v) -
          (d.boostMinCostData f P).graph.inflow g v)
    rw [hlag g]
    have hterm : ∑ e : Fin d.mStar, (d.capStar e : ℝ) * min 0 (r e) ≤
        ∑ e : Fin d.mStar, r e * g e := by
      refine Finset.sum_le_sum fun e _ => ?_
      have hg0 : 0 ≤ g e := by have := (hg e).1; change _ ≤ g e at this; rwa [hlo_eq e] at this
      have hgu : g e ≤ d.capStar e := by have := (hg e).2; change g e ≤ _ at this; rwa [hup_eq e] at this
      by_cases hr : 0 ≤ r e
      · rw [min_eq_left hr, mul_zero]; exact mul_nonneg hr hg0
      · rw [min_eq_right (le_of_not_ge hr)]; nlinarith
    unfold dualStar; linarith

theorem boost_fractional_gap_contract (f : Fin d.mStar → ℤ) (P : Fin d.nStar → ℤ)
    (hf : d.FeasibleStarZ f)
    (hv : (d.boostMinCostData f P).Valid)
    (y : Output) (hy : MinCostInput.acceptsDual ⟨d.boostMinCostData f P, hv⟩ y) :
    let p : Fin d.nStar → ℝ := fun v => (P v : ℝ) / d.Qp
    d.FeasibleStarR y.flow ∧
    d.costStarReal y.flow - d.dualStar (fun v => p v + y.price v) ≤
      (1 / 4 : ℝ) * ((d.costStarInt f : ℝ) - d.dualStar p) + 1 / 16 := by
  intro p
  have hUsub_pos : (0 : ℝ) < d.Usub := by have := d.Usub_ge_16; exact_mod_cast (by omega : 0 < d.Usub)
  have hfeas : d.FeasibleStarR y.flow := by
    obtain ⟨hbox, hbal⟩ := hy.2.2.2.1
    refine ⟨fun e => ?_, fun v => ?_⟩
    · have h1 := hbox e
      change (d.boostMinCostData f P).val ((d.boostMinCostData f P).lower e) ≤ y.flow e ∧
        y.flow e ≤ (d.boostMinCostData f P).val ((d.boostMinCostData f P).upper e) at h1
      have hlo : (d.boostMinCostData f P).val ((d.boostMinCostData f P).lower e) = 0 := by
        unfold NetData.val boostMinCostData; simp
      have hup : (d.boostMinCostData f P).val ((d.boostMinCostData f P).upper e) = (d.capStar e : ℝ) := by
        unfold NetData.val boostMinCostData; dsimp only; push_cast; field_simp [hUsub_pos.ne']
      rwa [hlo, hup] at h1
    · have h1 := hbal v
      change d.graphStar.inflow y.flow v = (d.boostMinCostData f P).val ((d.boostMinCostData f P).demand v) at h1
      have hdem : (d.boostMinCostData f P).val ((d.boostMinCostData f P).demand v) = (d.demStar v : ℝ) := by
        unfold NetData.val boostMinCostData; dsimp only; push_cast; field_simp [hUsub_pos.ne']
      rwa [hdem] at h1
  refine ⟨hfeas, ?_⟩
  have hacc : (d.boostMinCostData f P).shiftedCost y.flow ≤
      (1 + (d.boostMinCostData f P).ε) * minCostDual ⟨d.boostMinCostData f P, hv⟩ y.price +
        (d.boostMinCostData f P).δ := hy.2.2.2.2
  have hsh := d.boostMinCostData_shiftedCost_eq f P hfeas
  have hdu := d.boostMinCostData_dual_eq f P hv y.price
  dsimp only at hsh hdu
  change (d.boostMinCostData f P).shiftedCost y.flow = d.costStarReal y.flow - d.dualStar p at hsh
  change minCostDual ⟨d.boostMinCostData f P, hv⟩ y.price =
      d.dualStar (fun v => p v + y.price v) - d.dualStar p at hdu
  rw [hsh, hdu] at hacc
  have hε_le : (d.boostMinCostData f P).ε ≤ 1 / 4 := by
    unfold NetData.ε boostMinCostData; dsimp only
    rw [div_le_div_iff₀ hUsub_pos (by norm_num : (0 : ℝ) < 4)]
    have h4 : ((4 * (d.Usub / 4) : ℕ) : ℝ) ≤ (d.Usub : ℝ) := Nat.cast_le.mpr (Nat.mul_div_le d.Usub 4)
    push_cast at h4; linarith
  have hδ_le : (d.boostMinCostData f P).δ ≤ 1 / 16 := by
    unfold NetData.δ boostMinCostData; dsimp only
    rw [div_le_div_iff₀ hUsub_pos (by norm_num : (0 : ℝ) < 16)]
    have h16 : (16 : ℝ) ≤ (d.Usub : ℝ) := Nat.cast_le.mpr d.Usub_ge_16
    simp only [Nat.cast_one]; linarith
  have hfR : d.FeasibleStarR (fun e => (f e : ℝ)) :=
    ⟨fun e => ⟨by dsimp only; exact_mod_cast (hf.1 e).1, by
        dsimp only; have h := Int.cast_le (R := ℝ).mpr (hf.1 e).2; simpa only [Int.cast_natCast] using h⟩, fun v => by
      have hfv := hf.2 v
      unfold BlockFlow.Digraph.inflow graphStar at hfv ⊢
      dsimp only at hfv ⊢
      have hcast : (∑ e : Fin d.mStar, ((if d.headStar e = v then (f e : ℝ) else 0) -
          (if d.tailStar e = v then (f e : ℝ) else 0))) =
          ((∑ e : Fin d.mStar, ((if d.headStar e = v then f e else 0) -
          (if d.tailStar e = v then f e else 0)) : ℤ) : ℝ) := by
        push_cast; refine Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
      rw [hcast, hfv]⟩
  have hcost_eq : d.costStarReal (fun e => (f e : ℝ)) = (d.costStarInt f : ℝ) := by
    unfold costStarReal costStarInt; push_cast; rfl
  have hdual_le : d.dualStar (fun v => p v + y.price v) ≤ (d.costStarInt f : ℝ) := by
    have := d.dualStar_le_costStarReal (fun v => p v + y.price v) hfR; rwa [hcost_eq] at this
  have hdual_f : d.dualStar p ≤ (d.costStarInt f : ℝ) := by
    have := d.dualStar_le_costStarReal p hfR; rwa [hcost_eq] at this
  have hε_nn : 0 ≤ (d.boostMinCostData f P).ε := div_nonneg (Nat.cast_nonneg _) hUsub_pos.le
  have h1 : d.costStarReal y.flow - d.dualStar (fun v => p v + y.price v) ≤
      (d.boostMinCostData f P).ε * (d.dualStar (fun v => p v + y.price v) - d.dualStar p) +
        (d.boostMinCostData f P).δ := by linarith
  have h2 : (d.boostMinCostData f P).ε * (d.dualStar (fun v => p v + y.price v) - d.dualStar p) ≤
      (1 / 4 : ℝ) * ((d.costStarInt f : ℝ) - d.dualStar p) :=
    (mul_le_mul_of_nonneg_left (by linarith) hε_nn).trans (mul_le_mul_of_nonneg_right hε_le (by linarith))
  linarith

/-! ## 6. Step 4: Dyadic snap + auxiliary repair + Eulerian binary rounding -/

def roundBits : ℕ := Nat.clog 2 (64 * (d.m + d.n + 1) * (d.Mbig + 1))

theorem two_pow_roundBits_ge : 64 * (d.m + d.n + 1) * (d.Mbig + 1) ≤ 2 ^ d.roundBits :=
  Nat.le_pow_clog (by decide : 1 < 2) _

def snapOrig (D : ℕ) (num : Fin d.mStar → ℤ) (e : Fin d.m) : ℤ :=
  if 0 < d.cap e then ((2 ^ d.roundBits : ℕ) * num (d.eOrig e)) / (D : ℤ) else 0

def snapResDem (D : ℕ) (num : Fin d.mStar → ℤ) (v : Fin d.n) : ℤ :=
  (2 : ℤ) ^ d.roundBits * d.dem v -
    ∑ e : Fin d.m, ((if d.head e = v then d.snapOrig D num e else 0) -
      (if d.tail e = v then d.snapOrig D num e else 0))

def dyadicSnap (D : ℕ) (num : Fin d.mStar → ℤ) (e : Fin d.mStar) : ℤ :=
  if h1 : e.val < d.m then d.snapOrig D num ⟨e.val, h1⟩
  else if h2 : e.val < d.m + d.n then max 0 (d.snapResDem D num ⟨e.val - d.m, by omega⟩)
  else max 0 (-d.snapResDem D num ⟨e.val - (d.m + d.n), by have := e.isLt; simp [mStar] at *; omega⟩)

@[simp] lemma dyadicSnap_eOrig (D : ℕ) (num : Fin d.mStar → ℤ) (i : Fin d.m) :
    d.dyadicSnap D num (d.eOrig i) = d.snapOrig D num i := by
  unfold dyadicSnap eOrig; dsimp only; rw [dif_pos i.isLt]

@[simp] lemma dyadicSnap_eAuxIn (D : ℕ) (num : Fin d.mStar → ℤ) (v : Fin d.n) :
    d.dyadicSnap D num (d.eAuxIn v) = max 0 (d.snapResDem D num v) := by
  unfold dyadicSnap eAuxIn; dsimp only; rw [dif_neg (by omega), dif_pos (by omega)]; simp

@[simp] lemma dyadicSnap_eAuxOut (D : ℕ) (num : Fin d.mStar → ℤ) (v : Fin d.n) :
    d.dyadicSnap D num (d.eAuxOut v) = max 0 (-d.snapResDem D num v) := by
  unfold dyadicSnap eAuxOut; dsimp only; rw [dif_neg (by omega), dif_neg (by omega)]; simp

set_option maxHeartbeats 600000 in
theorem dyadicSnap_correct (hsum : ∑ v : Fin d.n, d.dem v = 0)
    {D : ℕ} (hD : 0 < D) (num : Fin d.mStar → ℤ)
    (hfeas : d.FeasibleStarR (fun e => (num e : ℝ) / D)) :
    let N := d.dyadicSnap D num
    (∀ e : Fin d.mStar, 0 ≤ N e ∧ N e ≤ (2 : ℤ) ^ d.roundBits * (d.capStar e : ℤ)) ∧
    (∀ v : Fin d.nStar, d.graphStar.inflow N v = (2 : ℤ) ^ d.roundBits * d.demStar v) ∧
    ((d.costStarInt N : ℝ) / (2 ^ d.roundBits : ℝ)) ≤
      d.costStarReal (fun e => (num e : ℝ) / D) + 1 / 16 := by
  intro N
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hDZ : (0 : ℤ) < D := by exact_mod_cast hD
  have hnum_bnd : ∀ e : Fin d.mStar, 0 ≤ num e ∧ num e ≤ (D : ℤ) * (d.capStar e : ℤ) := fun e => by
    have ⟨h0, h1⟩ := hfeas.1 e
    refine ⟨?_, ?_⟩
    · have : (0 : ℝ) ≤ num e := by
        rcases div_nonneg_iff.mp h0 with ⟨ha, _⟩ | ⟨_, hb⟩
        · exact ha
        · linarith
      exact_mod_cast this
    · rw [div_le_iff₀ hDR] at h1
      have : (num e : ℝ) ≤ ((D : ℤ) * (d.capStar e : ℤ) : ℤ) := by push_cast; linarith
      exact_mod_cast this
  have horig_approx : ∀ e : Fin d.m, 0 < d.cap e →
      0 ≤ d.snapOrig D num e ∧ d.snapOrig D num e ≤ (2 : ℤ) ^ d.roundBits * (d.cap e : ℤ) ∧
      (d.snapOrig D num e : ℝ) ≤ (2 ^ d.roundBits : ℝ) * ((num (d.eOrig e) : ℝ) / D) ∧
      (2 ^ d.roundBits : ℝ) * ((num (d.eOrig e) : ℝ) / D) - (d.snapOrig D num e : ℝ) ≤ 1 := fun e hc => by
    have hNe : d.snapOrig D num e = ((2 ^ d.roundBits : ℕ) * num (d.eOrig e)) / (D : ℤ) := by
      unfold snapOrig; rw [if_pos hc]
    have ⟨h0, h1⟩ := hnum_bnd (d.eOrig e)
    rw [d.capStar_eOrig, if_pos hc] at h1
    have hmul_lo : 0 ≤ ((2 ^ d.roundBits : ℕ) : ℤ) * num (d.eOrig e) := mul_nonneg (Nat.cast_nonneg _) h0
    have hmul_hi : ((2 ^ d.roundBits : ℕ) : ℤ) * num (d.eOrig e) ≤
        (D : ℤ) * ((2 : ℤ) ^ d.roundBits * (d.cap e : ℤ)) := by
      have h2eq : ((2 ^ d.roundBits : ℕ) : ℤ) = (2 : ℤ) ^ d.roundBits := by push_cast; rfl
      rw [h2eq]
      set B2 : ℤ := (2 : ℤ) ^ d.roundBits
      have hB2_nn : 0 ≤ B2 := by positivity
      calc B2 * num (d.eOrig e) ≤ B2 * ((D : ℤ) * (d.cap e : ℤ)) := mul_le_mul_of_nonneg_left h1 hB2_nn
        _ = (D : ℤ) * (B2 * (d.cap e : ℤ)) := by ring
    have hdiv_le : ((2 ^ d.roundBits : ℕ) * num (d.eOrig e)) / (D : ℤ) * (D : ℤ) ≤
        ((2 ^ d.roundBits : ℕ) * num (d.eOrig e)) := by
      have hmod := Int.emod_nonneg (((2 ^ d.roundBits : ℕ) : ℤ) * num (d.eOrig e)) hDZ.ne'
      have hed := Int.ediv_add_emod (((2 ^ d.roundBits : ℕ) : ℤ) * num (d.eOrig e)) (D : ℤ)
      linarith
    have hdiv_gt : ((2 ^ d.roundBits : ℕ) * num (d.eOrig e)) <
        (((2 ^ d.roundBits : ℕ) * num (d.eOrig e)) / (D : ℤ) + 1) * (D : ℤ) := by
      have hmod := Int.emod_lt_of_pos (((2 ^ d.roundBits : ℕ) : ℤ) * num (d.eOrig e)) hDZ
      have hed := Int.ediv_add_emod (((2 ^ d.roundBits : ℕ) : ℤ) * num (d.eOrig e)) (D : ℤ)
      linarith
    refine ⟨by rw [hNe]; exact Int.ediv_nonneg hmul_lo hDZ.le,
      by rw [hNe]; exact (Int.ediv_le_iff_le_mul hDZ).mpr (by linarith), ?_, ?_⟩
    · rw [hNe, mul_div_assoc', le_div_iff₀ hDR]
      have hR : ((((2 ^ d.roundBits : ℕ) * num (d.eOrig e)) / (D : ℤ) * (D : ℤ) : ℤ) : ℝ) ≤
          (((2 ^ d.roundBits : ℕ) * num (d.eOrig e) : ℤ) : ℝ) := by exact_mod_cast hdiv_le
      push_cast at hR ⊢; linarith
    · rw [hNe, sub_le_iff_le_add, mul_div_assoc', div_le_iff₀ hDR]
      have hR : (((2 ^ d.roundBits : ℕ) * num (d.eOrig e) : ℤ) : ℝ) ≤
          (((((2 ^ d.roundBits : ℕ) * num (d.eOrig e)) / (D : ℤ) + 1) * (D : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast hdiv_gt.le
      push_cast at hR ⊢; linarith
  have hres_le : ∀ v : Fin d.n, |d.snapResDem D num v| ≤ (2 : ℤ) ^ d.roundBits * (d.Cstar : ℤ) := by
    intro v; unfold snapResDem
    have ⟨hlo, hhi⟩ := d.dem_bounds v
    have hdem_le : |d.dem v| ≤ (d.U : ℤ) := abs_le.mpr ⟨hlo, hhi⟩
    have hsum_le : |∑ e : Fin d.m, ((if d.head e = v then d.snapOrig D num e else 0) -
        (if d.tail e = v then d.snapOrig D num e else 0))| ≤
        (2 : ℤ) ^ d.roundBits * (2 * d.m * d.U : ℤ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ e : Fin d.m,
          |(if d.head e = v then d.snapOrig D num e else 0) -
           (if d.tail e = v then d.snapOrig D num e else 0)| ≤
          2 * ((2 : ℤ) ^ d.roundBits * (d.U : ℤ)) := fun e => by
        have hNb : 0 ≤ d.snapOrig D num e ∧ d.snapOrig D num e ≤ (2 : ℤ) ^ d.roundBits * (d.U : ℤ) := by
          by_cases hc : 0 < d.cap e
          · have ⟨h0, h1, _, _⟩ := horig_approx e hc
            exact ⟨h0, h1.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast d.cap_le_U e) (by positivity))⟩
          · rw [show d.snapOrig D num e = 0 by unfold snapOrig; rw [if_neg hc]]
            exact ⟨le_rfl, by positivity⟩
        refine (abs_sub _ _).trans (by
          have h1 : |(if d.head e = v then d.snapOrig D num e else 0)| ≤ (2 : ℤ) ^ d.roundBits * (d.U : ℤ) := by
            split_ifs; rw [abs_of_nonneg hNb.1]; exact hNb.2; rw [abs_zero]; positivity
          have h2 : |(if d.tail e = v then d.snapOrig D num e else 0)| ≤ (2 : ℤ) ^ d.roundBits * (d.U : ℤ) := by
            split_ifs; rw [abs_of_nonneg hNb.1]; exact hNb.2; rw [abs_zero]; positivity
          linarith)
      calc ∑ e : Fin d.m, _ ≤ ∑ _e : Fin d.m, 2 * ((2 : ℤ) ^ d.roundBits * (d.U : ℤ)) :=
            Finset.sum_le_sum fun e _ => hterm e
        _ = (2 : ℤ) ^ d.roundBits * (2 * d.m * d.U : ℤ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have htri := abs_sub ((2 : ℤ) ^ d.roundBits * d.dem v)
      (∑ e : Fin d.m, ((if d.head e = v then d.snapOrig D num e else 0) -
        (if d.tail e = v then d.snapOrig D num e else 0)))
    have h2B_nn : (0 : ℤ) ≤ (2 : ℤ) ^ d.roundBits := pow_nonneg (by decide) _
    have h1 : |(2 : ℤ) ^ d.roundBits * d.dem v| ≤ (2 : ℤ) ^ d.roundBits * (d.U : ℤ) := by
      rw [abs_mul, abs_of_nonneg h2B_nn]
      exact mul_le_mul_of_nonneg_left hdem_le h2B_nn
    have hC : (2 * d.m * d.U : ℤ) + (d.U : ℤ) ≤ (d.Cstar : ℤ) := by
      unfold Cstar; push_cast; nlinarith [Nat.zero_le d.n, Nat.zero_le d.U]
    have hmulC : (2 : ℤ) ^ d.roundBits * ((2 * d.m * d.U : ℤ) + (d.U : ℤ)) ≤
        (2 : ℤ) ^ d.roundBits * (d.Cstar : ℤ) := mul_le_mul_of_nonneg_left hC h2B_nn
    linarith
  have h2B_nn : (0 : ℤ) ≤ (2 : ℤ) ^ d.roundBits := pow_nonneg (by decide) _
  refine ⟨?_, ?_, ?_⟩
  · intro e
    by_cases h1 : e.val < d.m
    · have he_eq : e = d.eOrig ⟨e.val, h1⟩ := Fin.ext rfl
      rw [he_eq]; dsimp only [N]; rw [d.dyadicSnap_eOrig, d.capStar_eOrig]
      by_cases hc : 0 < d.cap ⟨e.val, h1⟩
      · simp only [hc, ite_true]; exact ⟨(horig_approx _ hc).1, (horig_approx _ hc).2.1⟩
      · rw [show d.snapOrig D num ⟨e.val, h1⟩ = 0 by unfold snapOrig; rw [if_neg hc]]
        exact ⟨le_rfl, mul_nonneg h2B_nn (Nat.cast_nonneg _)⟩
    · by_cases h2 : e.val < d.m + d.n
      · have he_eq : e = d.eAuxIn ⟨e.val - d.m, by omega⟩ := Fin.ext (by simp [eAuxIn]; omega)
        rw [he_eq]; dsimp only [N]; rw [d.dyadicSnap_eAuxIn, d.capStar_eAuxIn]
        exact ⟨le_max_left _ _, max_le (mul_nonneg h2B_nn (Nat.cast_nonneg _)) ((le_abs_self _).trans (hres_le _))⟩
      · have hvlt : e.val - (d.m + d.n) < d.n := by have := e.isLt; simp [mStar] at *; omega
        have he_eq : e = d.eAuxOut ⟨e.val - (d.m + d.n), hvlt⟩ := Fin.ext (by simp [eAuxOut]; omega)
        rw [he_eq]; dsimp only [N]; rw [d.dyadicSnap_eAuxOut, d.capStar_eAuxOut]
        exact ⟨le_max_left _ _, max_le (mul_nonneg h2B_nn (Nat.cast_nonneg _)) ((neg_le_abs _).trans (hres_le _))⟩
  · intro v
    by_cases hv : v.val < d.n
    · have hv_eq : v = d.vOrig ⟨v.val, hv⟩ := Fin.ext rfl
      rw [hv_eq, d.graphStar_inflow_orig, d.demStar_vOrig]
      dsimp only [N]; simp only [dyadicSnap_eOrig, dyadicSnap_eAuxIn, dyadicSnap_eAuxOut]
      have horig : ∑ i : Fin d.m, (if 0 < d.cap i then
          ((if d.head i = ⟨v.val, hv⟩ then d.snapOrig D num i else 0) -
           (if d.tail i = ⟨v.val, hv⟩ then d.snapOrig D num i else 0)) else 0) =
          ∑ i : Fin d.m, ((if d.head i = ⟨v.val, hv⟩ then d.snapOrig D num i else 0) -
            (if d.tail i = ⟨v.val, hv⟩ then d.snapOrig D num i else 0)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hc : 0 < d.cap i
        · rw [if_pos hc]
        · rw [if_neg hc, show d.snapOrig D num i = 0 by unfold snapOrig; rw [if_neg hc]]; simp
      rw [horig]
      set r := d.snapResDem D num ⟨v.val, hv⟩
      have hr_eq : r = (2 : ℤ) ^ d.roundBits * d.dem ⟨v.val, hv⟩ -
          ∑ i : Fin d.m, ((if d.head i = ⟨v.val, hv⟩ then d.snapOrig D num i else 0) -
            (if d.tail i = ⟨v.val, hv⟩ then d.snapOrig D num i else 0)) := rfl
      rcases le_total 0 r with hr | hr
      · rw [max_eq_right hr, max_eq_left (by omega)]; linarith
      · rw [max_eq_left hr, max_eq_right (by omega)]; linarith
    · have hv_eq : v = d.vStar := Fin.ext (by have := v.isLt; simp [nStar, vStar] at *; omega)
      subst hv_eq
      rw [d.graphStar_inflow_vStar, d.demStar_vStar, mul_zero]
      dsimp only [N]; simp only [dyadicSnap_eAuxIn, dyadicSnap_eAuxOut]
      have hpair : ∑ i : Fin d.n, (max 0 (-d.snapResDem D num i) - max 0 (d.snapResDem D num i)) =
          -(∑ i : Fin d.n, d.snapResDem D num i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        set r := d.snapResDem D num i
        rcases le_total 0 r with hr | hr
        · rw [max_eq_right hr, max_eq_left (by omega)]; omega
        · rw [max_eq_left hr, max_eq_right (by omega)]; omega
      rw [hpair]; unfold snapResDem
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_zero, zero_sub, neg_neg, Finset.sum_comm]
      refine Finset.sum_eq_zero fun e _ => by simp [Finset.sum_sub_distrib]
  · rw [div_le_iff₀ (pow_pos (by norm_num) _ : (0 : ℝ) < (2 : ℝ) ^ d.roundBits)]
    have hdiff : (d.costStarInt N : ℝ) - (2 ^ d.roundBits : ℝ) * d.costStarReal (fun e => (num e : ℝ) / D) ≤
        (d.m : ℝ) * (d.U : ℝ) + 2 * (d.m : ℝ) * (d.Mbig : ℝ) := by
      unfold costStarInt costStarReal
      rw [Int.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, d.sum_mStar]
      have horig_cost : ∑ i : Fin d.m,
          (((d.costStar (d.eOrig i) * N (d.eOrig i) : ℤ) : ℝ) -
           (2 ^ d.roundBits : ℝ) * ((d.costStar (d.eOrig i) : ℝ) * ((num (d.eOrig i) : ℝ) / D))) ≤
          (d.m : ℝ) * (d.U : ℝ) := by
        calc ∑ i : Fin d.m, _ ≤ ∑ _i : Fin d.m, (d.U : ℝ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              dsimp only [N]; rw [d.dyadicSnap_eOrig, d.costStar_eOrig]
              by_cases hc : 0 < d.cap i
              · simp only [hc, ite_true]
                have ⟨_, _, hle, hgap⟩ := horig_approx i hc
                have ⟨hlo, hhi⟩ := d.cost_bounds i
                have hc_abs : |(d.cost i : ℝ)| ≤ (d.U : ℝ) := abs_le.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
                push_cast
                have hrew : (d.cost i : ℝ) * (d.snapOrig D num i : ℝ) -
                    (2 ^ d.roundBits : ℝ) * ((d.cost i : ℝ) * ((num (d.eOrig i) : ℝ) / D)) =
                    (d.cost i : ℝ) * ((d.snapOrig D num i : ℝ) -
                      (2 ^ d.roundBits : ℝ) * ((num (d.eOrig i) : ℝ) / D)) := by ring
                rw [hrew]
                have hdiff_abs : |(d.snapOrig D num i : ℝ) -
                    (2 ^ d.roundBits : ℝ) * ((num (d.eOrig i) : ℝ) / D)| ≤ 1 := by
                  rw [abs_le]; constructor <;> linarith
                calc _ ≤ |_| := le_abs_self _
                  _ = |_| * |_| := abs_mul _ _
                  _ ≤ (d.U : ℝ) * 1 := mul_le_mul hc_abs hdiff_abs (abs_nonneg _) (Nat.cast_nonneg _)
                  _ = (d.U : ℝ) := mul_one _
              · rw [show d.snapOrig D num i = 0 by unfold snapOrig; rw [if_neg hc]]
                simp only [hc, ite_false, mul_zero, Int.cast_zero, zero_sub]
                have hnum0 : (0 : ℝ) ≤ (num (d.eOrig i) : ℝ) / D := (hfeas.1 (d.eOrig i)).1
                have h2B_R : (0 : ℝ) ≤ (2 ^ d.roundBits : ℝ) := pow_nonneg (by norm_num) _
                have hM_R : (0 : ℝ) ≤ ((d.Mbig : ℤ) : ℝ) := by simp
                have : (0 : ℝ) ≤ (2 ^ d.roundBits : ℝ) * (((d.Mbig : ℤ) : ℝ) * ((num (d.eOrig i) : ℝ) / D)) :=
                  mul_nonneg h2B_R (mul_nonneg hM_R hnum0)
                linarith [Nat.cast_nonneg (α := ℝ) d.U]
          _ = (d.m : ℝ) * (d.U : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have haux_cost : (∑ i : Fin d.n,
            (((d.costStar (d.eAuxIn i) * N (d.eAuxIn i) : ℤ) : ℝ) -
             (2 ^ d.roundBits : ℝ) * ((d.costStar (d.eAuxIn i) : ℝ) * ((num (d.eAuxIn i) : ℝ) / D)))) +
          (∑ i : Fin d.n,
            (((d.costStar (d.eAuxOut i) * N (d.eAuxOut i) : ℤ) : ℝ) -
             (2 ^ d.roundBits : ℝ) * ((d.costStar (d.eAuxOut i) : ℝ) * ((num (d.eAuxOut i) : ℝ) / D)))) ≤
          2 * (d.m : ℝ) * (d.Mbig : ℝ) := by
        rw [← Finset.sum_add_distrib]
        calc ∑ i : Fin d.n, _
            ≤ ∑ i : Fin d.n, (d.Mbig : ℝ) * ∑ j : Fin d.m,
                ((if d.head j = i then (1 : ℝ) else 0) + (if d.tail j = i then (1 : ℝ) else 0)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              simp only [costStar_eAuxIn, costStar_eAuxOut, Int.cast_mul, Int.cast_natCast]
              dsimp only [N]; simp only [dyadicSnap_eAuxIn, dyadicSnap_eAuxOut]
              have hsum_abs : ((max 0 (d.snapResDem D num i) : ℤ) : ℝ) +
                  ((max 0 (-d.snapResDem D num i) : ℤ) : ℝ) = |(d.snapResDem D num i : ℝ)| := by
                set r := d.snapResDem D num i
                rcases le_total 0 r with hr | hr
                · rw [max_eq_right hr, max_eq_left (by omega), abs_of_nonneg (by exact_mod_cast hr)]; simp
                · rw [max_eq_left hr, max_eq_right (by omega), abs_of_nonpos (by exact_mod_cast hr)]; simp
              have hf_bal := hfeas.2 (d.vOrig i)
              rw [d.graphStar_inflow_orig, d.demStar_vOrig] at hf_bal
              have hres_eq : (d.snapResDem D num i : ℝ) =
                  (2 ^ d.roundBits : ℝ) * ((num (d.eAuxIn i) : ℝ) / D - (num (d.eAuxOut i) : ℝ) / D) +
                  ∑ j : Fin d.m, if 0 < d.cap j then
                    let err := (2 ^ d.roundBits : ℝ) * ((num (d.eOrig j) : ℝ) / D) - (d.snapOrig D num j : ℝ)
                    (if d.head j = i then err else 0) - (if d.tail j = i then err else 0) else 0 := by
                unfold snapResDem; push_cast; rw [← hf_bal]
                have hN0 : ∑ j : Fin d.m, ((if d.head j = i then (d.snapOrig D num j : ℝ) else 0) -
                    (if d.tail j = i then (d.snapOrig D num j : ℝ) else 0)) =
                    ∑ j : Fin d.m, if 0 < d.cap j then
                      ((if d.head j = i then (d.snapOrig D num j : ℝ) else 0) -
                       (if d.tail j = i then (d.snapOrig D num j : ℝ) else 0)) else 0 := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  by_cases hc : 0 < d.cap j
                  · rw [if_pos hc]
                  · rw [if_neg hc, show d.snapOrig D num j = 0 by unfold snapOrig; rw [if_neg hc]]; simp
                rw [hN0]
                have hsub : (2 ^ d.roundBits : ℝ) * (∑ j : Fin d.m, (if 0 < d.cap j then
                      ((if d.head j = i then (num (d.eOrig j) : ℝ) / D else 0) -
                       (if d.tail j = i then (num (d.eOrig j) : ℝ) / D else 0)) else 0)) -
                    (∑ j : Fin d.m, (if 0 < d.cap j then
                      ((if d.head j = i then (d.snapOrig D num j : ℝ) else 0) -
                       (if d.tail j = i then (d.snapOrig D num j : ℝ) else 0)) else 0)) =
                    ∑ j : Fin d.m, (if 0 < d.cap j then
                      let err := (2 ^ d.roundBits : ℝ) * ((num (d.eOrig j) : ℝ) / D) - (d.snapOrig D num j : ℝ)
                      (if d.head j = i then err else 0) - (if d.tail j = i then err else 0) else 0) := by
                  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
                linarith
              have hres_abs : |(d.snapResDem D num i : ℝ)| ≤
                  (2 ^ d.roundBits : ℝ) * ((num (d.eAuxIn i) : ℝ) / D + (num (d.eAuxOut i) : ℝ) / D) +
                  ∑ j : Fin d.m, ((if d.head j = i then (1 : ℝ) else 0) + (if d.tail j = i then (1 : ℝ) else 0)) := by
                rw [hres_eq]
                have ha : |(2 ^ d.roundBits : ℝ) * ((num (d.eAuxIn i) : ℝ) / D - (num (d.eAuxOut i) : ℝ) / D)| ≤
                    (2 ^ d.roundBits : ℝ) * ((num (d.eAuxIn i) : ℝ) / D + (num (d.eAuxOut i) : ℝ) / D) := by
                  have h2B_pos : (0 : ℝ) < (2 : ℝ) ^ d.roundBits := pow_pos (by norm_num) _
                  rw [abs_mul, abs_of_pos h2B_pos]
                  refine mul_le_mul_of_nonneg_left ?_ h2B_pos.le
                  have hx := (hfeas.1 (d.eAuxIn i)).1; have hy := (hfeas.1 (d.eAuxOut i)).1
                  rw [abs_le]; constructor <;> linarith
                have hb : |∑ j : Fin d.m, if 0 < d.cap j then
                    let err := (2 ^ d.roundBits : ℝ) * ((num (d.eOrig j) : ℝ) / D) - (d.snapOrig D num j : ℝ)
                    (if d.head j = i then err else 0) - (if d.tail j = i then err else 0) else 0| ≤
                    ∑ j : Fin d.m, ((if d.head j = i then (1 : ℝ) else 0) + (if d.tail j = i then (1 : ℝ) else 0)) := by
                  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
                  by_cases hc : 0 < d.cap j
                  · rw [if_pos hc]
                    have ⟨_, _, hle, hgap⟩ := horig_approx j hc
                    have herr : |(2 ^ d.roundBits : ℝ) * ((num (d.eOrig j) : ℝ) / D) -
                        (d.snapOrig D num j : ℝ)| ≤ 1 := by
                      rw [abs_of_nonneg (by linarith)]; exact hgap
                    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
                    · split_ifs; exact herr; simp
                    · split_ifs; exact herr; simp
                  · rw [if_neg hc, abs_zero]; positivity
                exact (abs_add_le _ _).trans (add_le_add ha hb)
              have hrew : (d.Mbig : ℝ) * ((max 0 (d.snapResDem D num i) : ℤ) : ℝ) -
                  (2 ^ d.roundBits : ℝ) * ((d.Mbig : ℝ) * ((num (d.eAuxIn i) : ℝ) / D)) +
                  ((d.Mbig : ℝ) * ((max 0 (-d.snapResDem D num i) : ℤ) : ℝ) -
                  (2 ^ d.roundBits : ℝ) * ((d.Mbig : ℝ) * ((num (d.eAuxOut i) : ℝ) / D))) =
                  (d.Mbig : ℝ) * ((((max 0 (d.snapResDem D num i) : ℤ) : ℝ) +
                    ((max 0 (-d.snapResDem D num i) : ℤ) : ℝ)) -
                    (2 ^ d.roundBits : ℝ) * ((num (d.eAuxIn i) : ℝ) / D + (num (d.eAuxOut i) : ℝ) / D)) := by ring
              rw [hrew, hsum_abs]
              exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
          _ = 2 * (d.m : ℝ) * (d.Mbig : ℝ) := by
              rw [← Finset.mul_sum, Finset.sum_comm]
              have hinner : ∀ j : Fin d.m, ∑ i : Fin d.n,
                  ((if d.head j = i then (1 : ℝ) else 0) + (if d.tail j = i then (1 : ℝ) else 0)) = 2 := fun j => by
                rw [Finset.sum_add_distrib]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; norm_num
              simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      linarith
    have h2B_big : 16 * ((d.m : ℝ) * (d.U : ℝ) + 2 * (d.m : ℝ) * (d.Mbig : ℝ)) ≤
        ((2 : ℝ) ^ d.roundBits) := by
      by_cases hm0 : d.m = 0
      · rw [hm0]; simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
        exact pow_nonneg (by norm_num) _
      · have h1 : 16 * (d.m * d.U + 2 * d.m * d.Mbig) ≤ 64 * (d.m + d.n + 1) * (d.Mbig + 1) := by
          have hUm : d.U ≤ d.Mbig := by
            have hm1 : 1 ≤ d.m := Nat.pos_of_ne_zero hm0
            have hU2 : d.U ≤ d.U * d.U := Nat.le_mul_self d.U
            have hM : d.Mbig = 2 * (d.m * (d.U * d.U)) + 2 := by unfold Mbig; ring
            have hmU : d.U * d.U ≤ d.m * (d.U * d.U) := Nat.le_mul_of_pos_left _ hm1
            omega
          calc 16 * (d.m * d.U + 2 * d.m * d.Mbig)
              ≤ 16 * (d.m * d.Mbig + 2 * d.m * d.Mbig) :=
                Nat.mul_le_mul_left 16 (Nat.add_le_add_right (Nat.mul_le_mul_left d.m hUm) _)
            _ = 48 * (d.m * d.Mbig) := by ring
            _ ≤ 64 * ((d.m + d.n + 1) * (d.Mbig + 1)) :=
                Nat.mul_le_mul (by decide) (Nat.mul_le_mul (by omega) (by omega))
            _ = 64 * (d.m + d.n + 1) * (d.Mbig + 1) := by ring
        have h2 : ((16 * (d.m * d.U + 2 * d.m * d.Mbig) : ℕ) : ℝ) ≤ ((2 ^ d.roundBits : ℕ) : ℝ) :=
          Nat.cast_le.mpr (h1.trans d.two_pow_roundBits_ge)
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h2
        exact h2
    linarith only [hdiff, h2B_big]

/-! ## 7. Full boosting induction (`T` rounds → gap `< 1` → exact optimality!) -/

def boostRounds : ℕ := 2 * Nat.log 2 (4 * d.m * d.U ^ 2 + 4) + 4

theorem boost_step_gap_contract (hsum : ∑ v : Fin d.n, d.dem v = 0)
    {f_t f_cand : Fin d.mStar → ℤ} {P_t P_next : Fin d.nStar → ℤ}
    (hf_t : d.FeasibleStarZ f_t) (hf_cand : d.FeasibleStarZ f_cand)
    (hv : (d.boostMinCostData f_t P_t).Valid)
    (y : Output) (hy : MinCostInput.acceptsDual ⟨d.boostMinCostData f_t P_t, hv⟩ y)
    (hround_cost : (d.costStarInt f_cand : ℝ) ≤ d.costStarReal y.flow + 1 / 16)
    (hP_next : ∀ v : Fin d.nStar,
      |d.clampPot (fun u => ((P_t u : ℝ) / d.Qp + y.price u) -
          ((P_t d.vStar : ℝ) / d.Qp + y.price d.vStar)) v - (P_next v : ℝ) / d.Qp| ≤
        1 / (d.Qp : ℝ)) :
    let f_next := if d.costStarInt f_cand ≤ d.costStarInt f_t then f_cand else f_t
    let p_t : Fin d.nStar → ℝ := fun v => (P_t v : ℝ) / d.Qp
    let p_next : Fin d.nStar → ℝ := fun v => (P_next v : ℝ) / d.Qp
    d.FeasibleStarZ f_next ∧
    d.costStarInt f_next ≤ d.costStarInt f_t ∧
    (d.costStarInt f_next : ℝ) - d.dualStar p_next ≤
      (1 / 4 : ℝ) * ((d.costStarInt f_t : ℝ) - d.dualStar p_t) + 1 / 4 := by
  intro f_next p_t p_next
  have hfeas_next : d.FeasibleStarZ f_next := by dsimp only [f_next]; split_ifs <;> assumption
  have hcost_le_t : d.costStarInt f_next ≤ d.costStarInt f_t := by
    dsimp only [f_next]; split_ifs with h
    · exact h
    · exact le_rfl
  have hcost_le_cand : (d.costStarInt f_next : ℝ) ≤ (d.costStarInt f_cand : ℝ) := by
    dsimp only [f_next]; split_ifs with h
    · exact le_rfl
    · exact_mod_cast le_of_not_ge h
  have ⟨_, hfrac⟩ := d.boost_fractional_gap_contract f_t P_t hf_t hv y hy
  have hclamp := d.dualStar_clampPot_ge hsum (fun u => p_t u + y.price u)
  have hround_p := d.dualStar_round_ge
    (d.clampPot (fun u => (p_t u + y.price u) - (p_t d.vStar + y.price d.vStar))) p_next hP_next
  exact ⟨hfeas_next, hcost_le_t, by linarith⟩

theorem initial_gap_le {f0 : Fin d.m → ℕ} (hf0 : d.Feasible f0) :
    ((d.costStarInt (d.extendFlow f0) : ℝ) - d.dualStar 0) ≤ 2 * (d.m : ℝ) * (d.U : ℝ) ^ 2 := by
  have ⟨_, hcost_eq, _⟩ := d.extendFlow_feasible hf0
  have ⟨_, hhi⟩ := d.flowCost_abs_le hf0.1
  have hdual0 : -(d.m * d.U ^ 2 : ℝ) ≤ d.dualStar 0 := by
    unfold dualStar
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, add_zero, sub_zero]
    have hsum_eq := d.sum_if_orig_const (-((d.U ^ 2 : ℕ) : ℝ))
    have h1 : ∑ e : Fin d.mStar, (if e.val < d.m then -((d.U ^ 2 : ℕ) : ℝ) else 0) ≤
        ∑ e : Fin d.mStar, (d.capStar e : ℝ) * min 0 (d.costStar e : ℝ) := by
      refine Finset.sum_le_sum fun e _ => ?_
      by_cases h1 : e.val < d.m
      · rw [if_pos h1]
        have he_eq : e = d.eOrig ⟨e.val, h1⟩ := Fin.ext rfl
        rw [he_eq, d.capStar_eOrig, d.costStar_eOrig]
        by_cases hc : 0 < d.cap ⟨e.val, h1⟩
        · simp only [hc, ite_true]
          have ⟨hlo, _⟩ := d.cost_bounds ⟨e.val, h1⟩
          have hcapu : (d.cap ⟨e.val, h1⟩ : ℝ) ≤ (d.U : ℝ) := by exact_mod_cast d.cap_le_U ⟨e.val, h1⟩
          have hmin_ge : -(d.U : ℝ) ≤ min 0 (d.cost ⟨e.val, h1⟩ : ℝ) :=
            le_min (by linarith [Nat.cast_nonneg (α := ℝ) d.U]) (by exact_mod_cast hlo)
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (d.cap ⟨e.val, h1⟩)]
        · simp only [hc, ite_false]
          rw [min_eq_left (by positivity : (0 : ℝ) ≤ ((d.Mbig : ℤ) : ℝ)), mul_zero]
          have : (0 : ℝ) ≤ ((d.U ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith
      · rw [if_neg h1]
        have hcostM : d.costStar e = (d.Mbig : ℤ) := by unfold costStar; rw [dif_neg h1]
        rw [hcostM, min_eq_left (by positivity : (0 : ℝ) ≤ ((d.Mbig : ℤ) : ℝ)), mul_zero]
    push_cast at h1 hsum_eq; linarith
  have hcost_R : (d.costStarInt (d.extendFlow f0) : ℝ) ≤ (d.m * d.U ^ 2 : ℝ) := by
    rw [hcost_eq]; exact_mod_cast hhi
  linarith

theorem gap_lt_one_after_boostRounds (G : ℕ → ℝ)
    (h0 : G 0 ≤ 2 * (d.m : ℝ) * (d.U : ℝ) ^ 2)
    (hstep : ∀ t, G (t + 1) ≤ (1 / 4 : ℝ) * G t + 1 / 4) :
    G d.boostRounds < 1 := by
  have hind : ∀ t : ℕ, G t - 1 / 3 ≤ (1 / 4 : ℝ) ^ t * (G 0 - 1 / 3) := by
    intro t; induction t with
    | zero => simp
    | succ t ih =>
      have hs := hstep t
      have hmul := mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [pow_succ']; linarith
  have hT := hind d.boostRounds
  have h4pow : (4 * d.m * d.U ^ 2 + 4 : ℝ) ≤ (4 : ℝ) ^ d.boostRounds := by
    have hlog := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (4 * d.m * d.U ^ 2 + 4)
    have h2 : 2 ^ (Nat.log 2 (4 * d.m * d.U ^ 2 + 4) + 1) ≤ 4 ^ d.boostRounds :=
      calc 2 ^ (Nat.log 2 (4 * d.m * d.U ^ 2 + 4) + 1)
          ≤ 2 ^ (2 * d.boostRounds) :=
            Nat.pow_le_pow_right (by decide) (by unfold boostRounds; omega)
        _ = (2 ^ 2) ^ d.boostRounds := pow_mul 2 2 d.boostRounds
        _ = 4 ^ d.boostRounds := rfl
    exact_mod_cast hlog.le.trans h2
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ d.boostRounds := by positivity
  rw [show (1 / 4 : ℝ) ^ d.boostRounds = 1 / (4 : ℝ) ^ d.boostRounds by rw [one_div, inv_pow, one_div]] at hT
  have hbound : (1 / (4 : ℝ) ^ d.boostRounds) * (G 0 - 1 / 3) ≤ 1 / 2 := by
    rw [one_div, inv_mul_le_iff₀ h4pos]; nlinarith
  linarith

theorem dualStar_le_dualObj_restrict (p : Fin d.nStar → ℝ) :
    d.dualStar p ≤ d.dualObj (fun v => p (d.vOrig v)) := by
  unfold dualStar dualObj
  have hdem : ∑ v : Fin d.nStar, p v * (d.demStar v : ℝ) =
      ∑ v : Fin d.n, p (d.vOrig v) * (d.dem v : ℝ) := by
    rw [d.sum_nStar]; simp only [demStar_vStar, Int.cast_zero, mul_zero, add_zero, demStar_vOrig]
  have hedge : ∑ e : Fin d.mStar,
      (d.capStar e : ℝ) * min 0 ((d.costStar e : ℝ) + p (d.tailStar e) - p (d.headStar e)) ≤
      ∑ e : Fin d.m, (d.cap e : ℝ) *
        min 0 ((d.cost e : ℝ) + p (d.vOrig (d.tail e)) - p (d.vOrig (d.head e))) := by
    rw [d.sum_mStar]
    have haux1 : ∑ i : Fin d.n, (d.capStar (d.eAuxIn i) : ℝ) *
        min 0 ((d.costStar (d.eAuxIn i) : ℝ) + p (d.tailStar (d.eAuxIn i)) - p (d.headStar (d.eAuxIn i))) ≤ 0 :=
      Finset.sum_nonpos fun _ _ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (min_le_left _ _)
    have haux2 : ∑ i : Fin d.n, (d.capStar (d.eAuxOut i) : ℝ) *
        min 0 ((d.costStar (d.eAuxOut i) : ℝ) + p (d.tailStar (d.eAuxOut i)) - p (d.headStar (d.eAuxOut i))) ≤ 0 :=
      Finset.sum_nonpos fun _ _ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (min_le_left _ _)
    have horig : ∑ i : Fin d.m, (d.capStar (d.eOrig i) : ℝ) *
        min 0 ((d.costStar (d.eOrig i) : ℝ) + p (d.tailStar (d.eOrig i)) - p (d.headStar (d.eOrig i))) ≤
        ∑ e : Fin d.m, (d.cap e : ℝ) *
          min 0 ((d.cost e : ℝ) + p (d.vOrig (d.tail e)) - p (d.vOrig (d.head e))) := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hc : 0 < d.cap i
      · simp [hc]
      · have hc0 : d.cap i = 0 := by omega
        rw [hc0, Nat.cast_zero, zero_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (min_le_left _ _)
    linarith
  linarith

theorem exact_optimal_of_star_gap_lt_one {f : Fin d.mStar → ℤ} (hf : d.FeasibleStarZ f)
    (hcost : d.costStarInt f ≤ (d.m * d.U ^ 2 : ℤ))
    (p : Fin d.nStar → ℝ) (hgap : (d.costStarInt f : ℝ) - d.dualStar p < 1) :
    let fG : Fin d.m → ℕ := fun e => (f (d.eOrig e)).toNat
    let pG : Fin d.n → ℝ := fun v => p (d.vOrig v)
    d.Feasible fG ∧
    (d.flowCost (fun e => (fG e : ℤ)) : ℝ) < d.dualObj pG + 1 ∧
    (∀ g : Fin d.m → ℕ, d.Feasible g →
      d.flowCost (fun e => (fG e : ℤ)) ≤ d.flowCost (fun e => (g e : ℤ))) := by
  intro fG pG
  have ⟨_, hfeasG, hcostG⟩ := d.restrict_of_costStarInt_le hf hcost
  have hdual_le := d.dualStar_le_dualObj_restrict p
  have hgapG : (d.flowCost (fun e => (fG e : ℤ)) : ℝ) < d.dualObj pG + 1 := by
    rw [hcostG]; linarith
  exact ⟨hfeasG, hgapG, d.optimal_of_dual_gap_lt_one hfeasG pG hgapG⟩

end ExactMCData

end Formalgo.Algorithms.Flow.LLMUnchecked.ExactMinCost
