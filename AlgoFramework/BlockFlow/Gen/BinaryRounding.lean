import Mathlib
import BlockFlow.Core.Graph
import Engine.Dynamics
import Engine.PathBudget
import BlockFlow.Gen.BinaryRounding.Cycle

/-!
# Binary rounding of dyadic flows by Euler tours (task G6)

This module states the binary-rounding theorem for flows on a directed
multigraph.  A rational flow whose net inflow is integral at every vertex can
be rounded to an integral flow with the same net inflow, no larger cost and
the same integral box bounds.  The algorithmic version works with numerators
over a common power-of-two denominator `2 ^ j`, repeatedly flipping sign
choices on an Euler-tour decomposition of the arcs with odd numerators and
then dividing every numerator by two.

The executable algorithm and its framework work bound are task G6b (later).
-/

namespace BlockFlow.Gen.BinaryRounding

open BlockFlow (Digraph)

/-! ## Mathematical statement -/

/-- `x` has integral net inflow at every vertex. -/
def HasIntegralInflow {n m : ℕ} (G : Digraph n m) (x : Fin m → ℚ) : Prop :=
  ∀ v : Fin n, ∃ z : ℤ, G.inflow x v = (z : ℚ)

/-- A dyadic flow represented by numerators `N` over denominator `2 ^ j`. -/
def scaledFlow {m : ℕ} (N : Fin m → ℤ) (j : ℕ) : Fin m → ℚ :=
  fun e => (N e : ℚ) / (2 : ℚ) ^ j

/-- The dyadic form of binary rounding, matching the algorithm's input
representation.  Integral net inflow is expressed by divisibility of the
integer numerator inflow by `2 ^ j`. -/
-- Sketch: Port the legacy proof in `AlgoFramework/BlockFlow/briefs/legacy/Rounding.lean.txt`
-- (dyadic circulation rounding by odd-edge cycle cancellation, p passes; it builds on
-- `Scaling.lean.txt`) onto `BlockFlow.Digraph`. Induction on j. Step (j ≥ 1): the arcs with
-- odd `N e` have even undirected degree at every vertex, because `G.inflow N v` is even.
-- Remove one cycle at a time as in the legacy file, choosing the orientation with
-- nonpositive cost change. That yields `N'` with all entries even, the same inflow, the
-- same bounds (odd entries were strictly inside the even bounds 2^j lo, 2^j hi) and no
-- larger cost. Then `N'/2` over `2^(j-1)` satisfies the hypotheses; apply induction.
private lemma inflow_int_cast {n m : ℕ} (G : BlockFlow.Digraph n m) (y : Fin m → ℤ) (v : Fin n) :
    G.inflow (fun e : Fin m => (y e : ℚ)) v = ((G.inflow y v : ℤ) : ℚ) := by
  unfold Digraph.inflow
  push_cast
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> simp

private lemma inflow_scaledFlow {n m : ℕ} (G : BlockFlow.Digraph n m) (N : Fin m → ℤ) (j : ℕ)
    (v : Fin n) :
    G.inflow (scaledFlow N j) v = ((G.inflow N v : ℤ) : ℚ) / (2 : ℚ) ^ j := by
  have hsmul : scaledFlow N j = ((2 : ℚ) ^ j)⁻¹ • (fun e : Fin m => (N e : ℚ)) := by
    funext e
    simp [scaledFlow, div_eq_inv_mul]
  rw [hsmul, G.inflow_smul]
  rw [inflow_int_cast]
  field_simp

private lemma sum_cost_cast {m : ℕ} (cost y : Fin m → ℤ) :
    (∑ e, (cost e : ℚ) * (y e : ℚ)) = ((∑ e, cost e * y e : ℤ) : ℚ) := by
  push_cast
  apply Finset.sum_congr rfl
  intro e _
  ring

private lemma sum_cost_scaled {m : ℕ} (cost N : Fin m → ℤ) (j : ℕ) :
    (∑ e, (cost e : ℚ) * scaledFlow N j e) =
      ((∑ e, cost e * N e : ℤ) : ℚ) / (2 : ℚ) ^ j := by
  have hterm : ∀ e : Fin m,
      (cost e : ℚ) * scaledFlow N j e =
        ((cost e * N e : ℤ) : ℚ) / (2 : ℚ) ^ j := by
    intro e
    unfold scaledFlow
    push_cast
    ring
  rw [Finset.sum_congr rfl fun e _ => hterm e, ← Finset.sum_div]
  congr 1
  push_cast
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem exists_integral_rounding_dyadic {n m : ℕ} (G : BlockFlow.Digraph n m)
    (lo hi cost : Fin m → ℤ) (j : ℕ) (N : Fin m → ℤ)
    (hlo : ∀ e : Fin m, (2 : ℤ) ^ j * lo e ≤ N e)
    (hhi : ∀ e : Fin m, N e ≤ (2 : ℤ) ^ j * hi e)
    (hin : ∀ v : Fin n, (2 : ℤ) ^ j ∣ G.inflow N v) :
    ∃ y : Fin m → ℤ,
      (∀ e : Fin m, lo e ≤ y e ∧ y e ≤ hi e) ∧
      G.inflow (fun e : Fin m => (y e : ℚ)) = G.inflow (scaledFlow N j) ∧
      (∑ e, (cost e : ℚ) * (y e : ℚ)) ≤
        ∑ e, (cost e : ℚ) * scaledFlow N j e := by
  classical
  let net : Network (Fin n) (Fin m) := ⟨G.tail, G.head⟩
  have hnetIn : ∀ (M : Fin m → ℤ) (v : Fin n), netIn net M v = G.inflow M v := by
    intro M v
    rfl
  have hmain : ∀ (k : ℕ) (M : Fin m → ℤ),
      (∀ e, (2 : ℤ) ^ k * lo e ≤ M e) →
      (∀ e, M e ≤ (2 : ℤ) ^ k * hi e) →
      (∀ v, (2 : ℤ) ^ k ∣ G.inflow M v) →
      ∃ y : Fin m → ℤ,
        (∀ e, lo e ≤ y e ∧ y e ≤ hi e) ∧
        (∀ v, (2 : ℤ) ^ k * G.inflow y v = G.inflow M v) ∧
        (2 : ℤ) ^ k * (∑ e, cost e * y e) ≤ ∑ e, cost e * M e := by
    intro k
    induction k with
    | zero =>
      intro M hMlo hMhi hMin
      refine ⟨M, fun e => ⟨?_, ?_⟩, fun v => ?_, ?_⟩
      · simpa using hMlo e
      · simpa using hMhi e
      · simp
      · simp
    | succ k ih =>
      intro M hMlo hMhi hMin
      let L : Fin m → ℤ := fun e => (2 : ℤ) ^ k * lo e
      let H : Fin m → ℤ := fun e => (2 : ℤ) ^ k * hi e
      have hMlo' : ∀ e, 2 * L e ≤ M e := by
        intro e
        have h := hMlo e
        have hpow : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by rw [pow_succ]; ring
        rw [hpow] at h
        simpa [L, mul_assoc] using h
      have hMhi' : ∀ e, M e ≤ 2 * H e := by
        intro e
        have h := hMhi e
        have hpow : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by rw [pow_succ]; ring
        rw [hpow] at h
        simpa [H, mul_assoc] using h
      have hMinEven : ∀ v, Even (netIn net M v) := by
        intro v
        rw [hnetIn]
        obtain ⟨z, hz⟩ := hMin v
        have hpow : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by rw [pow_succ]; ring
        rw [hpow] at hz
        refine ⟨(2 : ℤ) ^ k * z, ?_⟩
        rw [hz]; ring
      obtain ⟨M1, hM1even, hM1bounds, hM1inflow, hM1cost⟩ :=
        rounding_step net L H M cost hMlo' hMhi' hMinEven
      have hM1inflowG : ∀ v, G.inflow M1 v = G.inflow M v := by
        intro v
        have := congrFun hM1inflow v
        rw [hnetIn, hnetIn] at this
        exact this
      let M2 : Fin m → ℤ := fun e => M1 e / 2
      have hM1_eq : ∀ e, M1 e = 2 * M2 e := by
        intro e
        obtain ⟨r, hr⟩ := hM1even e
        dsimp only [M2]
        rw [hr]
        have h2 : r + r = 2 * r := by ring
        have hdiv : (2 * r) / 2 = r := by
          exact Int.mul_ediv_cancel_left r (by norm_num)
        rw [h2, hdiv]
      have hM2lo : ∀ e, (2 : ℤ) ^ k * lo e ≤ M2 e := by
        intro e
        have hb := (hM1bounds e).1
        have h2 := hM1_eq e
        have hb' : 2 * L e ≤ 2 * M2 e := by simpa [h2] using hb
        simp only [L] at hb'
        omega
      have hM2hi : ∀ e, M2 e ≤ (2 : ℤ) ^ k * hi e := by
        intro e
        have hb := (hM1bounds e).2
        have h2 := hM1_eq e
        have hb' : 2 * M2 e ≤ 2 * H e := by simpa [h2] using hb
        simp only [H] at hb'
        omega
      have hM2inflow : ∀ v, (2 : ℤ) ^ k ∣ G.inflow M2 v := by
        intro v
        obtain ⟨z, hz⟩ := hMin v
        have hpow : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by rw [pow_succ]; ring
        rw [hpow] at hz
        have hlin : G.inflow M1 v = 2 * G.inflow M2 v := by
          have hfun : M1 = (2 : ℤ) • M2 := by
            funext e; simp [hM1_eq e]
          rw [hfun, G.inflow_smul]
        have heq : 2 * G.inflow M2 v = 2 * ((2 : ℤ) ^ k * z) := by
          rw [← hlin, hM1inflowG v, hz]
          ring
        have hcancel : G.inflow M2 v = (2 : ℤ) ^ k * z :=
          mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) heq
        exact ⟨z, hcancel⟩
      obtain ⟨y, hybounds, hyinflow, hycost⟩ := ih M2 hM2lo hM2hi hM2inflow
      refine ⟨y, hybounds, fun v => ?_, ?_⟩
      · have h1 := hyinflow v
        have h2 := hM1_eq
        have hlin : G.inflow M1 v = 2 * G.inflow M2 v := by
          have hfun : M1 = (2 : ℤ) • M2 := by
            funext e; simp [hM1_eq e]
          rw [hfun, G.inflow_smul]
        have hpow : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by rw [pow_succ]; ring
        calc (2 : ℤ) ^ (k + 1) * G.inflow y v
            = 2 * ((2 : ℤ) ^ k * G.inflow y v) := by rw [hpow]; ring
          _ = 2 * G.inflow M2 v := by rw [h1]
          _ = G.inflow M1 v := by rw [hlin]
          _ = G.inflow M v := by rw [hM1inflowG v]
      · have hcostM1 : (∑ e, cost e * M1 e) = 2 * ∑ e, cost e * M2 e := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro e _
          rw [hM1_eq e]
          ring
        have hpow : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by rw [pow_succ]; ring
        have h2cost : 2 * ((2 : ℤ) ^ k * ∑ e, cost e * y e) ≤
            2 * (∑ e, cost e * M2 e) := by linarith
        rw [hpow]
        calc 2 * (2 : ℤ) ^ k * ∑ e, cost e * y e
            = 2 * ((2 : ℤ) ^ k * ∑ e, cost e * y e) := by ring
          _ ≤ 2 * (∑ e, cost e * M2 e) := h2cost
          _ = ∑ e, cost e * M1 e := hcostM1.symm
          _ ≤ ∑ e, cost e * M e := hM1cost
  obtain ⟨y, hybounds, hyinflow, hycost⟩ := hmain j N hlo hhi hin
  refine ⟨y, hybounds, ?_, ?_⟩
  · funext v
    rw [inflow_int_cast, inflow_scaledFlow]
    have h := hyinflow v
    have hcast : (((2 : ℤ) ^ j : ℤ) : ℚ) * ((G.inflow y v : ℤ) : ℚ) =
        ((G.inflow N v : ℤ) : ℚ) := by
      exact_mod_cast h
    have hpowq : (((2 : ℤ) ^ j : ℤ) : ℚ) = (2 : ℚ) ^ j := by push_cast; ring
    rw [hpowq] at hcast
    rw [eq_div_iff (pow_ne_zero j (by norm_num : (2 : ℚ) ≠ 0))]
    rw [mul_comm]
    exact hcast
  · rw [sum_cost_cast, sum_cost_scaled]
    have hcast : (((2 : ℤ) ^ j : ℤ) : ℚ) * ((∑ e, cost e * y e : ℤ) : ℚ) ≤
        ((∑ e, cost e * N e : ℤ) : ℚ) := by
      exact_mod_cast hycost
    have hpowq : (((2 : ℤ) ^ j : ℤ) : ℚ) = (2 : ℚ) ^ j := by push_cast; ring
    rw [hpowq] at hcast
    rw [le_div_iff₀ (pow_pos (by norm_num) j)]
    rw [mul_comm]
    exact hcast

end BlockFlow.Gen.BinaryRounding
