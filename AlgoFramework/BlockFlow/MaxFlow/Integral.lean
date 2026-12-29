import BlockFlow.MaxFlow.Reduction
import BlockFlow.Gen.BinaryRounding

/-!
# From a dyadic reduced flow of cost `< 1` to an integral flow of value `F` (task F3a)

Composition of binary rounding (G6) with `flow_of_integral` (F1). Input: numerators `N`
over `2^b` of an exactly balanced reduced flow within the reduced bounds, with total
auxiliary flow `< 1`. Output: a flow of the original instance with value `F`.

Frozen (manager-written, PLAN D10).
-/

namespace BlockFlow.MaxFlow.Input

open BlockFlow Finset

variable {P : Input}

private lemma inflow_int_cast_q {n m : ℕ} (G : Digraph n m) (y : Fin m → ℤ) (v : Fin n) :
    G.inflow (fun e : Fin m => (y e : ℚ)) v = ((G.inflow y v : ℤ) : ℚ) := by
  unfold Digraph.inflow
  push_cast
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> simp

private lemma inflow_int_cast_r {n m : ℕ} (G : Digraph n m) (y : Fin m → ℤ) (v : Fin n) :
    G.inflow (fun e : Fin m => (y e : ℝ)) v = ((G.inflow y v : ℤ) : ℝ) := by
  unfold Digraph.inflow
  push_cast
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> simp

private lemma inflow_scaledFlow_q {n m : ℕ} (G : Digraph n m) (N : Fin m → ℤ) (j : ℕ)
    (v : Fin n) :
    G.inflow (BlockFlow.Gen.BinaryRounding.scaledFlow N j) v =
      ((G.inflow N v : ℤ) : ℚ) / (2 : ℚ) ^ j := by
  have hsmul : BlockFlow.Gen.BinaryRounding.scaledFlow N j =
      ((2 : ℚ) ^ j)⁻¹ • (fun e : Fin m => (N e : ℚ)) := by
    funext e
    simp [BlockFlow.Gen.BinaryRounding.scaledFlow, div_eq_inv_mul]
  rw [hsmul, G.inflow_smul]
  rw [inflow_int_cast_q]
  field_simp

/-- Integral upper bounds of the reduced instance (capacities, then `Ubig`). -/
def redHi (P : Input) (F : ℕ) : Fin (P.m + (2 * P.n + 2)) → ℤ :=
  Fin.addCases (fun e => (P.cap e : ℤ)) (fun _ => (P.Ubig F : ℤ))

/-- Integral costs of the reduced instance (0 on original edges, 1 on auxiliary edges). -/
def redCostInt (P : Input) : Fin (P.m + (2 * P.n + 2)) → ℤ :=
  Fin.addCases (fun _ => 0) (fun _ => 1)

/-- Integral demands (`F` at `t`, `−F` at `s`). -/
def demandInt (P : Input) (F : ℕ) (v : Fin P.n) : ℤ :=
  if v = P.t then F else if v = P.s then -(F : ℤ) else 0

-- Sketch: apply `Gen.BinaryRounding.exists_integral_rounding_dyadic` with G = redGraph,
-- lo = 0, hi = redHi, cost = redCostInt, j = b, N. Its hypotheses: bounds (hlo, hhi),
-- divisibility of the numerator inflow (from hin: inflow N = 2^b · demandInt). It returns an
-- integral y with the same bounds, inflow (y) = inflow (N / 2^b) = demand, and
-- Σ cost·y ≤ Σ cost·N/2^b < 1 (hcost; the cost sum is the auxiliary sum). Then `flow_of_integral`
-- with `hfeas` from bounds + inflow (cast ℤ → ℝ; `reduced`'s lower/upper/demand unfold to these
-- integers) and `hcost` (the auxiliary sum of y equals Σ redCostInt · y).
/-- **Integral recovery** (paper §6 output + binary rounding): a dyadic exactly balanced
reduced flow with auxiliary cost `< 1` yields a flow of value `F`. -/
theorem feasible_of_dyadic (F : ℕ) (hcap : ∀ e, 0 < P.cap e) (b : ℕ)
    (N : Fin (P.m + (2 * P.n + 2)) → ℤ)
    (hlo : ∀ e, 0 ≤ N e) (hhi : ∀ e, N e ≤ 2 ^ b * redHi P F e)
    (hin : ∀ v, P.redGraph.inflow N v = 2 ^ b * demandInt P F v)
    (hcost : ∑ k : Fin (2 * P.n + 2), N (Fin.natAdd P.m k) < 2 ^ b) :
    P.Feasible F := by
  classical
  have hdiv : ∀ v, (2 : ℤ) ^ b ∣ P.redGraph.inflow N v := by
    intro v
    rw [hin v]
    exact dvd_mul_right _ _
  have hlo' : ∀ e, (2 : ℤ) ^ b * (0 : ℤ) ≤ N e := by
    intro e
    simpa using hlo e
  have hhi' : ∀ e, N e ≤ (2 : ℤ) ^ b * redHi P F e := by
    intro e
    simpa using hhi e
  obtain ⟨y, hyb, hyinf, hycost⟩ :=
    BlockFlow.Gen.BinaryRounding.exists_integral_rounding_dyadic P.redGraph
      (fun _ => (0 : ℤ)) (redHi P F) (redCostInt P) b N hlo' hhi' hdiv
  have hyInt : ∀ v, P.redGraph.inflow y v = demandInt P F v := by
    intro v
    have hq := congrFun hyinf v
    rw [inflow_int_cast_q] at hq
    rw [inflow_scaledFlow_q] at hq
    rw [hin v] at hq
    have hq' : ((P.redGraph.inflow y v : ℤ) : ℚ) = (demandInt P F v : ℚ) := by
      refine Eq.trans hq ?_
      have hmul : (((2 : ℤ) ^ b * demandInt P F v : ℤ) : ℚ) =
          (2 : ℚ) ^ b * (demandInt P F v : ℚ) := by
        push_cast
        ring
      rw [hmul, mul_div_cancel_left₀ _ (pow_ne_zero b (by norm_num))]
    exact_mod_cast hq'
  have hdemVal : ∀ v, P.redGraph.inflow (fun e => (y e : ℝ)) v = P.demandOf F v := by
    intro v
    rw [inflow_int_cast_r]
    rw [hyInt v]
    unfold demandInt demandOf
    by_cases hvt : v = P.t
    · subst v; simp
    · by_cases hvs : v = P.s
      · subst v; simp [P.s_ne_t]
      · simp [hvt, hvs]
  have hfeas : (P.reduced F hcap).Feasible (fun e => (y e : ℝ)) := by
    constructor
    · intro e
      change (0 : ℝ) ≤ (y e : ℝ) ∧ (y e : ℝ) ≤
        Fin.addCases (fun e : Fin P.m => (P.cap e : ℝ))
          (fun _ : Fin (2 * P.n + 2) => (P.Ubig F : ℝ)) e
      constructor
      · exact_mod_cast (hyb e).1
      · have h := (hyb e).2
        have hcast : (Fin.addCases (fun e : Fin P.m => (P.cap e : ℝ))
            (fun _ : Fin (2 * P.n + 2) => (P.Ubig F : ℝ)) e) =
            ((redHi P F e : ℤ) : ℝ) := by
          refine Fin.addCases ?_ ?_ e <;> intro x <;> simp [redHi]
        rw [hcast]
        exact_mod_cast h
    · intro v
      change P.redGraph.inflow (fun e => (y e : ℝ)) v = P.demandOf F v
      exact hdemVal v
  have hyAuxSumQ : (∑ k : Fin (2 * P.n + 2), y (Fin.natAdd P.m k) : ℤ) =
      ∑ e : Fin (P.m + (2 * P.n + 2)), redCostInt P e * y e := by
    rw [Fin.sum_univ_add (f := fun e : Fin (P.m + (2 * P.n + 2)) => redCostInt P e * y e)]
    have hleft : (∑ i : Fin P.m, redCostInt P (Fin.castAdd (2 * P.n + 2) i) *
        y (Fin.castAdd (2 * P.n + 2) i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      simp [redCostInt]
    have hright : (∑ k : Fin (2 * P.n + 2), redCostInt P (Fin.natAdd P.m k) *
        y (Fin.natAdd P.m k)) = ∑ k : Fin (2 * P.n + 2), y (Fin.natAdd P.m k) := by
      apply Finset.sum_congr rfl
      intro k _
      simp [redCostInt]
    rw [hleft, zero_add, hright]
  have hNAuxSumQ : (∑ k : Fin (2 * P.n + 2), N (Fin.natAdd P.m k) : ℤ) =
      ∑ e : Fin (P.m + (2 * P.n + 2)), redCostInt P e * N e := by
    rw [Fin.sum_univ_add (f := fun e : Fin (P.m + (2 * P.n + 2)) => redCostInt P e * N e)]
    have hleft : (∑ i : Fin P.m, redCostInt P (Fin.castAdd (2 * P.n + 2) i) *
        N (Fin.castAdd (2 * P.n + 2) i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      simp [redCostInt]
    have hright : (∑ k : Fin (2 * P.n + 2), redCostInt P (Fin.natAdd P.m k) *
        N (Fin.natAdd P.m k)) = ∑ k : Fin (2 * P.n + 2), N (Fin.natAdd P.m k) := by
      apply Finset.sum_congr rfl
      intro k _
      simp [redCostInt]
    rw [hleft, zero_add, hright]
  have hsumCostYQ : (∑ e : Fin (P.m + (2 * P.n + 2)),
      (redCostInt P e : ℚ) * (y e : ℚ)) =
      ((∑ k : Fin (2 * P.n + 2), y (Fin.natAdd P.m k) : ℤ) : ℚ) := by
    rw [hyAuxSumQ]
    push_cast
    apply Finset.sum_congr rfl
    intro e _
    ring
  have hsumCostNQ : (∑ e : Fin (P.m + (2 * P.n + 2)),
      (redCostInt P e : ℚ) * BlockFlow.Gen.BinaryRounding.scaledFlow N b e) =
      ((∑ k : Fin (2 * P.n + 2), N (Fin.natAdd P.m k) : ℤ) : ℚ) / (2 : ℚ) ^ b := by
    have hterm : ∀ e : Fin (P.m + (2 * P.n + 2)),
        (redCostInt P e : ℚ) * BlockFlow.Gen.BinaryRounding.scaledFlow N b e =
          ((redCostInt P e * N e : ℤ) : ℚ) / (2 : ℚ) ^ b := by
      intro e
      unfold BlockFlow.Gen.BinaryRounding.scaledFlow
      push_cast
      ring
    rw [Finset.sum_congr rfl fun e _ => hterm e, ← Finset.sum_div]
    congr 1
    rw [hNAuxSumQ]
    push_cast
    apply Finset.sum_congr rfl
    intro e _
    ring
  have hsumYQ_lt_one : ((∑ k : Fin (2 * P.n + 2),
      y (Fin.natAdd P.m k) : ℤ) : ℚ) < 1 := by
    rw [← hsumCostYQ]
    have hle := hycost
    rw [hsumCostNQ] at hle
    have hlt : ((∑ k : Fin (2 * P.n + 2),
        N (Fin.natAdd P.m k) : ℤ) : ℚ) / (2 : ℚ) ^ b < 1 := by
      have hcast : ((∑ k : Fin (2 * P.n + 2),
          N (Fin.natAdd P.m k) : ℤ) : ℚ) < ((2 ^ b : ℕ) : ℚ) := by
        exact_mod_cast hcost
      have hpos : (0 : ℚ) < (2 : ℚ) ^ b := pow_pos (by norm_num) b
      rw [div_lt_one hpos]
      have hpowq : (((2 ^ b : ℕ) : ℚ)) = (2 : ℚ) ^ b := by push_cast; ring
      rwa [hpowq] at hcast
    linarith
  have hsumYlt : ∑ k : Fin (2 * P.n + 2), (y (Fin.natAdd P.m k) : ℝ) < 1 := by
    have hcast : ((∑ k : Fin (2 * P.n + 2),
        y (Fin.natAdd P.m k) : ℤ) : ℝ) < 1 := by
      exact_mod_cast hsumYQ_lt_one
    simpa [Int.cast_sum] using hcast
  have hflow := P.flow_of_integral F hcap y hfeas hsumYlt
  obtain ⟨hf, hval⟩ := hflow
  exact ⟨fun e => (y (Fin.castAdd (2 * P.n + 2) e)).toNat, hf, hval⟩

end BlockFlow.MaxFlow.Input
