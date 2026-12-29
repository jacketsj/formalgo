import BlockFlow.MaxFlow.Start.Stars

/-!
# Materialize the starting vector at denominator two

The bypass calculation uses a shared sum. Each remaining edge needs
only a bounded number of integer operations and indexed reads.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

/-- Request one entry given the shared pre-bypass quantity. -/
def startNum (cap : Vector ℕ P.m) (F : ℕ) (z : Vector ℤ P.n) (p : ℤ)
    (e : Fin P.redEdges) : Charged ℤ :=
  Charged.pay 16
    (Fin.addCases (fun i => ((vectorFn cap i : ℕ) : ℤ)) (P.auxNum F z p) e)

/-- Reverse incidence scan, one outgoing star scan and a single vector fill. -/
def startPlan (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m) (F : ℕ) :
    Charged (Vector ℤ P.redEdges) :=
  (P.initialResidual orig cap).thenDo fun z =>
    (Charged.pay (10 * P.n + 4) (P.preNum z)).thenDo fun p =>
      vectorPlan (P.startNum cap F z p) 0

-- Sketch: Combine the two scan charges and the per-index bound.
theorem startPlan_cost (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m) (F : ℕ) :
    (P.startPlan orig cap F).cost ≤ 40 * P.redEdges := by
  let z := (P.initialResidual orig cap).value
  have h := vectorPlan_cost_le (P.startNum cap F z (P.preNum z)) 0 (fee := 16)
    (fun _ => le_rfl)
  simp only [startPlan, Charged.thenDo_cost, initialResidual_cost, Charged.pay_cost,
    Charged.pay_value]
  dsimp only [z] at h
  unfold redEdges at *
  omega

-- Sketch: Split at the original edge count. Original edges are at
-- half capacity, all other entries satisfy the doubled star formulas.
theorem startPlan_entry (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m)
    (ho : storedGraph orig = P.G) (hc : vectorFn cap = P.cap)
    (F : ℕ) (e : Fin P.redEdges) :
    (↑(vectorFn (P.startPlan orig cap F).value e) : ℝ) = 2 * P.start F e := by
  have hz := P.initialResidual_entry orig cap ho hc
  rw [P.start_eq_addCases]
  simp only [startPlan, Charged.thenDo_value, Charged.pay_value, vectorPlan_value,
    vectorFn, Vector.getElem_ofFn, Fin.eta, startNum]
  refine Fin.addCases ?_ ?_ e
  · intro i
    simp only [Fin.addCases_left]
    have hi := congrFun hc i
    simp only [vectorFn] at hi
    push_cast
    rw [hi]
    ring
  · intro k
    simp only [Fin.addCases_right]
    exact P.auxNum_eq hz F k

end BlockFlow.MaxFlow.Input
