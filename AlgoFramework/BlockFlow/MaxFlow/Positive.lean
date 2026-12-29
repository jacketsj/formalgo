import BlockFlow.MaxFlow.Problem

/-!
# L7: removing zero capacities while preserving edge indices

Retain every edge position so that the success exponent continues
to be measured against the original edge count. Replace each
zero-capacity edge by a unit-capacity self-loop at its tail.
Erasing the loop flows restores a solution on the input graph.
-/

namespace BlockFlow.MaxFlow.Input

variable (P : Input)

/-- The positive-capacity instance has the same vertex and edge types. -/
def positive : Input where
  n := P.n
  m := P.m
  G := ⟨P.G.tail, fun e => if P.cap e = 0 then P.G.tail e else P.G.head e⟩
  cap e := max 1 (P.cap e)
  s := P.s
  t := P.t
  s_ne_t := P.s_ne_t

-- Sketch: All new capacities are at least one.
theorem positive_cap (e : Fin P.m) : 0 < P.positive.cap e :=
  Nat.lt_of_succ_le (le_max_left 1 (P.cap e))

/-- Zero out the flows at the replaced edge positions. -/
def eraseLoops (f : Fin P.m → ℕ) (e : Fin P.m) : ℕ :=
  if P.cap e = 0 then 0 else f e

-- Sketch: Replaced edges contribute zero on both sides. Every
-- other incidence contribution is unchanged.
theorem positive_inflow (f : Fin P.m → ℕ) (v : Fin P.n) :
    P.positive.G.inflow (fun e => (f e : ℤ)) v =
      P.G.inflow (fun e => (P.eraseLoops f e : ℤ)) v := by
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : P.cap e = 0 <;> simp [positive, eraseLoops, h]

-- Sketch: An original feasible flow already vanishes on zero edges.
theorem erase_id {f : Fin P.m → ℕ} (hf : P.IsFlow f) : P.eraseLoops f = f := by
  funext e
  unfold eraseLoops
  split
  next he => exact (Nat.eq_zero_of_le_zero ((hf.1 e).trans he.le)).symm
  next => rfl

-- Sketch: The capacities increase weakly and the net inflows agree.
theorem positive_lift {f : Fin P.m → ℕ} (hf : P.IsFlow f) : P.positive.IsFlow f := by
  refine ⟨fun e => (hf.1 e).trans (le_max_right _ _), ?_⟩
  intro v hs ht
  rw [positive_inflow, P.erase_id hf]
  exact hf.2 v hs ht

-- Sketch: Erasure enforces the original capacities and preserves
-- the net inflow at every vertex including the sink.
theorem erase_feasible {f : Fin P.m → ℕ} (hf : P.positive.IsFlow f) :
    P.IsFlow (P.eraseLoops f) := by
  constructor
  · intro e
    have h := hf.1 e
    change f e ≤ max 1 (P.cap e) at h
    unfold eraseLoops
    split <;> omega
  · intro v hs ht
    rw [← positive_inflow]
    exact hf.2 v hs ht

-- Sketch: Lift any competitor, compare values in the positive
-- instance, then transfer both sink inflows back.
theorem erase_max {f : Fin P.m → ℕ} (hf : P.positive.IsMaxFlow f) :
    P.IsMaxFlow (P.eraseLoops f) := by
  refine ⟨P.erase_feasible hf.1, ?_⟩
  intro g hg
  have h := hf.2 g (P.positive_lift hg)
  unfold value at h
  rw [positive_inflow, positive_inflow, P.erase_id hg] at h
  exact h

end BlockFlow.MaxFlow.Input
