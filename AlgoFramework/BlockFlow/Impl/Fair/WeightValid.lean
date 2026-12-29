import BlockFlow.Impl.Fair.WeightPack

/-!
# Static precision contract for the weight loop

A single base width B bounds all weight pairs. Each completed round
uses one increment of the source growth estimate. The public cap
also covers the register circuit and the largest potential.
-/

namespace BlockFlow.Impl.Fair.WeightLoop
open Engine Engine.Library Engine.RationalWords BlockFlow.Gen BlockFlow.Spec

variable {n m L d l v r B : ℕ} {j : Job n m L}

structure Valid (j : Job n m L) (d l v r B : ℕ) : Prop where
  grid : GridSize d j.D
  box : Trace.Box j.D j.w j.box
  demand : Trace.Cells j.D j.w j.demand
  inverse : ∀ i, RatWidth v (j.inv i)
  rate : RatWidth v j.rate
  vertices : n ≤ 2 ^ l
  edges : m ≤ 2 ^ l
  forward : ∀ i, (UpdateWords.members j.rows i).length ≤ 2 ^ l
  backward : ∀ i, (PotentialWords.memberships j.transpose i).length ≤ r
  scalar : v ≤ B
  error : d + (l + Trace.errBits l j.w) + 1 ≤ B
  circuit : Registers.width B 6 ≤ j.W
  potential : Trace.responseBits d l j.w v r B ≤ j.W

def growth (j : Job n m L) (d l v : ℕ) :=
  Trace.growth d l (Trace.errBits l j.w) v

def respond (j : Job n m L) (z : Fin L → ℚ × ℚ) :=
  responseM j.graph j.rows j.transpose j.box j.demand 0 j.inv z

def changeWeights (j : Job n m L) (z : Fin L → ℚ × ℚ) (e : Fin n → ℚ) :=
  updateM j.rows 0 1 j.rate j.inv e z

def source (j : Job n m L) :=
  runWeightsM j.graph j.rows j.transpose j.box j.demand 0 1 j.rate j.inv

def Good (j : Job n m L) (l : ℕ) (a : Action ℚ n m) :=
  Trace.Cells j.D j.w a.flow ∧ Trace.Cells j.D (Trace.errBits l j.w) a.error

namespace Valid
variable (h : Valid j d l v r B)
include h

theorem width : B ≤ j.W := by
  have h0 := Registers.width_le B (show 0 ≤ 6 by decide)
  simpa [Registers.width] using h0.trans h.circuit

theorem residual : d + Trace.errBits l j.w + 1 ≤ j.W := by
  have := h.error.trans h.width
  omega

variable {z : Fin L → ℚ × ℚ}

-- Sketch: Use the largest admissible weight width at every response.
-- The small row bound controls the sum at each vertex.
theorem response (hz : ∀ i, Trace.Pair B (z i)) (sum : Fin m → ℚ) (k : ℕ) (bits : Mask) :
    let y := (reply (request (pack j z sum k bits))).1
    ∃ out, evalRat (respond j z) = some out ∧ ResponseWords.decode out y ∧
      ∀ a, out = .inr a → Good j l a := by
  have h2 : Registers.width (max B v) 2 ≤ j.W := by
    rw [max_eq_left h.scalar]
    exact (Registers.width_le B (by decide : 2 ≤ 6)).trans h.circuit
  have hw := h.potential
  unfold Trace.responseBits at hw
  rw [Nat.succ_mul] at hw
  have hs : ∀ i, 1 + (PotentialWords.memberships j.transpose i).length * (B+B+1+v+1)
      ≤ j.W := by
    intro i
    have := Nat.mul_le_mul_right (B+B+1+v+1) (h.backward i)
    omega
  obtain ⟨out,he,ho⟩ := ResponseWords.exact_output j.graph j.box j.demand j.transpose z j.inv
    hz h.inverse h2 (by omega) hs j.rows h.box h.demand h.grid h.edges h.residual
  have ht := Trace.response j.graph j.rows j.transpose h.box h.demand h.inverse
    h.grid h.vertices h.edges h.backward hz h.potential
  refine ⟨out,he,?_,ht.post out he⟩
  simp only [reply,request_pack]
  exact ho

end Valid

end BlockFlow.Impl.Fair.WeightLoop
