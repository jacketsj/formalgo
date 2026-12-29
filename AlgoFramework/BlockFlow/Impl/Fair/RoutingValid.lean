import BlockFlow.Impl.Fair.RoutingPack

/-! # Precision parameters for the directed solver

The register interpreter requires a uniform bound even when there
are no completed rounds. Charge a full growth step at entry.
-/

namespace BlockFlow.Impl.Fair.RoutingWords
open Engine Engine.Library Engine.RationalWords BlockFlow.Gen BlockFlow.Spec WeightLoop

variable {n m L d l v r k : ℕ} (j : Data n m L)

def initialBits (d l w v k : ℕ) :=
  1 + (k+1) * Trace.growth d l (Trace.errBits l w) (Trace.paramBits d l w v)

def wordBits (d l w v r k : ℕ) :=
  let B := initialBits d l w v k
  Registers.width B 6 + Trace.responseBits d l w (Trace.paramBits d l w v) r B

structure Bounds (j : Data n m L) (d l v r k : ℕ) : Prop where
  shape : Trace.Shape j.rows l r
  demand : Trace.Cells j.D j.w j.demand
  box : Trace.Box j.D j.w j.box
  base : Trace.Cells j.D j.w j.base
  eta : RatWidth v j.eta
  grid : GridSize d j.D
  vertices : n ≤ 2^l
  edges : m ≤ 2^l
  rounds : k ≤ 2^l
  width : wordBits d l j.w v r k ≤ j.W

namespace Bounds
variable {j} (h : Bounds j d l v r k)
include h

theorem start :
    Trace.paramBits d l j.w v + (d + (l + Trace.errBits l j.w) + 1) ≤
      initialBits d l j.w v k := by
  rw [initialBits,Nat.succ_mul]
  unfold Trace.growth
  omega

theorem param : Trace.paramBits d l j.w v ≤ j.W := by
  have hw := h.width
  simp only [wordBits,Trace.responseBits,Nat.succ_mul] at hw
  omega

theorem doubled : GridSize (d+1) (j.D*2) :=
  h.grid.mul (show GridSize 1 2 by constructor <;> decide)

theorem capacity : Trace.Cells (j.D*2) (j.w+1) j.values :=
  cells _ _ h.box h.base

theorem demand' : Trace.Cells (j.D*2) (j.w+1) j.demand :=
  h.demand.relax (dvd_mul_right _ _) (Nat.le_succ _)

theorem boundary (i : Fin (L+1)) : (j.es i).length ≤ 2^l := by
  rw [j.address_length]
  exact h.shape.edges i

theorem rate : RatWidth (v+6) (j.eta/36) := by
  have h36 : RatWidth 6 36 := by unfold RatWidth; decide
  rw [div_eq_mul_inv]
  exact h.eta.mul_tight h36.inv

-- Sketch: The common parameter budget covers every reciprocal and
-- the learning rate. Map the shape hypotheses to the two layouts.
theorem valid :
    Valid j.job d l (Trace.paramBits d l j.w v) r (initialBits d l j.w v k) := by
  have hw := h.width
  dsimp only [wordBits] at hw
  refine ⟨h.grid,h.box,h.demand,?_,h.rate.mono (Nat.le_add_left _ _),
    h.vertices,h.edges,h.shape.vertices,h.shape.members,
    (Nat.le_add_right _ _).trans h.start,(Nat.le_add_left _ _).trans h.start,
    (Nat.le_add_right _ _).trans hw,(Nat.le_add_left _ _).trans hw⟩
  intro i
  exact (InverseWords.fits j.demand j.values (j.vs i) (j.es i) h.demand' h.capacity
    h.doubled (h.shape.vertices i) (h.boundary i) (Nat.le_add_right _ _)).2

theorem enough :
    1+k*growth j.job d l (Trace.paramBits d l j.w v) ≤ initialBits d l j.w v k := by
  unfold initialBits growth Data.job
  dsimp only
  gcongr
  exact Nat.le_succ _

end Bounds

end BlockFlow.Impl.Fair.RoutingWords
