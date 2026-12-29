import BlockFlow.Impl.Fair.PairWords.Data

/-! # Transfer the original allowance from the iteration to finalization -/

namespace BlockFlow.Impl.Fair.PairWords
open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable {n m L d w l r v : ℕ} {p : Data n m L}

namespace Valid
variable (h : Valid p d w l r v)
include h

theorem room : p.den d l ≤ p.B ∧ p.mag w l ≤ p.B := by
  have hd := h.denominator
  have hw := h.magnitude
  unfold Trace.finalBits Trace.corrBits Trace.errBits at hw
  omega

theorem init : IterationWords.Room p.outer p.init p.E d w l p.N :=
  Front.initialRoom p.outer p.N h.capacity h.grid (dvd_refl _) h.room.1 h.room.2

-- Sketch: The trace invariant keeps the initial denominator and
-- multiplies by the actual outer factor exactly once per step.
theorem last {a : IterationData ℚ n m} (ha : evalRat p.iterate = some (some a)) :
    FinalizeWords.Valid p.last a (p.den d l) (p.mag w l) l r := by
  let W := Trace.routeBits p.B l p.B p.B r p.k + (4*p.B+6)
  have ho := h.outer
  have hr : Trace.Routes W p.B p.k p.outer.directed :=
    Trace.routes (B := p.B) p.outer.graph p.rows ho.shape ho.vertices ho.edges ho.rounds
      (Nat.le_add_right _ _)
  have hi := Trace.iteration p.outer.graph hr p.s p.t ho.theta ho.eta ho.edges ho.rounds
    (Nat.le_add_left _ _) p.N h.capacity h.grid h.room.1 h.room.2
  have hg : GridSize (p.den d l) p.D :=
    h.grid.mul ((show GridSize (1+l) (Grid.factor p.k) from
      ⟨Grid.factor_pos _,Grid.factor_bound ho.rounds⟩).pow p.N)
  exact ⟨h.ε,h.q,h.capacity.relax (dvd_mul_right _ _) (Nat.le_add_right _ _),
    hi.post _ ha a rfl,hg,ho.vertices,ho.edges,h.rounds,ho.shape,h.denominator,
    h.magnitude,ho.space,h.solver⟩

end Valid

end BlockFlow.Impl.Fair.PairWords
