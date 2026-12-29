import BlockFlow.Impl.Fair.IterationWord
import BlockFlow.Impl.Fair.StepSource

/-! # Exact source iteration, including early termination

The live denominator divides one fixed public grid even after
spending all remaining fuel. A continuation consumes one factor.
A stopped state needs no further arithmetic or changes of layout.
-/

namespace BlockFlow.Impl.Fair.IterationWords
open Engine BlockFlow.Spec BlockFlow.Gen StepWords

variable {n m L D d w l r j : ℕ} {p : Data n m L} {a : IterationData ℚ n m}

def input (p : Data n m L) (a : IterationData ℚ n m) (j : ℕ) : State :=
  (p.input a,j,0)

def source (p : Data n m L) (a : IterationData ℚ n m) (j : ℕ) :=
  iterateM p.graph p.base p.s p.t p.theta p.eta p.directed j a

structure Room (p : Data n m L) (a : IterationData ℚ n m) (D d w l j : ℕ) : Prop where
  capacity : Trace.Cells D w p.base
  state : Trace.State D w a
  grid : GridSize d D
  divides : D * Grid.factor p.k ^ j ∣ p.D
  denominator : d + (1+l)*j ≤ p.B
  magnitude : w + Trace.advanceBits l*j ≤ p.B

theorem Room.live (h : Room p a D d w l (j+1)) : Live p a D d w l := by
  refine ⟨h.capacity,h.state,h.grid,(dvd_mul_right _ _).trans h.divides,?_,?_⟩
  · have := h.denominator
    rw [Nat.mul_succ] at this
    omega
  · have := h.magnitude
    rw [Nat.mul_succ] at this
    omega

theorem Room.next (h : Room p a D d w l (j+1)) (v : Valid p l r)
    {b : IterationData ℚ n m}
    (hb : Trace.State (D * Grid.factor p.k) (w + Trace.advanceBits l) b) :
    Room p b (D * Grid.factor p.k) (d+(1+l)) (w+Trace.advanceBits l) l j := by
  refine ⟨h.capacity.relax (dvd_mul_right _ _) (Nat.le_add_right _ _),hb,?_,?_,?_,?_⟩
  · exact h.grid.mul (show GridSize (1+l) (Grid.factor p.k) from
      ⟨Grid.factor_pos _,Grid.factor_bound v.rounds⟩)
  · simpa only [pow_succ',← Nat.mul_assoc] using h.divides
  · have := h.denominator
    rw [Nat.mul_succ] at this
    omega
  · have := h.magnitude
    rw [Nat.mul_succ] at this
    omega

theorem stop (k : Nat) (x : State) (h : flag x ≠ 0) : run k x = x := by
  cases k <;> simp [run,Countdown.run,h]

theorem run_succ (j : Nat) :
    run (j+1) (input p a (j+1)) = run j (finish (StepWords.output (p.input a),j+1,0)) := by
  rw [run,Countdown.run,if_pos (show flag (input p a (j+1)) = 0 from rfl)]
  rfl

end BlockFlow.Impl.Fair.IterationWords
