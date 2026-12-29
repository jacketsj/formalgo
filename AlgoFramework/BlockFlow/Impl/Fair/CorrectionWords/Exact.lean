import BlockFlow.Impl.Fair.CorrectionWords.Accumulator

/-! # The compiled loop reaches the exact residual forest problem

The prefix computation is independent of the forest. A cut means
failure for every forest. Otherwise the same output point reduces
the source computation for every forest to its zero-fuel leaf.
-/

namespace BlockFlow.Impl.Fair.CorrectionWords
open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen WeightLoop
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable {n m L D d w l r j : ℕ} {p : Data n m L} {a : Point n m}

def Result (p : Data n m L) (a : Point n m) (D l j : ℕ) (y : Loop.State) : Prop :=
  (Loop.flag y ≠ 0 ∧ p.answer a j = fun _ => some none) ∨
  ∃ z d w, y = p.start z 0 ∧ Room p z (D*Grid.factor p.k^j) d w l 0 ∧
    p.answer a j = p.answer z 0

theorem Loop.stopped (j : Nat) (x : State) (h : flag x ≠ 0) : run j x = x := by
  cases j <;> simp [run,Countdown.run,h]

theorem Loop.unroll (j : Nat) :
    run (j+1) (p.start a (j+1)) =
      run j (finish (CorrectionWords.output (p.input a),j+1,0)) := by
  rw [run,Countdown.run,if_pos (show flag (p.start a (j+1)) = 0 from rfl)]
  rfl

theorem Room.run_exact (h : Room p a D d w l j) (v : Valid p l r) :
    Result p a D l j (Loop.run j (p.start a j)) := by
  induction j generalizing D d w a with
  | zero =>
    exact .inr ⟨a,d,w,rfl,by simpa using h,rfl⟩
  | succ j ih =>
    rw [Loop.unroll]
    rcases h.step v with ⟨hc,ho⟩ | ⟨f,b,hc,hb,ho,hn⟩
    · rw [ho,Loop.stopped j (Loop.finish ((0,p.input a),j+1,0)) Nat.one_ne_zero]
      exact .inl ⟨Nat.one_ne_zero,Data.cut hc⟩
    · rw [ho]
      have hx := ih hn
      unfold Result at hx ⊢
      rw [Data.accumulate hc hb,pow_succ',← Nat.mul_assoc]
      exact hx

theorem Room.output_exact (h : Room p a D d w l j) (v : Valid p l r) :
    Result p a D l j (Loop.output (p.start a j)) := h.run_exact v

end BlockFlow.Impl.Fair.CorrectionWords
