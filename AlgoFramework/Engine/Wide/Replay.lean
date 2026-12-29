import Engine.Wide.Trace
import Engine.Wide.Tick
import Engine.Wide.Interpreter

/-! # Trace replay by the metered physical interpreter

The physical countdown may have unused fuel. The final halt
flag returns immediately and costs one last test regardless
of the unused amount. Nothing in the per-tick bound depends
on the capacity of the retained bank.
-/
namespace Engine.Wide.VM

variable {a : Arithmetic} {q : List Nat} {p L T k K d : Nat}
    {f g : Nat → Nat} {xs : List Nat}

noncomputable def cost (a : Arithmetic) :=
  Countdown.charge flag (step a) (stepCode a).plan.cost

theorem stopped_run (a : Arithmetic) (n p L T : Nat) (q xs : List Nat) :
    let x := frame n 1 p L T q xs
    (Countdown.run flag (step a) n x).2 = xs ∧ cost a n x = 1 := by
  cases n with
  | zero => exact ⟨rfl,rfl⟩
  | succ m =>
    simp [cost,Countdown.charge,Countdown.run,flag,frame]

-- Sketch: One represented transition consumes one unit of
-- fuel. Its postcondition is exactly the invariant for the tail.
theorem replay (ha : Priced a K d) (tr : Trace L T q p f g k)
    (hf : Fits L f) (hr : Bank.Rep L (slots T) f xs)
    (n : Nat) (hn : k ≤ n) :
    let x := frame n 0 p L T q xs
    Bank.Rep L (slots T) g (Countdown.run flag (step a) n x).2 ∧
      cost a n x ≤ k*(fee K d L+2)+1 := by
  induction tr generalizing n xs with
  | @stop pc pc' f g he =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨ys,hx,hy,hc⟩ := tick (n := n) ha hr hf he
      obtain ⟨ho,ht⟩ := stopped_run a n pc' L T q ys
      dsimp only
      rw [Countdown.run,if_pos (show flag (frame (n+1) 0 pc L T q xs) = 0 from rfl),hx,ho]
      refine ⟨hy,?_⟩
      unfold cost at ht ⊢
      rw [Countdown.charge,if_pos (show flag (frame (n+1) 0 pc L T q xs) = 0 from rfl),hx,ht,one_mul]
      omega
  | @next pc pc' f g z k he _ ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨ys,hx,hy,hc⟩ := tick (n := n) ha hr hf he
      obtain ⟨ho,ht⟩ := ih (he.fits hf) hy n (Nat.le_of_succ_le_succ hn)
      dsimp only
      rw [Countdown.run,if_pos (show flag (frame (n+1) 0 pc L T q xs) = 0 from rfl),hx]
      refine ⟨ho,?_⟩
      unfold cost at ht ⊢
      rw [Countdown.charge,if_pos (show flag (frame (n+1) 0 pc L T q xs) = 0 from rfl),hx,Nat.succ_mul]
      omega

theorem region_cost (a : Arithmetic) (x : State) :
    (region a).plan.cost x = cost a (fuel x) x := rfl

end Engine.Wide.VM
