import BlockFlow.Impl.Fair.WeightExact
import BlockFlow.Impl.Fair.WeightSolvePlan
import BlockFlow.Impl.Fair.TraceMean

/-!
# Division of the retained flow sum

Use a positive divisor even when no rounds were requested. The
canonical quotient then agrees with the source empty-list branch.
-/

namespace BlockFlow.Impl.Fair.WeightLoop.Solve
open Engine Engine.Library Engine.RationalWords BlockFlow.Gen BlockFlow.Spec
open BlockFlow.Impl.Finite.RationalService (width_fits)

variable {n m L d l v r B : ℕ} {j : Job n m L} (xs : List (Fin m → ℚ))

def mean (i : Fin m) := xs.sum i / (Grid.rounds xs.length : ℚ)

theorem sum_eval (i : Fin m) (a : ℚ) :
    evalRat (sumListM a (fun f => f i) xs) = some (a + xs.sum i) := by
  induction xs generalizing a with
  | nil => simp [sumListM]
  | cons f xs ih =>
    rw [sumListM,List.foldlM_cons,evalRat_bind]
    change evalRat (sumListM (a+f i) (fun g => g i) xs) = _
    rw [ih,List.sum_cons,Pi.add_apply,add_assoc]

theorem mean_eval : evalRat (meanM 0 xs) = some (mean xs) := by
  cases xs with
  | nil =>
    have h : mean ([] : List (Fin m → ℚ)) = fun _ => 0 := by
      funext i
      simp [mean]
    rw [h]
    rfl
  | cons f fs =>
    let ys := f :: fs
    simp only [meanM,List.isEmpty_cons,Bool.false_eq_true,if_false,evalRat_bind,
      evalRat_ask,replyRat,Option.bind_some]
    apply evalRat_gather
    intro i
    rw [evalRat_bind,sum_eval,zero_add,Option.bind_some]
    have hp : 1 ≤ ys.length := by simp [ys]
    change some (ys.sum i / (ys.length : ℚ)) = some (mean ys i)
    rw [mean,Grid.rounds,max_eq_right hp]

theorem nat_encode (k : Nat) : encode (k : ℚ) = ((k,0),1) := by
  simp [encode,MachineKit.Signed.domain_encode,MachineKit.Signed.pos,MachineKit.Signed.neg]

theorem sum_running (hf : ∀ f ∈ xs, Trace.Cells j.D j.w f) :
    Running j xs.length xs.sum := by
  induction xs with
  | nil =>
    intro i
    simp only [List.sum_nil,Pi.zero_apply]
    exact GridBound.zero _ _
  | cons f fs ih =>
    rw [List.sum_cons,add_comm,List.length_cons]
    exact accumulate (ih (fun g hg => hf g (List.mem_cons_of_mem _ hg)))
      (hf f (List.mem_cons_self ..))

end BlockFlow.Impl.Fair.WeightLoop.Solve
