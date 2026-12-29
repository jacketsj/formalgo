import BlockFlow.Impl.Fair.WeightColumns
import BlockFlow.Impl.Fair.WeightController

/-!
# Physical steps corresponding to the two response branches

A cut exposes only the retained mask and flag. An action exposes
a new packed state with the updated weights and flow total.
-/

namespace BlockFlow.Impl.Fair.WeightLoop

open Engine Engine.RationalWords BlockFlow.Gen BlockFlow.Spec

variable {n m L d l v r B t q : ℕ} {j : Job n m L}
    {z : Fin L → ℚ × ℚ} {sum : Fin m → ℚ}

def Hit (s : State) (S : Vector Bool n) :=
  flag s ≠ 0 ∧ s.1.2.2.1.2 = SweepWords.marks S

theorem run_hit {s : State} {S : Vector Bool n} (h : Hit s S) (k : ℕ) :
    run k s = s := by
  cases k with
  | zero => rfl
  | succ k => exact if_neg h.1

theorem step_hit {x : State} {S : Vector Bool n}
    (h : ResponseWords.decode (.inl S : Sum _ (Action ℚ n m)) (reply (request x)).1) :
    Hit (step x) S := h

namespace Valid
variable (h : Valid j d l v r B)
include h

theorem step_action (hz : ∀ i, Trace.Pair t (z i)) (ht : t + growth j d l v ≤ B)
    (hs : Running j q sum) (hq : q+1 ≤ 2^l) (k : ℕ) (bits : Mask)
    (a : Action ℚ n m) (ha : Good j l a)
    (hr : ResponseWords.decode (.inr a) (reply (request (pack j z sum (k+1) bits))).1) :
    ∃ z' marks, evalRat (changeWeights j z a.error) = some z' ∧
      (∀ i, Trace.Pair (t + growth j d l v) (z' i)) ∧
      step (pack j z sum (k+1) bits) = pack j z' (sum + a.flow) k (0,marks) := by
  let x := pack j z sum (k+1) bits
  obtain ⟨z',he,hz',hu⟩ := h.update_column hz ht ha.2
  refine ⟨z',(reply (request x)).1.1.2.2,he,hz',?_⟩
  obtain ⟨hf,hr⟩ := hr
  have hd := addition_pack j z sum (k+1) bits a.flow (congrArg Prod.fst hr)
  have hu' := update_pack j z sum (k+1) bits a.error (congrArg Prod.snd hr)
  apply Prod.ext
  · apply Prod.ext
    · rfl
    apply Prod.ext
    · rfl
    apply Prod.ext
    · rw [mask_step,hf]
      rfl
    · rw [sum_step,hd,h.add_column hs hq ha.1]
      rfl
  · rw [pairs_step,hu',hu]
    rfl

end Valid

end BlockFlow.Impl.Fair.WeightLoop
