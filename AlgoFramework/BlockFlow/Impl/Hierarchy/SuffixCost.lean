import BlockFlow.Impl.Hierarchy.SuffixMachine

/-! # End-to-end cost of backward grouping

The only growing part of the next step's charge is the
sparse table. At most N endpoints and N payload cells are
added per level. Each is copied at most once per later step.
-/

namespace BlockFlow.Impl.Hierarchy.SuffixWords
open Engine Engine.Library

theorem price_step (s : State) : price (step s) ≤ price s + 6*width s := by
  have h₁ : width (step s) = width s := rfl
  have h₂ : cap (step s) = cap s := rfl
  have h₃ : table (step s) = add (table s) (records s) := by
    rw [step_eq]
    rfl
  unfold price
  rw [h₁,h₂,h₃,add_eq]
  simp only [List.length_append,List.length_map,Segments.encode_count,volume_eq]
  have := count_le s
  omega

theorem charge_le (r : Nat) (s : State) :
    Countdown.charge Loop.flag step price r s ≤
      r*(price s + 6*(r*width s) + 2)+1 := by
  induction r generalizing s with
  | zero => simp [Countdown.charge]
  | succ r ih =>
    rw [Countdown.charge, if_pos (show Loop.flag s = 0 from rfl)]
    have h₁ := ih (step s)
    have h₂ : width (step s) = width s := rfl
    rw [h₂] at h₁
    have h := price_step s
    have h₃ := Nat.mul_le_mul_left r (show price (step s)+6*(r*width s)+2 ≤
      price s+6*((r+1)*width s)+2 by rw [Nat.succ_mul r (width s)]; omega)
    rw [Nat.succ_mul r (price s + _ + 2)]
    omega

def budget (N C L : Nat) :=
  N+7+L*(LayerWords.budget N (radix N C)+12*N+22+6*(L*N))

-- Sketch: Seed an empty family and substitute the number of
-- frames for the running counter.
theorem work_le (x : Head) : work x ≤ budget x.2.1 x.2.2.1 x.1 := by
  have h := charge_le x.1 (seed x)
  have hp : price (seed x) + 6*(x.1*width (seed x))+2 =
      LayerWords.budget x.2.1 (radix x.2.1 x.2.2.1)+12*x.2.1+22+6*(x.1*x.2.1) := by
    simp only [price,seed,table,width,cap,List.length_nil]
    omega
  rw [hp] at h
  change Loop.work (seed x) ≤ _ at h
  unfold work budget
  omega

end BlockFlow.Impl.Hierarchy.SuffixWords
