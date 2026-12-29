import Engine.RationalWords
import Engine.Library.DivisionLoop
import Engine.MapCallsBound

/-!
# Lift rational columns to a supplied common integer grid

Each scalar uses an exact quotient when its reduced denominator
divides the grid. The traversal price depends only on the supplied
grid, even for malformed entries or a zero denominator.
-/

namespace Engine.RationalWords.GridLift

open Engine.Library Engine.FixedGrid

abbrev Input := List Words × Nat

def lift (D : Nat) (x : Words) : Parts := scale (D / x.2) x.1

def column (x : Input) := x.1.map (lift x.2)

def itemPlan : Algorithm (fun x : Nat × Words => lift x.1 x.2) :=
  ((DivisionLoop.quotient.first Parts).prepare
    (fun x : Nat × Words => ((x.1,x.2.2),x.2.1))).map (fun z => scale z.1 z.2)

def plan : Algorithm column := Algorithm.mapCaptured lift itemPlan

def work (x : Input) := x.1.length * (4 * x.2.log2 + 11) + 2

-- Sketch: The quotient cannot exceed the common grid.
theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  apply Algorithm.mapCaptured_cost_le itemPlan x (4 * x.2.log2 + 8)
  intro a _
  change 1 + (4 * (x.2 / a.2).log2 + 6) + 1 ≤ _
  have h := Nat.log_mono_right (b := 2) (Nat.div_le_self x.2 a.2)
  rw [← Nat.log2_eq_log_two,← Nat.log2_eq_log_two] at h
  omega

theorem solves : plan.kernel.Solves (fun x y => y = column x) work :=
  plan.correct.bound plan_cost

-- Sketch: Multiply the numerator by the missing factor in the
-- denominator. The signed numerator is recovered exactly.
theorem raw_lift {D : Nat} {q : ℚ} (h : q.den ∣ D) :
    raw (lift D (encode q)) = (D : ℝ) * (q : ℝ) := by
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  have he : ((D / q.den : Nat) : ℝ) * q.den = D := by
    exact_mod_cast Nat.div_mul_cancel h
  rw [lift, raw_scale, raw_eq_signed, encode,MachineKit.Signed.decode_encode,Rat.cast_def]
  dsimp only
  rw [← he]
  field_simp

end Engine.RationalWords.GridLift
