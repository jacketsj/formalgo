import Engine.FixedGridEquation
import Engine.GridBracketPlan
import Engine.GridRoot

/-! Bounded integer bisection for the finite dyadic barrier equation.
The bracket uses a signed lower numerator and a nonnegative span.
Every trial point is a signed common-grid value. A clamp preserves the
per-call fee bound on every finite index, including malformed input. -/

namespace Engine.FixedGrid.Equation
open GridBracket

/-- Grid, coefficients, lower endpoint, span, and bisection depth. -/
abbrev SearchInput := Nat × Coeffs × Parts × Nat × Nat

def lower (x : SearchInput) : Parts := x.2.2.1
def span (x : SearchInput) : Nat := x.2.2.2.1
def depth (x : SearchInput) : Nat := x.2.2.2.2

def trial (x : SearchInput) (i : Nat) : Parts := add (lower x) (min i (span x),0)

def trialInput (x : SearchInput) (i : Nat) : EvalInput := (x.1,x.2.1,trial x i)

def accept (x : SearchInput) (i : Nat) : Bool := FixedGrid.le (0,0) (eval (trialInput x i))

def solve (x : SearchInput) : Parts := trial x (search (accept x) (span x) (depth x))

theorem trial_value (x : SearchInput) {i : Nat} (hi : i ≤ span x) :
    value x.1 (trial x i) = value x.1 (lower x) + point x.1 i := by
  rw [trial, min_eq_left hi, value_add]
  simp [value, raw, point]

theorem trial_magnitude (x : SearchInput) (i : Nat) :
    magnitude (trial x i) ≤ magnitude (lower x) + span x := by
  calc
    _ ≤ magnitude ((lower x).1 + min i (span x), (lower x).2 + 0) :=
      normalize_magnitude _
    _ ≤ _ := by
      simp only [magnitude, Nat.add_zero]
      omega

/-- The finite search result is always a grid point in the bracket. -/
theorem solve_mem (x : SearchInput) :
    value x.1 (lower x) ≤ value x.1 (solve x) ∧
      value x.1 (solve x) ≤ value x.1 (lower x) + point x.1 (span x) := by
  have hi := search_le (accept x) (span x) (depth x)
  rw [solve,trial_value x hi]
  exact ⟨le_add_of_nonneg_right (point_nonneg _ _),add_le_add le_rfl (point_mono _ hi)⟩

/-- Price one test using the entire bracket's numerator bound. -/
def fee (x : SearchInput) : Nat :=
  4 * ((lower x).1 + (lower x).2 + span x + x.1).log2 + 17

def testPlan : Algorithm (fun z : SearchInput × Nat => accept z.1 z.2) :=
  let plan : Algorithm (fun z : SearchInput × Nat => eval (trialInput z.1 z.2)) :=
    evalPlan.prepare (fun z : SearchInput × Nat => trialInput z.1 z.2)
  plan.map (fun y => FixedGrid.le (0,0) y)

theorem testPlan_cost_le (z : SearchInput × Nat) : testPlan.cost z ≤ fee z.1 := by
  change 1 + evalPlan.cost (trialInput z.1 z.2) + 1 ≤ _
  rw [evalPlan_cost]
  have hm := trial_magnitude z.1 z.2
  have h : ((trial z.1 z.2).1 + (trial z.1 z.2).2 + z.1.1).log2 ≤
      ((lower z.1).1 + (lower z.1).2 + span z.1 + z.1.1).log2 := by
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.log_mono_right (Nat.add_le_add_right hm z.1.1)
  unfold evalWork trialInput fee
  simp only
  omega

def solvePlan : Algorithm solve :=
  ((searchPlan accept span depth fee testPlan testPlan_cost_le).first SearchInput).prepare
    (fun x => (x,x)) |>.map (fun z => trial z.2 z.1)

@[simp] theorem solvePlan_cost (x : SearchInput) :
    solvePlan.cost x = (depth x+1) * (fee x+6) + 7 := by
  change 1 + ((depth x+1) * (fee x+6) + 5) + 1 = _
  omega

theorem solveSolves : solvePlan.kernel.Solves (fun x y => y = solve x)
    (fun x => (depth x+1) * (fee x+6) + 7) := by
  simpa only [← solvePlan_cost] using solvePlan.correct

set_option maxHeartbeats 3000000 in
-- Expand the two bounded arithmetic calls within the bisection controller.
build_word solveCompiled from solveSolves

end Engine.FixedGrid.Equation
