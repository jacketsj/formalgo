import Engine.Library.Division
import Engine.Library.RatioLength
import MachineKit.QuoteWork
import MachineKit.PlanRules

/-! An implementation of natural arithmetic over the common target operations.
Only a logarithmic difference is charged for reducing one scale to another.
The mathematical scalar operations remain Lean's total division and remainder. -/
namespace MachineKit.Control.Quote.Plans
open Engine

variable {X : Type}

attribute [charge_atom] Engine.Library.ratioLength

@[charge_bound] private theorem lengthBound (n d : Nat) :
    Library.ratioLength n d ≤ Nat.log 2 n - Nat.log 2 d := by
  simpa only [Nat.log2_eq_log_two] using Library.ratioLength_le n d

@[function_plan] def sizeRatio (n d : X → Nat) :
    Algorithm (fun x => Library.ratioLength (n x) (d x)) :=
  Library.ratioLengthPlan.prepare (fun x => (n x, d x))

@[function_plan, software_division_plan] def divide (n d : X → Nat) :
    Algorithm (fun x => n x / d x) :=
  (Library.quotient.prepare (fun x => (n x, d x))).bound
    (fun x => 4 * Library.ratioLength (n x) (d x) + 7) fun x => by
      change 1 + Library.quotient.cost (n x,d x) ≤ _
      rw [Library.quotient_cost, Library.ratioLength]
      omega

@[function_plan, software_division_plan] def remainder (n d : X → Nat) :
    Algorithm (fun x => n x % d x) :=
  (Library.remainder.prepare (fun x => (n x, d x))).bound
    (fun x => 4 * Library.ratioLength (n x) (d x) + 7) fun x => by
      change 1 + Library.remainder.cost (n x,d x) ≤ _
      rw [Library.remainder_cost, Library.ratioLength]
      omega

/-- An explicit plan for a primitive quotient on prepared operands. The
word compiler ordinarily retains division inside its scalar expression
so that its growth analysis can use relations between operands. -/
def divideNative (n d : X → Nat) :
    Algorithm (fun x => n x / d x) :=
  (Algorithm.act (fun p : Nat × Nat => p.1 / p.2)).prepare (fun x => (n x, d x))

def remainderNative (n d : X → Nat) :
    Algorithm (fun x => n x % d x) :=
  (Algorithm.act (fun p : Nat × Nat => p.1 % p.2)).prepare (fun x => (n x, d x))

end MachineKit.Control.Quote.Plans
