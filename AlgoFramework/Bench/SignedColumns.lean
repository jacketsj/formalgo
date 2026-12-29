import Engine.BasicAnalysis
import MachineKit.FunctionPlans

/-! Exercise the same automatic representation at a scalar result, an
indexed result, and a shared trajectory returned with an aggregate. -/
namespace Bench.SignedColumns
open Engine

abbrev I := Nat × Nat
abbrev n (x : I) := x.1

def score (x : I) : Int := (x.1 : Int) - 3 * x.2

theorem ok (x : I) : score x = (x.1 : Int) - 3 * x.2 := rfl

build_all reported for score from ok
#machine_check reported.word

def table (x : I) : Fin (n x) → Int := fun i => (i.val : Int) - x.2

theorem exactTable (x : I) : ∀ i, table x i = (i.val : Int) - x.2 := fun _ => rfl

build_all first within (fun x => x.1 + 1) for table from exactTable
#machine_check first.word

def move (x : I) (s : Fin (n x) → Int) : Fin (n x) → Int :=
  fun i => if s i < 0 then s i + 1 else s i - 1

def result (x : I) := History.atStep (move x) (table x) x.2

def display (x : I) : (Fin (n x) → Int) × Int :=
  let v := result x
  (v, ∑ i, (i.val : Int) * v i)

def goal (x : I) (out : (Fin (n x) → Int) × Int) : Prop :=
  (∀ i, (out.1 i).natAbs ≤ (table x i).natAbs + 1) ∧ out.2 = ∑ i, (i.val : Int) * out.1 i

theorem seen (x : I) : goal x (display x) := by
  refine ⟨?_, rfl⟩
  intro i
  change (result x i).natAbs ≤ _
  unfold result
  generalize x.2 = t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [History.atStep_succ, move]
    split <;> omega

def time (x : I) := (x.1 + 1) * (x.2 + 1)

build_all full within time for display from seen
#machine_check full.word
#machine_check full.integer
#machine_check full.real

end Bench.SignedColumns
