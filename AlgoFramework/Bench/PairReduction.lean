import MachineKit.FunctionPlans
/-! A projection of a compound reduction supplies both an update and
the public answer. Charge for a single pass over a list of tagged rows. -/
open Engine MachineKit.Control.Quote
namespace PairReduction

abbrev Input := List (Nat × Bool) × List Nat × Nat

def step (s : Nat × Nat) (row : Nat × Bool) :=
  if row.2 = true then (s.1 + 1, s.2 + row.1) else (s.1, s.2)

def values (x : Input) :=
  bindValue (x.1.foldl step (0,0)).2 fun total => (x.2.1.set x.2.2 total, total)

theorem correct (x : Input) :
    (values x).1 = x.2.1.set x.2.2 (values x).2 ∧
    (values x).2 = (x.1.map fun r => if r.2 then r.1 else 0).sum := by
  refine ⟨rfl, ?_⟩
  suffices ∀ (xs : List (Nat × Bool)) (s : Nat × Nat),
      (xs.foldl step s).2 = s.2 + (xs.map fun r => if r.2 then r.1 else 0).sum by
    simpa [values, bindValue] using this x.1 (0,0)
  intro xs
  induction xs with
  | nil => exact fun _ => by simp
  | cons r xs ih =>
    intro s
    simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons]
    cases h : r.2 <;> simp [step, h, Nat.add_assoc]

build_all checked within (fun x => x.1.length + 1) for values from correct
#machine_check checked.word
#machine_check checked.integer
#machine_check checked.real
end PairReduction
