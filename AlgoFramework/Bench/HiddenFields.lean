import MachineKit.FunctionPlans

/-! Bind one conditional product before reading either indexed result.
The returned pair is behind a definition and an ignored status field. -/
namespace Bench.HiddenFields

structure Input where
  n : Nat
  values : Fin n → Nat
  flag : Bool

abbrev Pair (x : Input) := (Fin x.n → Nat) × (Fin x.n → Nat)

def choose (x : Input) : Bool × Pair x :=
  if x.flag then (true, x.values, fun _ => 0)
  else (false, fun _ => 0, x.values)

def output (x : Input) := (choose x).2

theorem partition (x : Input) :
    ∀ i, (output x).1 i + (output x).2 i = x.values i := by
  intro i
  cases h : x.flag <;> simp [output, choose, h]

build_all compiled within (fun x => x.n + 1) for output from partition
#machine_check compiled.word
#machine_check compiled.integer
#machine_check compiled.real
end Bench.HiddenFields
