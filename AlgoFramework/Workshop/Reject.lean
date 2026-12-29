import Engine.Automatic

namespace Workshop.Reject
open Engine Formalgo

abbrev square : Iteration (ℕ × ℕ) ℕ :=
  ⟨fun _ => 0, fun x => (x.1, x.2), fun x => x.1 * x.1⟩

def spec : IOSpec (ℕ × ℕ) ℕ := ⟨fun x y => y = x.1 * x.1⟩

theorem correct : square.Solves spec (fun _ => 0) :=
  fun x => ⟨x,0,.done rfl,Nat.le_refl _,rfl⟩

/-- error: Engine.Registers.compile could not compile this proof
failed to synthesize
  Registers.Scalar square.result

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs in
derive_machine missing from correct

end Workshop.Reject
