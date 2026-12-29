import Engine.Library.BinaryGcd
import MachineKit.QuoteInvariantProgram
import MachineKit.WordDispatch

/-! A checked stackless binary gcd region. The logarithmic iteration
charge accounts for parity tests, shifts, and the common-factor update. -/

namespace Engine.Library.BinaryGcd
open MachineKit.Control

def work (x : Nat × Nat) : Nat := 2 * (x.1.log2 + x.2.log2 + 2) + 3

instance : Growth work := by unfold work; infer_instance
attribute [charge_atom] work

theorem solves : algorithm.kernel.Solves (fun x y => y = x.1.gcd x.2) work :=
  algorithm.correct.bound (fun _ => le_rfl)

def tree : InvariantProgram algorithm.kernel := .infer _

noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram algorithm.kernel := .cached code tree

build_word compiled from (Mobile.certificate code solves)

end Engine.Library.BinaryGcd
