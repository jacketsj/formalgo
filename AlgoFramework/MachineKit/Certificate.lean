import MachineKit.Witness
import MachineKit.Exact
import MachineKit.ExactTargets
import MachineKit.DecodeLaws

namespace MachineKit.Portable
open Formalgo Formalgo.Lib.IR

variable {I O : Type} [Code I Nat] [Code O Nat]
variable {p : Prog} {spec : IOSpec I O} {budget : I → Nat}

abbrev flat (p : Prog) := compileNat (compileBlock p)

theorem Certificate.exactOn [Framed.Decodes I] [Framed.Decodes O]
    {V Op : Type} [Inhabited V] (c : Certificate p spec budget)
    (m : Target V Op) (ok : (flat p).supported m.supports) :
    ∃ C : Nat, m.Within spec (fun i => C * budget i) := by
  obtain ⟨W, T, factor, pos, _, run, le⟩ := c.proof
  obtain ⟨C, compiled⟩ := m.compile p ok c.formed pos run (fun x => factor * budget x) le
  exact ⟨C * factor, by simpa only [Nat.mul_assoc] using compiled⟩

variable [∀ w, Code I (BitVec w)] [∀ w, Code O (BitVec w)]
    [WordCodeCompat I] [WordCodeCompat O]

theorem Certificate.word (c : Certificate p spec budget)
    {ops : List WordRAM.Operation} (ok : (flat p).supported ops) :
    ∃ C : Nat, (tdWordRAM ops).SolvableWithin spec (fun i => C * budget i) := by
  obtain ⟨W, T, factor, pos, growth, run, le⟩ := c.proof
  obtain ⟨C, compiled⟩ := AlgoIR.solvableWithin_of_supported ops p ok c.formed spec W T
    pos growth run (fun x => factor * budget x) le
  exact ⟨C * factor, by simpa only [Nat.mul_assoc] using compiled⟩

/-- Same public I/O relation and asymptotic budget. Programs, constants,
and encodings are local to each target. -/
structure Solves (spec : IOSpec I O) (budget : I → Nat) : Prop where
  word : ∃ C : Nat, (tdWordRAM [.less, .add, .sub, .mul]).SolvableWithin spec
    (fun i => C * budget i)
  integer : ∃ C : Nat, integers.Within spec (fun i => C * budget i)
  real : ∃ C : Nat, reals.Within spec (fun i => C * budget i)

/-- The four exact operations are common to all three targets. -/
theorem Certificate.all [Framed.Decodes I] [Framed.Decodes O]
    (c : Certificate p spec budget) (exactOps : ∀ d l r, NatInstr.bin .div d l r ∉ flat p) :
    Solves spec budget :=
  let ok := reals_supported _ exactOps
  ⟨c.word ok, c.exactOn integers (integers_supported _), c.exactOn reals ok⟩

end MachineKit.Portable
