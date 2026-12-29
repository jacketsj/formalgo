import MachineKit.VerifiedRegion
import MachineKit.WordDispatch

/-! # Word-RAM publication of a typed region

The region supplies the actual executable body and its symbolic
cost. The loader and writer use the original public codecs. The
same statement applies when a compiled callback is a parameter.
-/

namespace MachineKit.Control.VerifiedRegion
open Engine Formalgo Formalgo.Lib.IR MachineKit.Portable

variable {A B : Type} [Layout A] [Layout B] [Formalgo.Code A Nat] [Formalgo.Code B Nat]
    [Loader A] [Writer B] [∀ w, Formalgo.Code A (BitVec w)] [∀ w, Formalgo.Code B (BitVec w)]
    [WordCodeCompat A] [WordCodeCompat B] {f : A → B}

-- Sketch: Combine the mobile entry certificate with the
-- supported-operation proof, including native division.
theorem word (r : VerifiedRegion f) :
    ∃ C : Nat, (tdWordRAM wordArithmetic).SolvableWithin
      ⟨fun (x : A) (y : B) => y = f x⟩ (fun x => C * total r.plan.cost x) := by
  letI := r.growth
  exact (r.code.certificate r.plan.correct).word (wordArithmetic_supported _)

end MachineKit.Control.VerifiedRegion
