import MachineKit.MobileFirst
import MachineKit.MobileSecond
import MachineKit.QuoteInvariantProgram

/-! # Cache an already compiled call with a caller-owned frame

Each application isolates the inner statement once. Keep a source tree for
clients that subsequently request a different representation.
-/

namespace MachineKit.Control.InvariantProgram
open Engine

def retain {A B : Type} [Layout A] [Layout B] {p : Kernel A B} {limit : Nat}
    (code : Mobile p limit) (tree : InvariantProgram p) (C : Type) [Layout C] :
    InvariantProgram (p.first C) :=
  .cached (code.first C) (tree.first C)

def retainSecond {A B : Type} [Layout A] [Layout B] {p : Kernel A B} {limit : Nat}
    (code : Mobile p limit) (tree : InvariantProgram p) (C : Type) [Layout C] :
    InvariantProgram (p.second C) :=
  .cached (code.second C) (tree.second C)

end MachineKit.Control.InvariantProgram
