import Engine.Exposure
import Engine.Contract
import Engine.Assembly
import MachineKit.Model
import Engine.Rules
import Engine.RuleSpec

/-! Local specifications of methods, with no choice of target machine. -/
namespace Engine.Method
variable {Q S I O : Type} {R : Q → Type} {p : I → Method R O} {P : I → O → Prop}

theorem Solves.result (h : Solves p P) (d : Provider R S) (i : I) :
    P i (d.execute (p i)).value := d.correct (h i)

theorem Solves.scalar {V : Type} {p : V × V → Method R V} {P : V × V → V → Prop}
    (h : Solves p P) (d : Provider R S) :
    MachineKit.Refines (MachineKit.scalar (exposeCode fun x y => (d.execute (p (x,y))).value)) ⟨P⟩ :=
  fun i _ e => (show _ = (d.execute (p i)).value from e).symm ▸ h.result d i

/-- A stateful memory transaction returns an observation and a new memory.
The correctness argument may use the input snapshot, including its size. -/
abbrev Transaction (R : Q → Type) := Nat → Nat → Cells → Method R (Nat × Cells)

def Implements {A : Type} (p : Transaction R) (start : Nat → A)
    (step : Nat → Nat → A → Nat × A) (view : Cells → A) : Prop :=
  (∀ n, view (Cells.empty n) = start n) ∧
  ∀ i x s, (p i x s).Ensures (fun r => (r.1,view r.2) = step i x (view s))

theorem Implements.refines {A : Type} {p : Transaction R} {start : Nat → A}
    {step : Nat → Nat → A → Nat × A} {view : Cells → A}
    (h : Implements p start step view) (d : Provider R S) :
    MachineKit.Refines (Rule.spec (exposeCode fun i x s => (d.execute (p i x s)).value))
      (Access.model start (fun _ => step)) := by
  apply Rule.Implements.refines
  exact Rule.Implements.of_abstraction view h.1 fun i x s => d.correct (h.2 i x s)

end Engine.Method
