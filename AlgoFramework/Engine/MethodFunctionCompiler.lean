import Engine.MethodFold
import Engine.Adapters
import MachineKit.FunctionPlans

/-! Close a method to a function before selecting the representation of its
input. This boundary reuses the function frontend's indexed representation
law and plan inference, so finite indices and finite families do not have to
be represented by the client. -/

namespace Engine.Method

variable {Q X B C D : Type} {R : Q → Type}

/-- A solved function to be compiled after choosing its input and output
presentation. The function itself is still an executable source expression. -/
def FunctionSolves (f : X → B) (goal : X → B → Prop) : Prop := ∀ x, goal x (f x)

/-- Closing an ordinary method through a provider proves the same
postcondition for the resulting function. The compiler must eliminate the
provider implementation from that function and plan all of its operations. -/
theorem Solves.function {p : X → Method R B} {goal : X → B → Prop}
    (h : Solves p goal) (d : Provider R D) :
    FunctionSolves (exposeCode (fun x => (d.execute (p x)).value)) goal := fun x => d.correct (h x)

/-- Closing a right fold leaves its ordinary fold structure visible for
representation and planning. Statelessness is needed to use the fold law. -/
theorem Solves.foldMaprFunction {A : X → Type} {values : (x : X) → List (A x)}
    {element : (x : X) → A x → Method R B} {combine : X → B → C → Method R C}
    {seed : X → Method R C} {goal : X → C → Prop}
    (h : Solves (fun x => foldMaprM (element x) (combine x) (seed x) (values x)) goal)
    (serve : ∀ q, Plan (R q)) :
    FunctionSolves (exposeCode fun x => (values x).foldr
      (fun a s => ((Provider.stateless serve).execute
        (combine x ((Provider.stateless serve).execute (element x a)).value s)).value)
      ((Provider.stateless serve).execute (seed x)).value) goal := by
  intro x
  have result := (Provider.stateless serve).correct (h x)
  rw [Provider.execute_foldMaprM] at result
  exact result

end Engine.Method

namespace MachineKit.Control.Quote
open Lean Meta Engine

/-- Present the function on uniform encoded data and use the existing
function planner. Every lowering stage returns a checked pointwise equation,
including all original inputs with empty finite families. -/
@[certificate_compiler Engine.Method.FunctionSolves]
def methodFunctionCertificate : Frontend := fun proof => do
  let ty ← inferType proof
  let f := ty.appFn!.appArg!
  let goal := ty.appArg!
  let statement ← AnswerPlan.adapt ⟨f,goal,proof⟩
  let (g,presentation) ← IndexedFold.present statement.fn
  let implementation ← plan g
  let solution ← mkAppM ``Domain.Presents.solves
    #[presentation,statement.post,statement.proof,implementation]
  Portable.fromProof solution

end MachineKit.Control.Quote
