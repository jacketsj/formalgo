import Engine.MethodFold
import Engine.CapturedRightFold
import Engine.Adapters

/-! The high-level compiler adapter for provider-closed right folds. The
loop is implemented by the existing kernel backend; the provider's closed
seed and each element update are normalized as code. -/

namespace Engine.Method.Solves

variable {Q X A B C : Type} {R : Q → Type}

/-- Compile the right-fold source form with a stateless provider. Its
sequence of requests need not be unchanged, since each reply depends only
on the current question. The kernel bound pays for each read/update and
every test, initialization and final projection. A backend must establish
that those abstract actions are implementable with a uniform bounded charge
and the necessary storage and growth bounds before publishing a machine
certificate. -/
theorem foldMapr {values : X → List A}
    {element : X → A → Method R B} {combine : X → B → C → Method R C}
    {seed : X → Method R C} {goal : X → C → Prop}
    (h : Method.Solves (fun x => Method.foldMaprM (element x) (combine x) (seed x) (values x)) goal)
    (serve : ∀ q, Plan (R q)) :
    (Algorithm.capturedRightFold values
      (exposeCode fun x a s => ((Provider.stateless serve).execute
        (combine x ((Provider.stateless serve).execute (element x a)).value s)).value)
      (exposeCode fun x => ((Provider.stateless serve).execute (seed x)).value)).kernel.Solves
      goal (fun x => 2 * (values x).length + 5) := by
  apply Algorithm.solves
  intro x
  have result := (Provider.stateless serve).correct (h x)
  rw [Provider.execute_foldMaprM] at result
  exact result

/-- Use the same fold certificate with the default-element read supported by
current row backends. The mathematical fold requires no `Inhabited`
instance; this representation choice does. -/
@[method_adapter] theorem foldMaprRows [Inhabited A] {values : X → List A}
    {element : X → A → Method R B} {combine : X → B → C → Method R C}
    {seed : X → Method R C} {goal : X → C → Prop}
    (h : Method.Solves (fun x => Method.foldMaprM (element x) (combine x) (seed x) (values x)) goal)
    (serve : ∀ q, Plan (R q)) :
    (Algorithm.capturedRightFoldRows values
      (exposeCode fun x a s => ((Provider.stateless serve).execute
        (combine x ((Provider.stateless serve).execute (element x a)).value s)).value)
      (exposeCode fun x => ((Provider.stateless serve).execute (seed x)).value)).kernel.Solves
      goal (fun x => 2 * (values x).length + 5) := by
  apply Algorithm.solves
  intro x
  have result := (Provider.stateless serve).correct (h x)
  rw [Provider.execute_foldMaprM] at result
  exact result

end Engine.Method.Solves
