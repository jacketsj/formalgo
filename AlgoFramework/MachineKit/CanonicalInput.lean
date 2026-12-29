import MachineKit.PackedStep
import Engine.PlanDomain

/-! Specialize an observation to the image of an input domain. The new
plan receives only a represented input. Its correctness theorem must
commute on every original input, including every permitted empty case.
No hypothesis about arbitrary data in the representation is needed. -/
namespace MachineKit.Control.Quote.Input
open Lean Meta Engine

-- The registered cost observations on the left of a canonical
-- equation are its triggers. Avoid substituting and simplifying a
-- large program if none of these equations can apply. Rules without
-- triggers still receive the full simplification pass.
private def applicable (f : Expr) : MetaM Bool := do
  let atoms ← labelled `charge_atom
  for rule in ← labelled `source_canonical do
    let ty := (← getConstInfo rule).type
    let needed ← forallTelescope ty fun _ eq => do
      let some (_,lhs,_) := eq.eq? | return #[]
      return atoms.filter fun n => (lhs.find? (·.isConstOf n)).isSome
    if needed.all (fun n => (f.find? (·.isConstOf n)).isSome) then return true
  return false

private theorem onStored {X Y : Type} (f g : X → Y) (x y : X)
    (same : x = y) (agree : f y = g y) : f x = g x := by
  rw [same]
  exact agree

/-- Simplify at the canonical input and replace each stored field by
a fresh variable again. The resulting function must not depend on any
original field except through the supplied representation. -/
def compact? (d f : Expr) : MetaM (Option (Expr × Expr)) := do
  unless ← applicable f do return none
  let ty ← inferType d
  let laws ← identities `source_canonical
  let ctx ← Simp.mkContext {failIfUnchanged := false} #[laws]
  withLocalDeclD `source ty.appFn!.appArg! fun x =>
  withLocalDeclD `physical ty.appArg! fun y => do
    let input ← mkAppM ``Domain.encode #[d,x]
    let (stored,_) ← simp input ctx
    let (r,_) ← simp (mkApp f stored.expr) ctx
    if r.proof?.isNone then return none
    let result ← Packing.reuseExact stored.expr y r.expr
    if result.containsFVar x.fvarId! then return none
    let g ← mkLambdaFVars #[y] result
    -- Compute both normal forms at the same stored value. Comparing
    -- the entire loop to an unreduced encoder by conversion can unfold
    -- every branch and every iteration before finding a projection.
    let (back,_) ← simp (mkApp g stored.expr) ctx
    unless ← withReducible (isDefEq r.expr back.expr) do return none
    let meet ← mkEqTrans (← r.getProof) (← mkEqSymm (← back.getProof))
    let proof ← mkAppM ``onStored #[f,g,input,stored.expr,← stored.getProof,meet]
    let h ← mkLambdaFVars #[x] proof
    return some (g,h)

end MachineKit.Control.Quote.Input
