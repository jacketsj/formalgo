import Engine.Client
import Engine.Replicas
import Engine.Library.Table
import Engine.Library.Heap
import MachineKit.Dispatch
import MachineKit.WorkSize

/-! Choose suppliers after the source proof. Installations are scoped
instances, so an application can replace one implementation locally.
The client proof is specialized to the chosen implementation and its
laws. The ordinary compiler must still justify the resulting computation. -/
namespace MachineKit
open Engine
universe u v

class Supplier {D : Type u} (P : D → Prop) where
  value : D
  correct : P value

namespace Supplier
variable {D : Type u} {P : D → Prop} {A B : Type} {p : Client P A B} {valid : A → Prop}
    {goal : A → B → Prop} {time : A → Nat}

instance both {E : Type v} {Q : E → Prop} [d : Supplier P] [e : Supplier Q] :
    Supplier (Client.both P Q) :=
  ⟨(d.value,e.value),d.correct,e.correct⟩

instance (priority := low) heap [Inhabited A] (key : A → Nat) :
    Supplier (fun q : Pool A => q.Supports (Pool.byKey key) Nat.log2) :=
  ⟨Heap.pool key,Heap.supports key⟩

/-- Implement independent fixed-size states in a single table. The
client has only seen the transition and its public law. -/
instance (priority := low) replicas {I O V : Type} [Inhabited V]
    (f : V × I → V × O) : Supplier (Protocol.replicas f).Accepts where
  value := Component.keyed id id default f
  correct := by
    apply Interface.accepts (a := Protocol.replicas f)
      (Protocol.Refines.refl (Protocol.action default f)).copies 2
    · intro n
      change n + 2 ≤ 2 * (n + 1)
      omega
    · intro n m i _
      exact Nat.le_succ 1

abbrev pair {E : Type v} {Q : E → Prop} (d : Supplier P) (e : Supplier Q) :
    Supplier (Client.both P Q) := ⟨(d.value,e.value),d.correct,e.correct⟩

theorem specialize [d : Supplier P] (h : p.RunsFor valid goal time) :
    (p.link d.value).RunsFor valid goal time :=
  h d.value d.correct

theorem specializeAll [d : Supplier P] (h : p.RunsIn goal time) :
    (p.link d.value).RunsIn goal time :=
  h d.value d.correct

end Supplier

namespace Control.Quote
open Lean Meta Elab

syntax (name := supplier_compiler) "supplier_compiler " ident : attr

/-- A provider can derive an implementation from the mathematical
description of a dependency. Explicit suppliers take precedence. -/
initialize providers : KeyedDeclsAttribute Frontend ←
  unsafe KeyedDeclsAttribute.init {
    name := `supplier_compiler
    descr := "Compile a supplier for an interface and prove its requirements"
    valueTypeName := ``Frontend
    evalKey := fun _ stx => resolveGlobalConstNoOverload stx[1]
  }

partial def supply (P : Expr) : MetaM Expr := do
  let requested ← mkAppM ``Supplier #[P]
  if let .some d ← trySynthInstance requested then return d
  if P.isAppOf ``Client.both then
    let lhs ← supply P.appFn!.appArg!
    let rhs ← supply P.appArg!
    return ← mkAppM ``Supplier.pair #[lhs,rhs]
  if let some k := P.getAppFn.constName? then
    match providers.getEntries (← getEnv) k with
    | [r] =>
      let d ← instantiateMVars (← r.value P)
      unless !d.hasMVar && (← isDefEq (← inferType d) requested) do
        throwError "provider for {k} did not implement {P}"
      return d
    | [] => pure ()
    | _ => throwError "ambiguous supplier compilers for {k}"
  throwError "no supplier implements {P}"

def closeClient (h : Expr) : MetaM Expr := do
  let t ← inferType h
  let rule ← if t.isAppOf ``Client.RunsFor then pure ``Supplier.specialize
    else if t.isAppOf ``Client.RunsIn then pure ``Supplier.specializeAll
    else return h
  let args := t.getAppArgs
  checkServiceSize args.back!
  let d ← supply args[1]!
  -- The source theorem and its specialization have identical parameters.
  let proof ← mkAppOptM rule ((args ++ #[d,h]).map some)
  return ← instantiateMVars proof

@[certificate_compiler Engine.Client.RunsFor, certificate_compiler Engine.Client.RunsIn]
def client : Frontend := fun h => do
  Portable.fromProof (← closeClient h)

/-- The local request proof already contains the simulation and the
state-size bound. Its stream consequence is an ordinary client. -/
@[certificate_compiler Engine.PricedSimulation]
def simulation : Frontend := fun h => do
  client (← mkAppM ``Engine.PricedSimulation.runs #[h])

end Control.Quote
end MachineKit
