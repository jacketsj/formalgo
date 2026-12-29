import Lean

/-! Compiler boundaries. Each stage identifies the operation being proved.
A caller receives a checked theorem instead of the proof term for every
nested step. The complete set of dependencies remains visible to Lean. -/

namespace MachineKit.Build
open Lean Meta

initialize registerTraceClass `MachineKit.phases

/-- Use a stable label on both success and failure. Keep the original
exception tag so a timeout still propagates across speculative plans. -/
def phase {m : Type → Type} [Monad m] [MonadTrace m] [MonadOptions m]
    [MonadExcept Exception m] [MonadLiftT BaseIO m] {α : Type} (label : String)
    (act : m α) : m α := do
  let track ← isTracingEnabledFor `MachineKit.phases
  let start ← if track then IO.monoMsNow else pure 0
  let units ← if track then IO.getNumHeartbeats else pure 0
  if track then dbg_trace s!"[MachineKit] starting {label}"
  try
    let result ← act
    if track then
      let elapsed := (← IO.monoMsNow) - start
      let used := ((← IO.getNumHeartbeats) - units) / 1000
      dbg_trace s!"[MachineKit] {label} took {elapsed} ms, {used} heartbeats"
    return result
  catch ex =>
    match ex with
    | .error ref msg =>
      let context := m!"While {label}\n{msg}"
      throw (.error ref (.tagged msg.stripNestedTags.kind context))
    | .internal .. => throw ex

-- The command front end emits closed, monomorphic declarations. Keeping
-- each proof opaque avoids unfolding an entire earlier stage in later
-- comparisons. Algorithms must remain reducible.
private def store (kind : Name) (term : Expr) (proof : Bool) : MetaM Expr := do
  -- Infer the type of the shared value. Otherwise the kernel compares
  -- an expanded type against a shared term at every dependent argument.
  let value := ShareCommon.shareCommon (← instantiateMVars term)
  let type ← instantiateMVars (← inferType value)
  if value.hasMVar || type.hasMVar || value.hasFVar || type.hasFVar then
    throwError "Unresolved variables at the {kind} boundary"
  if proof then
    unless ← isProp type do throwError "Expected a proof at the {kind} boundary"
  let name := mkPrivateName (← getEnv) (← mkAuxDeclName kind)
  let decl := if proof then
      Declaration.thmDecl { name, type, value, levelParams := [] }
    else
      Declaration.defnDecl {
        name, type, value, levelParams := [], hints := .regular 1, safety := .safe }
  -- Check now so the error is attributed to the producer. The final
  -- certificate still undergoes the normal dependency audit.
  withOptions (Elab.async.set · false) (addDecl decl)
  return mkConst name

/-- Check a closed proposition and pass its proof across the interface. -/
def evidence (kind : Name) (proof : Expr) : MetaM Expr :=
  store kind proof true

/-- Expose the computation of a checked plan through a private definition. -/
def implementation (kind : Name) (value : Expr) : MetaM Expr :=
  store kind value false

end MachineKit.Build
