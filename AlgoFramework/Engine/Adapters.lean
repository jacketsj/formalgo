import Engine.MethodQuote
import MachineKit.Derive

/-! Adapters are ordinary theorems with a client proof and an implementation
as explicit inputs. They choose the source language for the next compiler.
The dispatcher neither inspects that language nor guesses where code lives. -/
namespace Engine.MethodQuote
open Lean Meta Elab Term

def eraseProof (h : Expr) : MetaM Expr := do
  let mut target ← instantiateMVars (← inferType h)
  let mut proof := h
  while let some slot := target.find? (·.isAppOfArity ``exposeCode 2) do
    if slot.hasLooseBVars then
      throwError "mark the whole function with exposeCode, including its binders"
    let subject := slot.appArg!
    let input := (← unfoldDefinition? subject true).getD subject
    let r ← normalize input
    let f ← withLocalDeclD `code (← inferType subject) fun x =>
      mkLambdaFVars #[x] (target.replace fun e => if e == slot then some x else none)
    proof ← mkEqMP (← mkCongrArg f (← r.getProof)) proof
    target := f.beta #[r.expr]
  mkExpectedTypeHint proof target

private def adapt (h d : Term) : TermElabM Expr := do
  let src ← withoutModifyingState do
    instantiateMVars (← inferType (← elabTerm h none))
  let mut found := #[]
  let mut rejected := #[]
  for name in ← labelled `method_adapter do
    let relevant ← forallTelescope (← getConstInfo name).type fun args _ => do
      let explicit ← args.filterM fun x => return (← x.fvarId!.getDecl).binderInfo.isExplicit
      let #[p,_] := explicit | return false
      let dom ← inferType p
      return dom.getAppFn.isConst && dom.getAppFn.constName? == src.getAppFn.constName?
    unless relevant do continue
    -- Elaborate both arguments together so the type of the proof can
    -- determine parameters of the implementation and conversely.
    let call ← `($(mkIdent name) $h $d)
    try
      let proof ← withoutModifyingState do
        let e ← elabTerm call none
        synthesizeSyntheticMVarsNoPostponing
        let e ← instantiateMVars e
        if e.hasMVar then throwError "unresolved adapter parameters"
        return e
      found := found.push (name,proof)
    catch ex =>
      rejected := rejected.push m!"{name} rejected the implementation\n{ex.toMessageData}"
  if found.isEmpty then
    if !rejected.isEmpty then throwError (MessageData.joinSep rejected.toList m!"\n")
    throwError "no @[method_adapter] accepts {src}"
  let #[(_,proof)] := found |
    throwError "ambiguous method adapters {found.map (·.1)}. Apply the desired theorem explicitly."
  eraseProof proof

elab "lower_method% " h:term : term => do
  let proof ← elabTerm h none
  synthesizeSyntheticMVarsNoPostponing
  eraseProof (← instantiateMVars proof)

elab "apply_method% " h:term " using " d:term : term => do
  adapt h d

/-- Show only the contract at the backend boundary. In particular, keep the
proof of normalization out of an author's editor and diagnostic log. -/
elab "#method_check " h:term " using " d:term : command => Command.liftTermElabM do
  let result ← adapt h d
  logInfo m!"{← instantiateMVars (← inferType result)}"

end Engine.MethodQuote

macro "compile_method " n:ident " from " h:term " using " d:term : command =>
  `(derive_machine $n from apply_method% $h using $d)
macro "compile_method " n:ident " from " h:term : command =>
  `(derive_machine $n from lower_method% $h)
