import Engine.NativeRealControllerEquations

/-! Compile the bounded scalar controller source form to a native-real RAM
theorem, retaining the original source input and output relation. A real
result or a singleton real-coordinate function occupies one output cell. -/

namespace Engine.NativeReal.ControllerQuote
open Lean Meta Elab

private def checkEq (h lhs rhs : E) : MetaM E := do
  let t ← mkEq lhs rhs
  let actual ← whnf (← inferType h)
  unless ← withTransparency .all (isDefEq actual t) do
    if actual.isAppOfArity ``Eq 3 then
      let lOk ← withTransparency .all (isDefEq actual.appFn!.appArg! lhs)
      throwError (m!"controller result equality disagrees with the original source\n" ++
        m!"left agrees: {lOk}\ncomputed: {actual.appArg!}\nexpected: {rhs}")
    throwError "controller result equality disagrees with source: unexpected equality type"
  mkExpectedTypeHint h t

/-- The input presentation is independent of the function body. A constant
witness requests the existing structural input domain even when nested
source loops require the separate native controller frontend. -/
private def inputDomain (A : E) : MetaM (E × E × E × E) := do
  let constant ← withLocalDeclD `input A fun x => do
    mkLambdaFVars #[x] (← realZero)
  let (_, proof) ← MachineKit.Control.Quote.IndexedFold.present constant
  let t ← inferType proof
  unless t.isAppOfArity ``Engine.Domain.Presents 6 do
    throwError "expected an indexed input domain"
  let packed := t.getAppArgs[2]!
  let domain := t.getAppArgs[3]!
  let rtType ← mkAppOptM ``RoundTrip #[some packed, none]
  let rt ← synthInstance rtType
  return (packed, domain, rtType.appArg!, rt)

/-- Reify an already normalized, mathematically solved bounded controller. -/
def fromProof (proof : E) : MetaM E := do
  let t ← instantiateMVars (← inferType proof)
  unless t.isAppOfArity ``Engine.Method.FunctionSolves 4 do
    throwError "native controller expects a Method.FunctionSolves certificate"
  let args := t.getAppArgs
  let A := args[0]!
  let Y := args[1]!
  let f := args[2]!
  let post := args[3]!
  let (packed, domain, codec, rt) ← inputDomain A
  let single ← isDefEq Y (mkConst ``Real)
  let output ← if single then mkAppM ``Equiv.refl #[mkConst ``Real] else do
    unless ← isDefEq Y (← mkArrow (mkApp (mkConst ``Fin) (mkNatLit 1)) (mkConst ``Real)) do
      throwError "native controller output must be real or a singleton real family"
    pure (mkConst ``singletonOutput)
  let (p, agreement) ← withLocalDeclD `source A fun x => do
    let scalar ← if single then pure (mkApp f x) else do
      let h ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, mkNatLit 1])
      let i ← mkAppOptM ``Fin.mk #[some (mkNatLit 1), some (mkNatLit 0), some h]
      pure (mkApp2 f x i)
    let s ← shape x scalar
    let (trees, fields) ← parseShape x s
    let p ← compilePlan x s trees fields
    let data ← mkAppOptM ``FoldLayout.retain
      #[some p.allocation.layout, some A, some packed, some codec, some domain, some p.view, some x]
    let scalarEq ← scalarAgreement x s p fields data
    let initial ← mkAppM ``FoldLayout.initialRegisters #[p.allocation.layout, data]
    let run ← mkAppM ``Action.run #[p.action, data, initial]
    let acc ← mkAppM ``Registers.acc #[run]
    let hs ← checkEq scalarEq acc scalar
    let eq ← if single then pure hs else do
      let fn ← mkAppM ``Equiv.toFun #[output]
      let h ← mkCongrArg fn hs
      withTransparency .all (mkEqTrans h (← mkAppM ``singleton_eq #[mkApp f x]))
    return (p, ← mkLambdaFVars #[x] eq)
  let result ← mkAppOptM ``Action.source_solvable
    #[some p.allocation.layout, some A, some packed, some Y, some codec,
      some p.action, some domain, some p.view, some rt, some output, some f,
      some agreement, some post, some proof]
  return ← instantiateMVars result

elab "build_native_controller " name:ident " from " h:term : command => Command.liftTermElabM do
  let original ← Term.elabTerm h none
  Term.synthesizeSyntheticMVarsNoPostponing
  let proof := ShareCommon.shareCommon (← fromProof (← instantiateMVars original))
  let type ← zetaReduce (← inferType proof)
  if type.hasFVar || proof.hasFVar || type.hasMVar || proof.hasMVar then
    throwError "unresolved variables in native controller machine theorem"
  unless (MachineKit.claim? type).isSome do
    throwError "expected a native controller machine theorem"
  let n := (← getCurrNamespace) ++ name.getId
  addDecl (.thmDecl {name := n, type, value := proof, levelParams := []})
  MachineKit.checkDependencies n
  logInfo m!"{n} provides a native real RAM controller theorem"

end Engine.NativeReal.ControllerQuote
