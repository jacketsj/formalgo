import Engine.NativeRealFoldQuote

/-! The native-real target consumes the existing mathematically solved
function certificates. This target publishes a direct Formalgo real RAM
theorem with native division; it is separate from the natural-valued
portable certificate family. -/

namespace Engine.NativeReal.Quote
open Lean Meta Elab

/-- Compile a normalized method correctness proof to a real RAM theorem.
The existing indexed presentation supplies a complete structural data code.
The arithmetic projection is checked separately against the original
function, so the published postcondition is unchanged. -/
def fromProof (proof : Lean.Expr) : MetaM Lean.Expr := do
  let t ← instantiateMVars (← inferType proof)
  unless t.isAppOfArity ``Engine.Method.FunctionSolves 4 do
    throwError "native real input must be a Method.FunctionSolves certificate"
  let f := t.appFn!.appArg!
  let post := t.appArg!
  let q ← quote f
  let (_, presentation) ← MachineKit.Control.Quote.IndexedFold.present f
  let presentationType ← inferType presentation
  unless presentationType.isAppOfArity ``Engine.Domain.Presents 6 do
    throwError "native real input presentation has an unexpected proof type"
  let packed := presentationType.getAppArgs[2]!
  let domain := presentationType.getAppArgs[3]!
  let rtType ← mkAppOptM ``RoundTrip #[some packed, none]
  let rt ← synthInstance rtType
  let read ← mkAppM ``NativeReal.Expr.maxRead #[q.expression]
  let args ← mkAppM ``FoldLayout.args #[q.layout]
  let hread ← mkDecideProof (← mkAppM ``LE.le #[read, args])
  let scratch ← mkAppM ``NativeReal.Expr.scratchWords #[q.expression]
  let allocated ← mkAppM ``FoldLayout.scratchWords #[q.layout]
  let hscratch ← mkDecideProof (← mkAppM ``LE.le #[scratch, allocated])
  let result ← mkAppM ``FoldLayout.source_solvable
    #[q.layout, q.expression, hread, hscratch, domain, q.view, rt, f, q.agreement, post, proof]
  return ← instantiateMVars result

/-- Publish a checked theorem for exact mathematical real execution. -/
elab "build_native_real " name:ident " from " h:term : command => Command.liftTermElabM do
  let original ← Term.elabTerm h none
  Term.synthesizeSyntheticMVarsNoPostponing
  let proof ← fromProof (← instantiateMVars original)
  let proof := ShareCommon.shareCommon proof
  let type ← zetaReduce (← inferType proof)
  if type.hasFVar || proof.hasFVar || type.hasMVar || proof.hasMVar then
    throwError "unresolved variables in native real machine theorem"
  unless (MachineKit.claim? type).isSome do
    throwError "expected a native real machine theorem, found {type}"
  let n := (← getCurrNamespace) ++ name.getId
  addDecl (.thmDecl {name := n, type, value := proof, levelParams := []})
  MachineKit.checkDependencies n
  logInfo m!"{n} provides a native real RAM theorem"

end Engine.NativeReal.Quote
