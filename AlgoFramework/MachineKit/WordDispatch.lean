import MachineKit.Dispatch
import MachineKit.Domain
import MachineKit.PlanRules

/-! Publish a TD word RAM theorem from a natural-valued certificate.
The word target supports native floor division, independently of the
division-free common certificate targets. Both ordinary and explicit
domain encodings retain their exact input and output codes and the
certificate's polynomial growth bound. -/

namespace MachineKit.Portable
open Formalgo Formalgo.Lib.IR

/-- The arithmetic operations supported by the natural IR lowering. -/
abbrev wordArithmetic : List WordRAM.Operation := [.less, .add, .sub, .mul, .div]

/-- Every IR program lowers to instructions supported by this operation set.
The separate arithmetic overflow/growth obligations remain in its
certificate. -/
theorem wordArithmetic_supported (p : Prog) : (flat p).supported wordArithmetic := by
  exact compileNat_supported (compileBlock p) wordArithmetic
    (by simp) (by simp) (by simp) (.inr (by simp))

open Lean Meta Elab

/-- Inspect the actual code in the certificate, rather than install a
global representation on its mathematical source or result type. -/
private def representationType (type code : Lean.Expr) : MetaM Lean.Expr := do
  if code.isAppOf ``Engine.Domain.code then
    return (← inferType code.getAppArgs[2]!).appArg!
  return type

private def compatibility (type code : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  if code.isAppOf ``Engine.Domain.code then
    let a := code.getAppArgs
    let proof ← mkAppOptM ``Engine.Domain.wordCompat
      #[some type, some a[1]!, some a[2]!, some a[4]!, none, none]
    let t ← inferType proof
    return (t.appArg!, proof)
  let t ← mkAppOptM ``WordCodeCompat #[some type, some code, none]
  let proof ← synthInstance t
  return (t.appArg!, proof)

/-- End-to-end publication uses the exact natural certificate, including
its proof that every intermediate fits the selected transdichotomous
word width, rather than a new target-specific source proof. -/
def wordTarget (cert : Lean.Expr) : MetaM Lean.Expr := do
  let t ← instantiateMVars (← inferType cert)
  unless t.isAppOfArity ``Certificate 7 do throwError "expected a portable certificate"
  let args := t.getAppArgs
  let a ← representationType args[0]! args[2]!
  let b ← representationType args[1]! args[3]!
  withCodecs a b do
    let (ic, hi) ← compatibility args[0]! args[2]!
    let (oc, ho) ← compatibility args[1]! args[3]!
    let support ← mkAppM ``wordArithmetic_supported #[args[4]!]
    let proof ← mkAppOptM ``Certificate.word
      #[some args[0]!, some args[1]!, some args[2]!, some args[3]!,
        some args[4]!, some args[5]!, some args[6]!,
        some ic, some oc, some hi, some ho, some cert, some (mkConst ``wordArithmetic),
        some support]
    instantiateMVars proof

private def publishWord (name : Ident) (cert : Lean.Expr) : TermElabM Unit := do
  let proof := ShareCommon.shareCommon (← wordTarget cert)
  let type ← instantiateMVars (← inferType proof)
  if proof.hasFVar || type.hasFVar || proof.hasMVar || type.hasMVar then
    throwError "unresolved variables in word RAM theorem"
  unless (claim? type).isSome do throwError "expected a TD word RAM machine theorem"
  let n := (← getCurrNamespace) ++ name.getId
  addDecl (.thmDecl {name := n, type, value := proof, levelParams := []})
  checkDependencies n
  logInfo m!"{n} provides a TD word RAM theorem"

elab "build_word " name:ident " from " h:term : command => Command.liftTermElabM do
  let e ← Term.elabTerm h none
  Term.synthesizeSyntheticMVarsNoPostponing
  let cert ← withOptions (MachineKit.nativeDivision.set · true)
    (fromProof (← instantiateMVars e))
  publishWord name cert

elab "build_word " name:ident " for " spec:term : command => Command.liftTermElabM do
  let e ← Term.elabTerm spec none
  Term.synthesizeSyntheticMVarsNoPostponing
  let cert ← withOptions (MachineKit.nativeDivision.set · true)
    (fromSpec (← instantiateMVars e))
  publishWord name cert

end MachineKit.Portable
