import MachineKit.RealExpanded.Certificate
import MachineKit.WordDispatch

/-!
# Recover a checked portable certificate from its word publication

`build_word` publishes `Certificate.word` applied to the reusable
source certificate. Expose exactly that certificate and its program
by name. This avoids re-running the quotation compiler or selecting
a different program from the same mathematical specification.
-/
namespace MachineKit.RealExpanded
open Lean Meta Elab

/-- Expose the actual certified intermediate program from an existing
`build_word` theorem. The new theorem and program are checked by Lean
and retain the original Code instances. -/
elab "expose_portable " name:ident " from " source:ident : command => Command.liftTermElabM do
  let sourceName ← resolveGlobalConstNoOverload source
  let info ← getConstInfo sourceName
  let .thmInfo thm := info | throwError "expected a published word theorem"
  let body := thm.value.consumeMData
  unless body.getAppFn.isConstOf ``MachineKit.Portable.Certificate.word do
    throwError "expected the original Certificate.word publication"
  let cert := body.getAppArgs[11]!
  let certType ← instantiateMVars (← inferType cert)
  unless certType.isAppOfArity ``MachineKit.Portable.Certificate 7 do
    throwError "word publication does not carry a closed portable certificate"
  let args := certType.getAppArgs
  let p := args[4]!
  let root := (← getCurrNamespace) ++ name.getId
  let codeName := root ++ `program
  let certName := root ++ `certificate
  let programType ← inferType p
  addDecl (.defnDecl {name := codeName, levelParams := [], type := programType, value := ShareCommon.shareCommon p, hints := .abbrev, safety := .safe})
  let statement := mkAppN certType.getAppFn (args.set! 4 (mkConst codeName))
  addDecl (.thmDecl {name := certName, levelParams := [], type := ShareCommon.shareCommon statement, value := ShareCommon.shareCommon cert})
  MachineKit.checkDependencies certName
  logInfo m!"{certName} retains the program from {sourceName}"

end MachineKit.RealExpanded
