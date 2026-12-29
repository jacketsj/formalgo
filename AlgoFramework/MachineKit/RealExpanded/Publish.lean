import MachineKit.RealExpanded.Expose

/-!
# Publish the native region theorem of an existing certificate

Keep the exact input and output Code instances saved by the
source frontend, including local domain encodings. The result is
an ordinary checked theorem with the actual program in its type.
-/
namespace MachineKit.RealExpanded
open Lean Meta Elab

elab "publish_real_region " name:ident " from " cert:term : command => Command.liftTermElabM do
  let e ← Term.elabTerm cert none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let t ← instantiateMVars (← inferType e)
  unless t.isAppOfArity ``MachineKit.Portable.Certificate 7 do
    throwError "expected a closed portable certificate"
  let proof := ShareCommon.shareCommon (mkAppN (mkConst ``certificate_region) (t.getAppArgs.push e))
  let statement ← instantiateMVars (← inferType proof)
  let root := (← getCurrNamespace) ++ name.getId
  addDecl (.thmDecl {name := root, levelParams := [], type := statement, value := proof})
  MachineKit.checkDependencies root

end MachineKit.RealExpanded
