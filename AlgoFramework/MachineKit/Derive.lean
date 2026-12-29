import MachineKit.Rules
import MachineKit.Reify
import MachineKit.Transfer
import CompilerLab.ScalarRAM

/-!
# Infer a complete machine theorem from a source specification

LLM-generated; not checked by a human.
-/

/-- Register a backend theorem whose single explicit parameter is a source
correctness proof. The instantiated result must be a complete machine claim. -/
register_label_attr machine_lift

namespace MachineKit
open Formalgo

open Lean Meta Elab

/-- A frontend proposes a proof for the input spec. The dispatcher checks
its conclusion, and the kernel checks the proof before publication. -/
abbrev Frontend := Expr → MetaM Expr

syntax (name := machine_frontend) "machine_frontend " ident : attr

initialize frontends : KeyedDeclsAttribute Frontend ←
  unsafe KeyedDeclsAttribute.init {
    name := `machine_frontend
    descr := "Register a proof-producing compiler keyed by a source specification"
    valueTypeName := ``Frontend
    evalKey := fun _ stx => resolveGlobalConstNoOverload stx[1]
  }

private def pairTree (v f : Expr) : MetaM Expr := do
  withLocalDeclD `x v fun x => withLocalDeclD `y v fun y => do
    let app := mkApp2 f x y
    quotePair x y app

/-- The time function and machine come from the proof. Replace only the spec argument. -/
private def restate (type s : Expr) : MetaM Expr := do
  let some _ := claim? type | throwError "expected a closed Formalgo machine theorem, got {type}"
  let swap := fun (t : Expr) => mkApp2 t.appFn!.appFn! s t.appArg!
  let t := type.consumeMData
  if t.isAppOf ``Exists then
    let body := t.appArg!
    return mkApp t.appFn! (body.updateLambdaE! body.bindingDomain! (swap body.bindingBody!.consumeMData))
  return swap t

private partial def steps (tree : Expr) : Nat :=
  if tree.isAppOf ``CompilerLab.Term.app then
    steps tree.appFn!.appArg! + steps tree.appArg! + 1
  else 1

/-- Present the generated bound with a literal operation list or a scalar step count.
The kernel checks these predictions against the actual target and program length. -/
private def present (type tree : Expr) : MetaM Expr := do
  let mul := (tree.find? (·.isConstOf ``CompilerLab.Arith.mul)).isSome
  let ops ← mkListLit (mkConst ``WordRAM.Operation)
    (([``WordRAM.Operation.less, ``WordRAM.Operation.add, ``WordRAM.Operation.sub] ++
      (if mul then [``WordRAM.Operation.mul] else [])).map (fun op => mkConst op))
  return type.replace fun t =>
    if t.isAppOf ``Rule.target || t.isAppOf ``CompilerLab.Word.target then some ops
    else if t.isAppOfArity ``HAdd.hAdd 6 && t.appFn!.appArg!.isAppOf ``CompilerLab.Term.scalarCodeLength
      then some (mkNatLit (steps tree + 1))
    else none

private theorem linearOfEqual (r : Rule) (f : Update) (h : r.eval = f) :
    ∃ C : ℕ, (tdWordRAM r.target).SolvableWithin (spec f) (fun p => C * length p) :=
  h ▸ r.linear

private def compile? (s : Expr) : MetaM (Option (Expr × Expr)) := do
  if let some key := s.getAppFn.constName? then
    let rules := frontends.getEntries (← getEnv) key
    unless rules.isEmpty do
      let [rule] := rules | throwError "multiple compilers for {key}: {rules.map (·.declName)}"
      let proof ← instantiateMVars (← rule.value s)
      let type ← instantiateMVars (← inferType proof)
      let some c := claim? type | throwError "{rule.declName} returned an incomplete theorem"
      unless ← isDefEq c.appFn!.appArg! s do
        throwError "{rule.declName} returned a theorem about a different specification"
      logInfo m!"compiled with {rule.declName}"
      return some (← restate type s, proof)
  if s.isAppOf ``spec then
    let (tree, eq) ← reflectProvedUpdate s.appArg!
    let proof := mkApp3 (mkConst ``linearOfEqual) tree s.appArg! eq
    logInfo m!"compiled with {(``Rule.linear)}"
    return some (← present (← inferType proof) tree, proof)
  let (backend, tree) ←
    if s.isAppOf ``rows || s.isAppOf ``CompilerLab.Sparse.spec then
      pure ((if s.isAppOf ``rows then ``CompilerLab.Word.linear else ``CompilerLab.Sparse.linear),
        ← pairTree (mkConst ``Nat) s.appArg!)
    else if s.isAppOf ``scalar then do
      let v := s.appFn!.appArg!
      let backend ← if ← isDefEq v (mkConst ``Int) then pure ``CompilerLab.scalarInteger_correct
        else if ← isDefEq v (mkConst ``Real) then pure ``CompilerLab.scalarReal_correct
        else throwError "no scalar backend for {v}"
      pure (backend, ← pairTree v s.appArg!)
    else return none
  let proof := mkApp (mkConst backend) tree
  let type ← present (← restate (← inferType proof) s) tree
  logInfo m!"compiled with {backend}"
  return some (type, proof)

private def source (stx : Syntax) : TermElabM Expr := do
  let e ← Term.elabTerm stx none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e := (← instantiateMVars e).consumeMData
  if e.hasMVar || e.hasFVar then throwError "expected a closed source specification"
  unless (← inferType e).isAppOf ``IOSpec do throwError "expected a Formalgo IOSpec, got {e}"
  return e

private def compileOrReuse (s : Expr) : MetaM (Option (Expr × Expr)) := do
  if let some result ← compile? s then return some result
  let found ← providers s
  let #[name] := found | do
    if found.isEmpty then return none
    throwError "multiple implementations for {s}. Use an explicit bound with machine_lookup. Found {found}"
  let h := mkConst name
  logInfo m!"reused {name}"
  return some (← restate (← inferType h) s, h)

private partial def derive (s : Expr) (extra : Option Expr := none) (depth : Nat := 0) : TermElabM (Expr × Expr) := do
  let p ← plan s
  let (raw, machine) ← match p.implementation with
    | some h => pure (← inferType h, h)
    | none => do
      if let some r ← compileOrReuse p.source then pure r
      else
        -- Respect explicit choices and exact providers before looking through aliases.
        let some body ← unfoldDefinition? p.source true |
          throwError "no compiler or imported machine theorem for {p.source}"
        if depth ≥ 16 || body.isAppOf ``IOSpec.mk then
          throwError "no compiler or imported machine theorem for {p.source}"
        derive body.consumeMData none (depth+1)
  let refinement ← match p.refinement, extra with
    | some ab, some bc => pure (some (← mkAppM ``Refines.trans #[ab, bc]))
    | a, b => pure (a <|> b)
  let some e := refinement | return (← restate raw s, machine)
  let goal := (← inferType e).appArg!
  -- Keep symbolic operations during tactic elaboration. The kernel checks
  -- conversion to literal operations once when publishing the theorem.
  let result ← Term.elabTermEnsuringType (← `(by
    machine_transfer $(← Term.exprToSyntax machine)
    exact $(← Term.exprToSyntax e))) (← restate (← inferType machine) goal)
  Term.synthesizeSyntheticMVarsNoPostponing
  return (← restate raw goal, ← instantiateMVars result)

private def publish (id : Ident) (type proof : Expr) : TermElabM Unit := do
  let name := (← getCurrNamespace) ++ id.getId
  if proof.hasMVar || proof.hasFVar || type.hasMVar || type.hasFVar then
    throwError "machine result contains unresolved variables"
  addDecl (.thmDecl {name, type, value := proof, levelParams := []})
  checkDependencies name
  logInfo m!"verified {name} (use #machine_check {name} for the full statement)"

elab "derive_machine " n:ident " for " s:term : command => Command.liftTermElabM do
  let (type, proof) ← derive (← source s)
  publish n type proof

elab "derive_machine " n:ident " for " s:term " via " h:ident " using " valid:term : command =>
  Command.liftTermElabM do
    let src ← resolveGlobalConstNoOverload h
    let type ← restate (← getConstInfo src).type (← source s)
    let proof ← Term.elabTermEnsuringType (← `(by machine_transfer $h; exact $valid)) type
    Term.synthesizeSyntheticMVarsNoPostponing
    publish n type (← instantiateMVars proof)

/-- Keep errors from backends for this contract. A sibling backend may still succeed. -/
private def liftProof? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let src := (← inferType e).consumeMData
  let mut found := #[]
  let mut rejected : Array MessageData := #[]
  for name in ← labelled `machine_lift do
    let relevant ← forallTelescope (← getConstInfo name).type fun args _ => do
      let some h := args.back? | return false
      let dom := (← inferType h).consumeMData
      return dom.getAppFn.isConst && dom.getAppFn.constName? == src.getAppFn.constName?
    try
      let r ← withNewMCtxDepth do
        let proof ← instantiateMVars (← mkAppM name #[e])
        let type ← instantiateMVars (← inferType proof)
        if type.hasMVar || proof.hasMVar then throwError "unresolved implementation parameters"
        if (claim? type).isNone then throwError "incomplete implementation theorem"
        return (name, type, proof)
      found := found.push r
    catch ex =>
      if relevant then rejected := rejected.push m!"{name} could not compile this proof\n{ex.toMessageData}"
  if found.isEmpty then
    if !rejected.isEmpty then throwError (MessageData.joinSep rejected.toList m!"\n")
    return none
  let #[(name, type, proof)] := found |
    throwError "ambiguous machine lifts {found.map (·.1)}"
  logInfo m!"lifted with {name}"
  return some (type, proof)

/-- Use only the mathematical proof. The source, target, algorithm, machine,
and time bound are inferred. -/
elab "derive_machine " n:ident " from " h:term : command => Command.liftTermElabM do
  let e ← Term.elabTerm h none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if let some (type, proof) ← liftProof? e then
    return ← publish n type proof
  let e ← if (← inferType e).isAppOf ``Refines then pure e else do
    try mkAppM ``refines_of_correct #[e]
    catch _ => throwError "no registered machine lift matched the proof. Expected Refines source target or ∀ i, target.valid i (run f i)"
  let t ← instantiateMVars (← inferType e)
  let (type, proof) ← derive t.appFn!.appArg!.consumeMData (some e)
  publish n type proof

end MachineKit
