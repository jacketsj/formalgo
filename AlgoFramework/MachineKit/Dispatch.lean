import MachineKit.Certificate
import MachineKit.Capabilities
import MachineKit.Derive

/-! Frontends describe a mathematical source and produce a certificate.
The dispatcher accepts only a certificate for the requested specification.
It never searches imported solution theorems. -/

/-- A theorem with a single explicit input proof and a Certificate conclusion. -/
register_label_attr certificate_lift

namespace MachineKit.Portable
open Lean Meta Elab

/-- Reuse an existing quotation pass. The replacement theorem takes the
same terms and equality proofs and records the common intermediate program.
This table is keyed by a compiler theorem, never by an algorithm. -/
initialize finishes : SimpleScopedEnvExtension (Name × Name) (NameMap (List Name)) ←
  registerSimpleScopedEnvExtension {
    name := by exact decl_name%
    initial := {}
    addEntry := fun t p => t.insert p.1 (p.2 :: t.getD p.1 [])
  }

elab "certificate_for " old:ident " use " newThm:ident : command => do
  let src ← resolveGlobalConstNoOverload old
  let dst ← resolveGlobalConstNoOverload newThm
  Command.liftTermElabM do
    forallTelescope (← getConstInfo dst).type fun _ t => do
      unless t.isAppOf ``Certificate do throwError "{dst} must produce a Certificate"
  finishes.add (src,dst)

syntax (name := certificate_frontend) "certificate_frontend " ident : attr

initialize sources : KeyedDeclsAttribute Frontend ←
  unsafe KeyedDeclsAttribute.init {
    name := `certificate_frontend
    descr := "Prepare a certificate from a mathematical specification"
    valueTypeName := ``Frontend
    evalKey := fun _ stx => resolveGlobalConstNoOverload stx[1]
  }

syntax (name := certificate_compiler) "certificate_compiler " ident : attr

/-- A proof compiler consumes a source theorem. Unlike a specification
frontend it can use a program named in the statement of that theorem. -/
initialize compilers : KeyedDeclsAttribute Frontend ←
  unsafe KeyedDeclsAttribute.init {
    name := `certificate_compiler
    descr := "Lower a program and its mathematical proof to a certificate"
    valueTypeName := ``Frontend
    evalKey := fun _ stx => resolveGlobalConstNoOverload stx[1]
  }

private def finish (e : Expr) : MetaM Expr := do
  let .const old us := e.getAppFn | throwError "expected a theorem application from quotation"
  let [newThm] := (finishes.getState (← getEnv)).getD old [] |
    throwError "expected a unique certificate_for registration for {old}"
  let proof := mkAppN (mkConst newThm us) e.getAppArgs
  check proof
  return proof

private def checkSpec (spec proof : Expr) : MetaM Expr := do
  let proof ← instantiateMVars proof
  let type ← instantiateMVars (← inferType proof)
  unless type.isAppOf ``Certificate do throwError "expected a certificate, found {type}"
  unless ← isDefEq type.appFn!.appArg! spec do
    throwError "frontend produced a certificate for a different specification\n{type}"
  if type.hasMVar || proof.hasMVar then throwError "unresolved frontend parameters"
  return proof

private def quoteSource (spec : Expr) : MetaM Expr := do
  let mut src := spec.consumeMData
  let env ← getEnv
  let mut seen : NameSet := {}
  while true do
    let some k := src.getAppFn.constName? | break
    if seen.contains k then break
    seen := seen.insert k
    match sources.getEntries env k with
    | [r] => return ← checkSpec spec (← r.value src)
    | [] =>
      match frontends.getEntries env k with
      | [r] => return ← checkSpec spec (← finish (← r.value src))
      | [] => pure ()
      | _ => throwError "ambiguous quotation for {k}"
    | _ => throwError "ambiguous certificate frontends for {k}"
    let some body ← unfoldDefinition? src true | break
    src := body.consumeMData
  throwError "no portable frontend for {spec}"

theorem Certificate.via {I O : Type} [Formalgo.Code I Nat] [Formalgo.Code O Nat]
    {p : Formalgo.Lib.IR.Prog} {s t : Formalgo.IOSpec I O} {budget : I → Nat}
    (c : Certificate p s budget) (h : MachineKit.Refines s t) : Certificate p t budget :=
  c.refine h

/-- Follow only registered mathematical refinements. In particular, a
single-target implementation is not evidence for all the targets. -/
def fromSpec (spec : Expr) : MetaM Expr := do
  let path ← MachineKit.plan spec
  if path.implementation.isSome then
    throwError "an implementation was selected without a reusable certificate for {spec}"
  let proof ← quoteSource path.source
  if let some h := path.refinement then return ← mkAppM ``Certificate.via #[proof,h]
  return proof

def fromProof (e : Expr) : MetaM Expr := do
  let type := (← instantiateMVars (← inferType e)).consumeMData
  if type.isAppOf ``Certificate then return e
  if type.isAppOf ``MachineKit.Refines then
    return ← mkAppM ``Certificate.via #[← fromSpec type.appFn!.appArg!, e]
  if let some k := type.getAppFn.constName? then
    match compilers.getEntries (← getEnv) k with
    | [r] =>
      let c ← instantiateMVars (← r.value e)
      unless (← inferType c).isAppOf ``Certificate && !c.hasMVar do
        throwError "proof compiler returned an incomplete certificate"
      return c
    | [] => pure ()
    | _ => throwError "ambiguous proof compilers for {k}"
  let mut matches' := #[]
  let mut errors := #[]
  for n in ← labelled `certificate_lift do
    let relevant ← forallTelescope (← getConstInfo n).type fun xs _ => do
      let some x := xs.back? | return false
      return (← inferType x).getAppFn.constName? == type.getAppFn.constName?
    unless relevant do continue
    try
      let proof ← withNewMCtxDepth do
        let p ← instantiateMVars (← mkAppM n #[e])
        unless (← inferType p).isAppOf ``Certificate && !p.hasMVar do
          throwError "incomplete certificate"
        return p
      matches' := matches'.push (n,proof)
    catch ex => errors := errors.push m!"{n}\n{ex.toMessageData}"
  if matches'.isEmpty then
    if !errors.isEmpty then throwError (MessageData.joinSep errors.toList m!"\n")
    throwError "no certificate adapter accepts {type}"
  let #[(_,proof)] := matches' | throwError "ambiguous certificate lifts {matches'.map (·.1)}"
  return proof

syntax (name := certificate_input) "certificate_input " ident : attr

/-- A nonstandard input code can provide its own compatibility proof.
Registrations are selected by the code constructor, independent of the problem. -/
abbrev Encoding := Expr → Expr → Expr → MetaM Expr

initialize encodings : KeyedDeclsAttribute Encoding ←
  unsafe KeyedDeclsAttribute.init {
    name := `certificate_input
    descr := "Publish targets for a certified representation of the input"
    valueTypeName := ``Encoding
    evalKey := fun _ stx => resolveGlobalConstNoOverload stx[1]
  }

-- For each composite code the compatibility proof uses the natural
-- and word encodings of its children as well as their compatibility
-- proofs. Count both trees, including the length code of a list.
private partial def codecSize (t : Expr) : MetaM (Nat × Nat) := do
  let v ← whnf t
  let pair := fun (l r : Nat × Nat) =>
    let n := 1 + l.1 + r.1
    (n, 2 * n + l.2 + r.2 + 1)
  if v.isAppOfArity ``Prod 2 then
    return pair (← codecSize v.appFn!.appArg!) (← codecSize v.appArg!)
  if v.isAppOfArity ``List 1 then return pair (1,3) (← codecSize v.appArg!)
  return (1,3)

/-- The result size limit for public instances must admit the complete
representation of both endpoints. Search heartbeats are unchanged. -/
def withCodecs (a b : Expr) (k : MetaM Expr) : MetaM Expr := do
  let n := 1 + max (← codecSize a).2 (← codecSize b).2
  if n ≤ synthInstance.maxSize.get (← getOptions) then return ← k
  withOptions (fun opts => synthInstance.maxSize.set opts n) k

private def targetsCore (cert : Expr) : MetaM Expr := do
  let t ← instantiateMVars (← inferType cert)
  let code := t.appFn!.appFn!.appArg!
  let cond ← mkAppM ``Capabilities.noDiv #[code]
  let allowed ← mkEq cond (mkConst ``Bool.true)
  unless ← isDefEq cond (mkConst ``Bool.true) do
    throwError "exact real target needs a division-free implementation"
  let witness ← mkExpectedTypeHint (← mkEqRefl cond) allowed
  let h ← mkAppM ``Capabilities.compile_noDiv #[code, witness]
  let input := t.getAppArgs[2]!
  if let some k := input.getAppFn.constName? then
    match encodings.getEntries (← getEnv) k with
    | [adapter] => return ← instantiateMVars (← adapter.value input cert h)
    | [] => pure ()
    | _ => throwError "ambiguous compatibility proofs for {input}"
  instantiateMVars (← mkAppM ``Certificate.all #[cert,h])

private def targets (cert : Expr) : MetaM Expr := do
  let t ← inferType cert
  withCodecs t.getAppArgs[0]! t.getAppArgs[1]! (targetsCore cert)

private def save (name : Name) (proof : Expr) (type : Expr) : TermElabM Unit := do
  if type.hasFVar || proof.hasFVar || type.hasMVar || proof.hasMVar then
    throwError "unresolved variables in {name}"
  addDecl (.thmDecl {name, type, value := proof, levelParams := []})
  checkDependencies name

/-- Publish the common statement and independent, ordinary Formalgo theorems. -/
def publish (name : Ident) (cert : Expr) (goal : Option Expr := none) : TermElabM Unit := do
  let root := (← getCurrNamespace) ++ name.getId
  -- Filling implicit program indices can duplicate large parts of a
  -- compiled proof. Share equal subexpressions before handing the result
  -- to the kernel and the transitive dependency audit.
  let proof := ShareCommon.shareCommon (← targets cert)
  let type ← instantiateMVars (← inferType proof)
  -- A reifier may use its own syntax. Keep the user's spelling of the
  -- relation, subject to the kernel's definitional equality check.
  let type := match goal with
    | none => type
    | some s => mkApp2 type.appFn!.appFn! s type.appArg!
  save root proof type
  for (suffix,proj) in [(`word,``Solves.word),(`integer,``Solves.integer),(`real,``Solves.real)] do
    -- A domain may intentionally encode an ordinary type differently.
    -- Project the exact representation proved above, including its instances.
    let term := mkApp (mkAppN (mkConst proj) type.getAppArgs) (mkConst root)
    let t ← instantiateMVars (← inferType term)
    let body := t.appArg!
    let raw := body.bindingBody!.consumeMData
    let result ← if raw.isAppOf ``Target.Within then
        lambdaTelescope body fun xs app => do
          let some expanded ← unfoldDefinition? app true | throwError "cannot expose target"
          return mkApp t.appFn! (← mkLambdaFVars xs expanded)
      else pure t
    unless (claim? result).isSome do throwError "unexpected target statement {result}"
    save (root ++ suffix) term result
  logInfo m!"{root} provides .word, .integer and .real"

elab "build_all " name:ident " from " h:term : command => Command.liftTermElabM do
  let e ← Term.elabTerm h none
  Term.synthesizeSyntheticMVarsNoPostponing
  publish name (← fromProof (← instantiateMVars e))

elab "build_all " name:ident " for " spec:term : command => Command.liftTermElabM do
  let e ← Term.elabTerm spec none
  Term.synthesizeSyntheticMVarsNoPostponing
  let goal ← instantiateMVars e
  publish name (← fromSpec goal) (some goal)

end MachineKit.Portable
