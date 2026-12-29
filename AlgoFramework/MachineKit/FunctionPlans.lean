import Engine.PlanDomain
import MachineKit.AnswerPlan
import MachineKit.BuildStages
import MachineKit.IndexedFold
import MachineKit.InitialAllowance
import MachineKit.CanonicalInput
import MachineKit.ArithmeticPlans
import MachineKit.StoredLink
import MachineKit.PromisedInput
import MachineKit.SearchPlan
import MachineKit.PlanInference
import MachineKit.QuotedTime
import MachineKit.QuoteProgram

/-! Attach a plan to a theorem stated directly about a function. Recover
the relation by abstracting the exact application named by the author.
Keep any repeated uses of that application tied to the same result. -/
namespace MachineKit.Control.Quote
open Lean Meta Elab Engine

private theorem attach {A B : Type} {f : A → B} (a : Algorithm f)
    (spec : A → B → Prop) (h : ∀ x, spec x (f x)) : a.kernel.Solves spec a.cost :=
  a.solves h

/-- Abstract only the selected application. Definitionally equal occurrences
on the specification side must remain part of the mathematical claim. -/
private def relation (f h : Expr) : MetaM Expr := do
  let ft ← whnf (← inferType f)
  unless ft.isForall do throwError "expected a function, got {ft}"
  let A := ft.bindingDomain!
  let ht ← whnf (← inferType h)
  unless ht.isForall do throwError "expected a theorem about all inputs"
  unless ← isDefEq ht.bindingDomain! A do
    throwError "the theorem is on {ht.bindingDomain!}, but the plan expects {A}"
  withLocalDeclD `input A fun x =>
  withLocalDeclD `result (ft.bindingBody!.instantiate1 x) fun y => do
    let claim := ht.bindingBody!.instantiate1 x
    let key := (mkApp f x).headBeta.consumeMData
    let post := claim.replace fun e =>
      if e.consumeMData == key then some y else none
    unless post.containsFVar y.fvarId! do
      throwError "expected {key} in {claim}. Name the function as it appears in the theorem"
    mkLambdaFVars #[x,y] post

def attachProof (f a h : Expr) : MetaM Expr := do
  let proof ← mkAppM ``attach #[a,← relation f h,h]
  check proof
  return proof

/-- Each stage certifies pointwise agreement on the image of its
encoding. A family may erase its indices before its fields acquire
individual representations. The two proofs compose without introducing
a decoder obligation for values outside either image. -/
private def presentInput? (f : Expr) : MetaM (Option (Expr × Expr)) := do
  let (A,_) ← functionTypes f
  let fieldStage : Expr → MetaM (Option (Expr × Expr)) := fun (fn : Expr) => do
    let (X,_) ← functionTypes fn
    let some d ← Input.domain? X | return none
    let (g,eq) ← Input.observe d fn (planHeads (← Plans.rules))
    let h ← mkAppM ``Domain.Presents.of_decode #[d,fn,g,eq]
    let h ← Build.evidence `fieldInput h
    if let some (impl,agree) ← Input.compact? d g then
      let agreement ← mkAppM ``Domain.Presents.congr #[h,impl,agree]
      return some (impl,← Build.evidence `canonicalInput agreement)
    return some (g,h)
  -- A certified implementation with exactly this input owns its
  -- representation. Decoding its argument here would force the caller
  -- to rebuild a logical collection just so the callee could encode it.
  let rules ← Plans.rules
  let direct ← withLocalDeclD `input A fun a => do
    let v ← expose (mkApp f a) (planHeads rules ++ primitives)
    -- A recurrence with substituted arguments consumes this input
    -- directly. Keep its argument types available to the view selector.
    if (← resultUsing? a v).isSome then return true
    if (Plans.eligible rules v).isEmpty then return false
    unless v.appArg! == a do return false
    return (← Plans.select? rules a v).isSome
  if direct then return none
  unless ← IndexedFold.needed A do return ← fieldStage f
  let (g,h) ← Build.phase "lowering indexed inputs" (IndexedFold.present f)
  let some (k,j) ← fieldStage g | return some (g,h)
  return some (k,← mkAppM ``Domain.Presents.trans #[h,j])

private def closedTerm (s : Syntax) : TermElabM Expr := do
  let e ← Term.elabTerm s none
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

private def usingPlan (impl h : Syntax) : TermElabM Expr := do
  let a ← closedTerm impl
  let type ← whnf (← inferType a)
  unless type.isAppOf ``Algorithm do throwError "expected an Algorithm, found {type}"
  attachProof type.appArg! a (← closedTerm h)

private def inferred (fn h : Syntax) (view : Option Syntax := none) : TermElabM Expr := do
  let source ← closedTerm fn
  let sound ← closedTerm h
  let post ← relation source sound
  let custom ← view.mapM closedTerm
  let ⟨f,claim,proof⟩ ← AnswerPlan.adapt ⟨source,post,sound⟩ custom
  let term ← if let some (g,h) ← Build.phase "representing inputs" (presentInput? f) then do
      let a ← Build.phase "planning the represented function" (plan g)
      let a ← Build.phase "checking the plan" (Build.implementation `algorithm a)
      mkAppM ``Domain.Presents.solves #[h,claim,proof,a]
    else do
      let a ← Build.phase "planning the function" (plan f)
      mkAppM ``attach #[a,claim,proof]
  Build.phase "checking the solution" (Build.evidence `solution term)

private def domainEstimate (bound : Expr) (estimate : Syntax) : TermElabM Expr := do
  let actual ← Work.advertised bound
  let term ← Term.elabTerm estimate (some (← inferType actual))
  Term.synthesizeSyntheticMVarsNoPostponing
  let time ← publicTime (← instantiateMVars term)
  if ← isDefEq (← inferType time) (← inferType actual) then
    Work.comparison actual time
  else do
    let law ← Work.comparison (← publicTime bound.appArg!) time
    let d := bound.appFn!.appFn!.appArg!
    mkAppM ``Dominated.comp #[law,← mkAppM ``Domain.encode #[d]]

/-- Only accounting is speculative. A coarser allowance can fail an
output-sensitive estimate. In that case try the original cost. Once the
estimate is selected, preserve it and any error from the backend. -/
private def estimatePlan (proof : Expr) (bound : Syntax) :
    TermElabM (Expr × Option Expr) := do
  let price := fun (p : Expr) => do
    let ty ← inferType p
    if ty.isAppOf ``Kernel.SolvesOn || ty.isAppOf ``Kernel.RunsOn then
      return (p,some (← domainEstimate ty bound))
    return (← Work.charge p bound,none)
  if let some result ← observing? do
    let some p ← Work.initialAllowance? proof | failure
    price p
  then return result
  price proof

private def publishPlan (name : Ident) (proof : TermElabM Expr)
    (estimate : Option Syntax := none) : Command.CommandElabM Unit :=
  Command.liftTermElabM do
    let h ← closePromise (← closeTriple (← closeClient (← proof)))
    let (p,adjust) ← match estimate with
      | none => pure (h,none)
      | some bound => Build.phase "checking the time estimate" (estimatePlan h bound)
    let base ← Build.phase "compiling the implementation" (Portable.fromProof p)
    let cert ← match adjust with
      | none => pure base
      | some fact => Build.phase "transferring the public estimate" (Work.restate base fact)
    Build.phase "publishing the machine theorem" (Portable.publish name cert)

/-- Give a function and its ordinary pointwise correctness theorem. -/
elab "build_all " name:ident " for " fn:term " from " h:term : command =>
  publishPlan name (inferred fn h)

/-- Attach an explicitly chosen implementation of a named function. -/
elab "build_all " name:ident " from " h:term " using " impl:term : command =>
  publishPlan name (usingPlan impl h)

/-- Choose an asymptotic estimate. The source theorem, implementation
and comparison are all checked. -/
elab "build_all " name:ident " within " bound:term:max " for " fn:term " from " h:term : command =>
  publishPlan name (inferred fn h) (some bound)

elab "build_all " name:ident " within " bound:term:max " from " h:term : command =>
  publishPlan name (closedTerm h) (some bound)

elab "build_all " name:ident " within " bound:term:max " from " h:term
    " using " impl:term : command =>
  publishPlan name (usingPlan impl h) (some bound)

/-- Choose a presentation for the output. This can be a different
domain at each input. The cost of forming the presentation is included. -/
elab "build_all " name:ident " for " fn:term " using " view:term " from " h:term : command =>
  publishPlan name (inferred fn h (some view))

elab "build_all " name:ident " within " bound:term:max " for " fn:term
    " using " view:term " from " h:term : command =>
  publishPlan name (inferred fn h (some view)) (some bound)

end MachineKit.Control.Quote
