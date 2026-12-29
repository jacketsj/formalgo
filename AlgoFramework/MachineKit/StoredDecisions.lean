import MachineKit.StoredExpressions
import Engine.Library.StoredDecision

/-! Reify a mathematical recursive decision and its resumption function
into compositional stored operations. -/
namespace MachineKit.Control.Quote.Stored

open Lean Meta
open Engine
open Engine.Stored

private def doneCode {α A F B X G Y D W : Type} {input : Stored α D W}
    {t : Stored α B Y} {f : D → B} (s : Stored α A X) (frame : Stored α F G)
    (result : Write input t f) :
    DecisionCode input s frame t (fun a => Decision.done (f a)) :=
  DecisionCode.done result

private def nextCode {α A F B X G Y D W : Type} {input : Stored α D W}
    {s : Stored α A X} {frame : Stored α F G} {child : D → A} {save : D → F}
    (t : Stored α B Y) (arg : Read input s child) (saved : Read input frame save) :
    DecisionCode input s frame t (fun a => Decision.next (child a) (save a)) :=
  DecisionCode.next arg saved

private def decisionIf {α A F B X G Y D W : Type} {input : Stored α D W}
    {s : Stored α A X} {frame : Stored α F G} {t : Stored α B Y}
    {g : D → Prop} {d : DecidablePred g} {f k : D → Decision A F B}
    (guard : Read input (plain α Bool) (fun a => @decide (g a) (d a)))
    (yes : DecisionCode input s frame t f) (no : DecisionCode input s frame t k) :
    DecisionCode input s frame t (fun a => @ite (Decision A F B) (g a) (d a) (f a) (k a)) where
  run rows x := if guard.run rows x then yes.run rows x else no.run rows x
  ok := by
    intro rows x a wf h
    have eq : guard.run rows x = @decide (g a) (d a) := guard.ok wf h
    letI := d a
    by_cases b : g a
    · simpa [eq, b] using yes.ok wf h
    · simpa [eq, b] using no.ok wf h

private def decisionCond {α A F B X G Y D W : Type} {input : Stored α D W}
    {s : Stored α A X} {frame : Stored α F G} {t : Stored α B Y}
    {g : D → Bool} {f k : D → Decision A F B} (guard : Read input (plain α Bool) g)
    (yes : DecisionCode input s frame t f) (no : DecisionCode input s frame t k) :
    DecisionCode input s frame t (fun a => cond (g a) (f a) (k a)) where
  run := (DecisionCode.ite guard yes no).run
  ok := by
    intro rows x a wf h
    have ok := (DecisionCode.ite guard yes no).ok wf h
    cases he : g a <;> simpa [he] using ok

private def decisionMatch {α A F B X G Y D W : Type} {input : Stored α D W}
    {s : Stored α A X} {frame : Stored α F G} {t : Stored α B Y}
    {f : D → BinaryTree α} {n : D → Decision A F B}
    {g : D × (α × BinaryTree α × BinaryTree α) → Decision A F B}
    (scrutinee : Read input (tree α) f) (nilCase : DecisionCode input s frame t n)
    (nodeCase : DecisionCode
      (input.prod ((plain α α).prod ((tree α).prod (tree α)))) s frame t g)
    (source : D → BinaryTree α → Decision A F B)
    (hn : ∀ a, source a .nil = n a)
    (hg : ∀ a v l r, source a (.node v l r) = g (a, v, l, r)) :
    DecisionCode input s frame t (fun a => source a (f a)) where
  run := (DecisionCode.caseTree scrutinee nilCase nodeCase).run
  ok := by
    intro rows x a wf h
    have ok := (DecisionCode.caseTree scrutinee nilCase nodeCase).ok wf h
    cases he : f a <;> simpa only [he, hn, hg] using ok

private def decisionMatchAt {α A F B X G Y D W : Type} [Inhabited α] {input : Stored α D W}
    {s : Stored α A X} {frame : Stored α F G} {t : Stored α B Y}
    {f : D → BinaryTree α} {n : D → Decision A F B}
    {g : D × (α × BinaryTree α × BinaryTree α) → Decision A F B}
    (scrutinee : Read input (tree α) f) (nilCase : DecisionCode input s frame t n)
    (nodeCase : DecisionCode
      (input.prod ((plain α α).prod ((tree α).prod (tree α)))) s frame t g)
    (source : D → BinaryTree α → Decision A F B)
    (hn : ∀ a, source a .nil = n a)
    (hg : ∀ a v l r, source a (.node v l r) = g (a, v, l, r)) :
    DecisionCode input s frame t (fun a => source a (f a)) where
  run := (DecisionCode.caseAt scrutinee nilCase nodeCase).run
  ok := by
    intro rows x a wf h
    have ok := (DecisionCode.caseAt scrutinee nilCase nodeCase).ok wf h
    cases he : f a <;> simpa only [he, hn, hg] using ok

/-- Eliminate a choice before taking a constructor case. This keeps
recursive decisions in branch form even when a user writes a match
on the result of an auxiliary function. -/
private def decisionMapIf {α A F B X G Y D W C : Type} {input : Stored α D W}
    {s : Stored α A X} {frame : Stored α F G} {t : Stored α B Y}
    {g : D → Prop} {d : DecidablePred g} (f : D → C → Decision A F B)
    (l r : D → C)
    (guard : Read input (plain α Bool) (fun a => @decide (g a) (d a)))
    (yes : DecisionCode input s frame t (fun a => f a (l a)))
    (no : DecisionCode input s frame t (fun a => f a (r a))) :
    DecisionCode input s frame t (fun a => f a (@ite C (g a) (d a) (l a) (r a))) where
  run rows x := if guard.run rows x then yes.run rows x else no.run rows x
  ok := by
    intro rows x a wf h
    have eq : guard.run rows x = @decide (g a) (d a) := guard.ok wf h
    letI := d a
    by_cases b : g a
    · simpa [eq, b] using yes.ok wf h
    · simpa [eq, b] using no.ok wf h

private partial def compileDecision (α s frame t input x expr : Expr) : MetaM Expr := do
  let e ← expose expr
  let abstract (body : Expr) := mkLambdaFVars #[x] body
  if e.isAppOfArity ``Decision.done 4 then
    let result ← write input (← abstract e.appArg!)
    return ← mkAppM ``doneCode #[s,frame,result]
  if e.isAppOfArity ``Decision.next 5 then
    let arg ← read input (← abstract e.appFn!.appArg!)
    let saved ← read input (← abstract e.appArg!)
    return ← mkAppM ``nextCode #[t,arg,saved]
  if e.isAppOfArity ``ite 5 then
    let a := e.getAppArgs
    let guard ← mkAppOptM ``decide #[some a[1]!,some a[2]!]
    let g ← read input (← abstract guard)
    let yes ← compileDecision α s frame t input x a[3]!
    let no ← compileDecision α s frame t input x a[4]!
    return ← mkAppM ``decisionIf #[g,yes,no]
  if e.isAppOfArity ``cond 4 then
    let a := e.getAppArgs
    let guard ← read input (← abstract a[1]!)
    let yes ← compileDecision α s frame t input x a[2]!
    let no ← compileDecision α s frame t input x a[3]!
    return ← mkAppM ``decisionCond #[guard,yes,no]
  if let some (family, m) ← storedMatch? α x e then
    let scrut ← read input (← abstract m.scrutinee)
    let nilCase ← compileDecision α s frame t input x m.nilBody
    let nodeCase ← lambdaTelescope m.nodeFun fun xs body =>
      compileDecision α s frame t m.nodeRep xs[0]! body
    let args := #[scrut,nilCase,nodeCase,m.source,m.nilEq,m.nodeEq]
    if family == ``List then return ← mkAppM ``DecisionCode.listCase args
    if let .some _ ← trySynthInstance (← mkAppM ``Inhabited #[α]) then
      return ← mkAppM ``decisionMatchAt args
    return ← mkAppM ``decisionMatch args
  if let some c ← mapChoice? e then
    let a := c.scrutinee.getAppArgs
    let fn ← withLocalDeclD `choice a[0]! fun v => mkLambdaFVars #[x,v] (c.plug v)
    let guard ← mkAppOptM ``decide #[some a[1]!,some a[2]!]
    let g ← read input (← abstract guard)
    let yes ← compileDecision α s frame t input x (c.plug a[3]!)
    let no ← compileDecision α s frame t input x (c.plug a[4]!)
    return ← mkAppM ``decisionMapIf #[fn,← abstract a[3]!,← abstract a[4]!,g,yes,no]
  if let some unfolded ← unfoldMatcher? e then
    return ← compileDecision α s frame t input x unfolded
  if let some r ← reduceRecMatcher? e then
    if r != e then return ← compileDecision α s frame t input x r
  if let some r ← unfoldDefinition? e true then
    if r != e then return ← compileDecision α s frame t input x r
  throwError "cannot synthesize stored decision {e}"

private def checkedDecision {α A F B X G Y : Type} {s : Stored α A X}
    {frame : Stored α F G} {t : Stored α B Y} (step : A → Decision A F B)
    (code : DecisionCode s s frame t step) : DecisionCode s s frame t step :=
  code

private def checkedResume {α F B G Y : Type} {frame : Stored α F G} {t : Stored α B Y}
    (combine : F → B → B) (code : Write (frame.prod t) t (fun p => combine p.1 p.2)) :
    Write (frame.prod t) t (fun p => combine p.1 p.2) :=
  code

/-- Infer the canonical input, frame and output representations of a
mathematical decision and synthesize its verified physical interpreter. -/
def decision (α step : Expr) : MetaM Expr := do
  let step ← instantiateMVars step
  let type ← whnf (← inferType step)
  unless type.isForall do throwError "expected a decision function"
  let A := type.bindingDomain!
  withLocalDeclD `input A fun x => do
    let e := (mkApp step x).headBeta
    let resultType ← whnf (← inferType e)
    unless resultType.isAppOfArity ``Decision 3 do
      throwError "expected the function to return Decision, got {resultType}"
    let args := resultType.getAppArgs
    unless ← isDefEq args[0]! A do throwError "decision child must have the input type"
    let s ← representation α A
    let frame ← representation α args[1]!
    let t ← representation α args[2]!
    let result ← compileDecision α s frame t s x e
    let expected ← mkAppM ``DecisionCode #[s,s,frame,t,step]
    unless ← isDefEq (← inferType result) expected do
      throwError "stored decision mismatch: {← inferType result} expected {expected}"
    instantiateMVars (← mkAppM ``checkedDecision #[step,result])

/-- Interpret a curried resumption on the product of a stored frame and
stored child result. A pair of ordinary values has the same meaning
under a product or a plain representation. -/
def resume (α combine : Expr) : MetaM Expr := do
  let combine ← instantiateMVars combine
  let type ← whnf (← inferType combine)
  unless type.isForall do throwError "expected a curried resumption function"
  let F := type.bindingDomain!
  withLocalDeclD `frame F fun f => do
    let second ← whnf (← inferType (mkApp combine f))
    unless second.isForall do throwError "expected a second resumption argument"
    let B := second.bindingDomain!
    let frame ← representation α F
    let t ← representation α B
    let pairT ← mkAppM ``Prod #[F,B]
    let input ← mkAppM ``Engine.Stored.prod #[frame,t]
    let canonical ← representation α pairT
    withLocalDeclD `pair pairT fun p => do
      let left ← mkAppM ``Prod.fst #[p]
      let right ← mkAppM ``Prod.snd #[p]
      let body := mkApp2 combine left right
      unless ← isDefEq (← inferType body) B do
        throwError "resumption must return the child result type"
      let fn ← mkLambdaFVars #[p] body
      let result ← write canonical fn
      let result ← if ← isDefEq input canonical then pure result else do
        let pack ← mkAppM ``pairPlain
          #[← mkAppM ``Read.fst #[frame,t], ← mkAppM ``Read.snd #[frame,t]]
        mkAppM ``Write.comp #[← mkAppM ``Read.toWrite #[pack],result]
      let expected ← mkAppM ``Write #[input,t,fn]
      unless ← isDefEq (← inferType result) expected do
        throwError "stored resumption mismatch: {← inferType result} expected {expected}"
      instantiateMVars (← mkAppM ``checkedResume #[combine,result])

end MachineKit.Control.Quote.Stored
