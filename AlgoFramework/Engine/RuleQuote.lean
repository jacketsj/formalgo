import Engine.RuleSound
import Lean.Elab.Tactic.Meta

/-! Compile pure snapshot equations. Compute every address and right hand side
before issuing writes, sharing identical reads, including indirect reads.
Validate the generated code by conversion or a checked case split. -/
namespace Engine.RuleQuote
open Lean Meta Access

private def expose (e : Expr) (stop : List Name) : MetaM Expr := do
  let mut a := e
  for _ in [:48] do
    a := (← zetaReduce a.headBeta).consumeMData
    if a.isProj then
      let some b ← reduceProj? a | break
      a := b
      continue
    let some k := a.getAppFn.constName? | break
    if stop.contains k then break
    let some b ← unfoldDefinition? a true | break
    a := b
  return a

private structure Args where
  i : Expr
  x : Expr
  s : Expr

-- The entries are pairs of a source key and its implementation.
private abbrev Fetches := Array (Expr × Expr)
private abbrev Emit := StateT Fetches MetaM

private partial def scalar (a : Args) (v : Expr) : Emit Expr := do
  let e ← expose v [``Cells.get, ``Cells.size, ``OfNat.ofNat, ``Nat.zero, ``Nat.succ,
    ``advance, ``HDiv.hDiv, ``HMod.hMod, ``HSub.hSub, ``HAdd.hAdd, ``HMul.hMul,
    ``Nat.div, ``Nat.mod, ``Nat.sub, ``Nat.pred, ``ite]
  if e == a.i then return mkConst ``Value.index
  if e == a.x then return mkConst ``Value.payload
  if e.isAppOfArity ``Cells.size 1 then
    if ← isDefEq e.appArg! a.s then return mkConst ``Value.size
  if e.isAppOf ``Cells.get then
    unless ← isDefEq e.appFn!.appArg! a.s do
      throwError "read {v} uses an updated map. Use the input snapshot for simultaneous updates"
    let key := e.appArg!
    if let some j := (← get).findIdx? (fun p => p.1 == key) then
      return mkApp (mkConst ``Value.localAt) (mkNatLit j)
    let k ← scalar a key
    let j := (← get).size
    modify (·.push (key,k))
    return mkApp (mkConst ``Value.localAt) (mkNatLit j)
  if let some k ← getNatValue? e then return mkApp (mkConst ``Value.literal) (mkNatLit k)
  if !e.hasFVar then
    if let some k ← getNatValue? (← whnf e) then return mkApp (mkConst ``Value.literal) (mkNatLit k)
  if e.isAppOf ``Nat.pred then return mkApp (mkConst ``Value.pred) (← scalar a e.appArg!)
  if e.isAppOf ``HSub.hSub || e.isAppOf ``Nat.sub then
    if let some n ← getNatValue? (← whnf e.appArg!) then
      if n ≤ 64 then
        let mut y ← scalar a e.appFn!.appArg!
        for _ in [:n] do y := mkApp (mkConst ``Value.pred) y
        return y
  for (head, op) in [(``advance, ``Value.advanceByOne), (``HDiv.hDiv, ``Value.quotient),
      (``Nat.div, ``Value.quotient), (``HMod.hMod, ``Value.rem), (``Nat.mod, ``Value.rem)] do
    if e.isAppOf head then
      return mkApp2 (mkConst op) (← scalar a e.appFn!.appArg!) (← scalar a e.appArg!)
  throwError "cannot compile {v}. Expected an input, size, lookup, numeral, predecessor, division, remainder or bounded increment (Engine.Access.advance limit value)"

private partial def edits (a : Args) (s tail : Expr) : Emit Expr := do
  let e ← expose s [``Cells.set]
  if e == a.s then return tail
  unless e.isAppOf ``Cells.set do throwError "expected the input map or a chain of .set updates, got {s}"
  let key ← scalar a e.appFn!.appArg!
  let val ← scalar a e.appArg!
  edits a e.appFn!.appFn!.appArg! (mkApp3 (mkConst ``Tree.put) key val tail)

private def wrap (before : Nat) (block : Emit Expr) : Emit Expr := do
  let t ← block
  return ((← get).extract before).foldr (fun p r => mkApp2 (mkConst ``Tree.fetch) p.2 r) t

private partial def decision (e : Expr) : Option Expr := do
  let test ← e.find? (fun sub => sub.isAppOfArity ``ite 5 && !sub.hasLooseBVars)
  -- The condition may itself read the result of a conditional expression.
  return (decision test.getAppArgs[1]!).getD test

private partial def block (a : Args) (body : Expr) : Emit Expr := do
  let e ← expose body [``ite, ``Prod.mk]
  wrap (← get).size do
    if let some branch := decision e then
      let args := branch.getAppArgs
      let cond ← expose args[1]! [``LT.lt, ``Nat.lt, ``Eq, ``Ne, ``LE.le, ``Nat.le, ``Not]
      let neg := cond.isAppOf ``Not
      let c := if neg then cond.appArg! else cond
      let le := c.isAppOf ``LE.le || c.isAppOf ``Nat.le
      let flip := neg != (le || c.isAppOf ``Ne)
      let op ← if c.isAppOf ``LT.lt || c.isAppOf ``Nat.lt || le then pure ``Value.less
        else if c.isAppOf ``Eq || c.isAppOf ``Ne then pure ``Value.equal
        else throwError "unsupported test {args[1]!}. Use nested ifs with =, ≠, <, ≤, >, ≥"
      let l ← scalar a c.appFn!.appArg!
      let r ← scalar a c.appArg!
      let test := if le then mkApp2 (mkConst op) r l else mkApp2 (mkConst op) l r
      let refs ← get
      let arm := fun k => block a (e.replace fun sub => if sub == branch then some args[k]! else none)
      let yes ← arm 3
      set refs
      let no ← arm 4
      set refs
      return if flip then mkApp3 (mkConst ``Tree.branch) test no yes
        else mkApp3 (mkConst ``Tree.branch) test yes no
    unless e.isAppOf ``Prod.mk do throwError "expected a pair of an answer and a map, got {e}"
    let y ← scalar a e.appFn!.appArg!
    edits a e.appArg! (mkApp (mkConst ``Tree.finish) y)

private def validate (left right : Expr) : MetaM Expr := do
  if ← isDefEq left right then return ← mkEqRefl right
  let g ← mkFreshExprSyntheticOpaqueMVar (← mkEq left right)
  let tac ← `(tactic| (
    funext
    simp only [interpret, evalTree, choose, Value.eval, List.nil_append, List.cons_append,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    try simp only [Nat.zero_add, Nat.add_zero, Nat.sub_sub, Nat.reduceAdd]
    repeat' first | rfl | omega | split
    done))
  let ([], _) ← Elab.runTactic g.mvarId! tac {errToSorry := false} | throwError "could not validate snapshot equation"
  let proof ← instantiateMVars g
  if proof.hasSorry || proof.hasMVar then throwError "incomplete snapshot proof"
  return proof

-- Keep arithmetic atoms identical in the reified comparisons and their
-- mathematical counterparts, even for named binary combiners.
private theorem modNotation (a b : Nat) : Nat.mod a b = a % b := rfl
private theorem divNotation (a b : Nat) : Nat.div a b = a / b := rfl
private theorem subNotation (a b : Nat) : Nat.sub a b = a - b := rfl

-- Use checked equalities to translate derived operations before allocating reads.
private def normalize (rhs : Expr) : MetaM Simp.Result := do
  let mut thms : SimpTheorems := {}
  for name in [``modNotation, ``divNotation, ``subNotation, ``Cells.get_set, ``Cells.size_set, ``Nat.min_def, ``Nat.max_def,
      ``ite_and, ``ite_or, ``ite_not, ``if_pos, ``if_neg, ``eq_self] do
    thms ← thms.addConst name
  let ctx ← Simp.mkContext (simpTheorems := #[thms])
    (congrTheorems := (← getSimpCongrTheorems))
  return (← simp rhs ctx).1

def reflect (f : Expr) (sweep : Bool) : MetaM (Expr × Expr) := do
  withLocalDeclD `i (mkConst ``Nat) fun i =>
    withLocalDeclD `x (mkConst ``Nat) fun x =>
      withLocalDeclD `s (mkConst ``Cells) fun s => do
        let src := if sweep then mkApp2 f i s else mkApp3 f i x s
        let body ← expose src [``ite, ``Prod.mk]
        let vars := if sweep then #[i,s] else #[i,x,s]
        let reduced ← normalize (← mkLambdaFVars vars body)
        let (t, _) ← (block ⟨i,x,s⟩ (reduced.expr.beta vars)).run #[]
        let lhs ← mkLambdaFVars vars (mkApp4 (mkConst ``interpret) t i (if sweep then mkNatLit 0 else x) s)
        let eq ← validate lhs reduced.expr
        let proof ← match reduced.proof? with
          | some h => mkEqTrans eq (← mkEqSymm h)
          | none => pure eq
        return (t,proof)

end Engine.RuleQuote
