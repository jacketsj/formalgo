import Engine.NativeRealFoldView
import Engine.MethodFunctionCompiler

/-! Recognize a closed dependent-index right fold, select the scalar
registers, and construct the native real scalar expression. The view
contains only direct field projections, one lookup in a selected family,
and closed constants for the seed. Arithmetic depending on an input
cannot be hidden in the encoding. -/

namespace Engine.NativeReal.Quote
open Lean Meta Formalgo

private partial def fieldPath (source term : Lean.Expr) : MetaM Bool := do
  let term := term.consumeMData
  if term == source then return true
  if let .proj _ _ base := term then return ← fieldPath source base
  let some name := term.getAppFn.constName? | return false
  let some info := (← getEnv).getProjectionFnInfo? name | return false
  if term.getAppNumArgs != info.numParams + 1 then return false
  fieldPath source term.appArg!

private inductive Tree where
  | literal (v : Lean.Expr)
  | accumulator
  | param (i : Nat)
  | row (i : Nat)
  | binary (op : Name) (a b : Tree)

private structure Selection where
  params : Array Lean.Expr := #[]
  rows : Array Lean.Expr := #[]

private def select (v : Lean.Expr) (rows : Bool) : StateT Selection MetaM Nat := do
  let s ← get
  let a := if rows then s.rows else s.params
  if let some i := a.idxOf? v then return i
  set (if rows then { s with rows := a.push v } else { s with params := a.push v })
  return a.size

private def op? (name : Name) : Option Name :=
  if name == ``HAdd.hAdd then some ``RealRAM.Operation.add
  else if name == ``HSub.hSub then some ``RealRAM.Operation.sub
  else if name == ``HMul.hMul then some ``RealRAM.Operation.mul
  else if name == ``HDiv.hDiv then some ``RealRAM.Operation.div
  else none

private partial def parse (source index acc term : Lean.Expr) : StateT Selection MetaM Tree := do
  let term := (← zetaReduce term.headBeta).consumeMData
  unless ← isDefEq (← inferType term) (mkConst ``Real) do
    throwError "native real expression expects real operands, found {term}"
  if term == acc then return .accumulator
  -- A constant lives in the program itself; there is no input-dependent
  -- service evaluation in its encoding.
  if !term.hasFVar then return .literal term
  if let some name := term.getAppFn.constName? then
    if let some op := op? name then
      let a ← parse source index acc term.appFn!.appArg!
      let b ← parse source index acc term.appArg!
      return .binary op a b
  if term.isApp && term.appArg! == index && (← fieldPath source term.appFn!) then
    return .row (← select term true)
  if ← fieldPath source term then return .param (← select term false)
  let reduced ← MachineKit.Control.Quote.expose term
    [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv]
  if reduced != term then return ← parse source index acc reduced
  throwError "native real fold cannot lower the input-dependent scalar operation {term}"

private partial def Tree.lower (params : Nat) (tree : Tree) : MetaM Lean.Expr := do
  match tree with
  | .literal v => mkAppM ``NativeReal.Expr.lit #[v]
  | .accumulator => mkAppM ``NativeReal.Expr.slot #[mkNatLit 0]
  | .param i => mkAppM ``NativeReal.Expr.slot #[mkNatLit (1 + i)]
  | .row i => mkAppM ``NativeReal.Expr.slot #[mkNatLit (1 + params + i)]
  | .binary op a b =>
    mkAppM ``NativeReal.Expr.app #[mkConst op, ← a.lower params, ← b.lower params]

private def fieldList (x : Array Lean.Expr) : MetaM Lean.Expr := mkListLit (mkConst ``Real) x.toList

/-- A row is formed by selecting scalar coordinate fields at the source
index. Its width and the parameter count are fixed by the expression tree. -/
private def viewFunction (source index n order seed : Lean.Expr) (selection : Selection) :
    MetaM Lean.Expr := do
  let width := mkNatLit selection.rows.size
  let params := mkNatLit selection.params.size
  let zero ← mkAppOptM ``OfNat.ofNat #[some (mkConst ``Real), some (mkNatLit 0), none]
  let rows ← withLocalDeclD `column (mkApp (mkConst ``Fin) width) fun j => do
    let values ← fieldList selection.rows
    let value ← mkAppM ``List.getD #[values, ← mkAppM ``Fin.val #[j], zero]
    mkLambdaFVars #[index, j] value
  let parameters ← withLocalDeclD `parameter (mkApp (mkConst ``Fin) params) fun j => do
    let values ← fieldList selection.params
    let value ← mkAppM ``List.getD #[values, ← mkAppM ``Fin.val #[j], zero]
    mkLambdaFVars #[j] value
  let retained ← mkListLit (mkConst ``Real) []
  let input ← mkAppOptM ``IndexedInput.mk
    #[some width, some params, some n, some rows, some order, some parameters, some seed,
      some retained]
  mkLambdaFVars #[source] input

structure Quoted where
  layout : Lean.Expr
  expression : Lean.Expr
  view : Lean.Expr
  agreement : Lean.Expr

/-- Check the pointwise equality of the original closed fold and its
scalar expression evaluated on the selected input view. -/
def quote (f : Lean.Expr) : MetaM Quoted := do
  let ty ← whnf (← inferType f)
  unless ty.isForall do throwError "expected a function"
  withLocalDeclD `source ty.bindingDomain! fun x => do
    let body ← MachineKit.Control.Quote.expose (mkApp f x) [``List.foldr]
    unless body.isAppOfArity ``List.foldr 5 do
      throwError "native real backend expects a right fold, found {body}"
    let args := body.getAppArgs
    let indexType ← whnf args[0]!
    unless indexType.isAppOfArity ``Fin 1 do
      throwError "native real backend expects a finite index family"
    let n := indexType.appArg!
    let seed := args[3]!
    let order := args[4]!
    unless !n.hasFVar || (← fieldPath x n) do
      throwError "native real backend expects a declared natural dimension {n}"
    unless ← fieldPath x order do
      throwError "native real backend expects an input index list"
    unless !seed.hasFVar || (← fieldPath x seed) do
      throwError "native real backend expects a scalar field or constant seed"
    let (layout, expression, view) ← withLocalDeclD `entry indexType fun a => do
      withLocalDeclD `accumulator (mkConst ``Real) fun s => do
        let raw := (mkApp2 args[2]! a s).headBeta
        let (tree, selection) ← (parse x a s raw).run {}
        let e ← tree.lower selection.params.size
        let l ← mkAppM ``FoldLayout.forExpr
          #[mkNatLit selection.rows.size, mkNatLit selection.params.size, e]
        let view ← viewFunction x a n order seed selection
        return (l, e, view)
    let lhs ← mkAppM ``FoldLayout.evaluate #[layout,expression,mkApp view x]
    unless ← withTransparency .all (isDefEq lhs (mkApp f x)) do
      throwError "native real view equality failed\n{lhs}\n{mkApp f x}"
    let proof ← mkLambdaFVars #[x] (← mkEqRefl (mkApp f x))
    return ⟨layout, expression, view, proof⟩

end Engine.NativeReal.Quote
