import Engine.NativeRealControllerQuote

/-! Allocate the controller's scalar registers and build verified native
actions. Two state coordinates, two simultaneous-update temporaries and
one protected iteration counter precede the original scalar parameters.
Only the selected source row fields are projected into the shared table. -/

namespace Engine.NativeReal.ControllerQuote
open Lean Meta Formalgo

def staticBase : Nat := 5

def Tree.scratch : Tree → Nat
  | .lit _ | .acc | .pair _ | .temporary _ | .param _ | .row _ => 0
  | .app _ a b => 2 + max a.scratch b.scratch

private def PlanTrees.scratch (t : PlanTrees) : Nat :=
  2 + ([t.firstSeed, t.firstFold, t.firstThreshold, t.early, t.initLeft, t.initRight,
    t.loopSeed, t.loopFold, t.loopThreshold, t.yesLeft, t.yesRight, t.noLeft, t.noRight].map
      Tree.scratch).foldl max 0

def makeLayout (trees : PlanTrees) (fields : Fields) : MetaM E :=
  mkAppM ``FoldLayout.mk #[mkNatLit fields.rows.size,
    mkNatLit (staticBase + fields.params.size), mkNatLit trees.scratch]

private def slot (i : Nat) : MetaM E := mkAppM ``NativeReal.Expr.slot #[mkNatLit i]

def Tree.lower (params : Nat) (t : Tree) : MetaM E := do
  match t with
  | .lit v => mkAppM ``NativeReal.Expr.lit #[v]
  | .acc => slot 0
  | .pair right => slot (if right then 2 else 1)
  | .temporary right => slot (if right then 4 else 3)
  | .param i => slot (1 + staticBase + i)
  | .row i => slot (1 + params + i)
  | .app op a b => mkAppM ``NativeReal.Expr.app #[mkConst op, ← a.lower params, ← b.lower params]

def realZero : MetaM E :=
  mkAppOptM ``OfNat.ofNat #[some (mkConst ``Real), some (mkNatLit 0), none]

def realNat (n : E) : MetaM E :=
  mkAppOptM ``Nat.cast #[some (mkConst ``Real), none, some n]

def makeView (source : E) (s : Shape) (fields : Fields) : MetaM E := do
  let width := mkNatLit fields.rows.size
  let params := mkNatLit (staticBase + fields.params.size)
  let zero ← realZero
  let rows ← withLocalDeclD `index s.outer.fold.indexType fun i => do
    withLocalDeclD `column (mkApp (mkConst ``Fin) width) fun j => do
      let values ← mkListLit (mkConst ``Real) (fields.rows.toList.map fun row => mkApp row i)
      let v ← mkAppM ``List.getD #[values, ← mkAppM ``Fin.val #[j], zero]
      mkLambdaFVars #[i, j] v
  let parameters ← withLocalDeclD `parameter (mkApp (mkConst ``Fin) params) fun j => do
    let input ← realNat s.count
    let values ← mkListLit (mkConst ``Real)
      ([zero, zero, zero, zero, input] ++ fields.params.toList)
    let v ← mkAppM ``List.getD #[values, ← mkAppM ``Fin.val #[j], zero]
    mkLambdaFVars #[j] v
  let retained ← mkListLit (mkConst ``Real) []
  let input ← mkAppOptM ``IndexedInput.mk
    #[some width, some params, some s.outer.fold.n, some rows, some s.outer.fold.order,
      some parameters, some zero, some retained]
  mkLambdaFVars #[source] input

structure Allocation where
  layout : E
  params : Nat

def Allocation.finite (a : Allocation) (i : Nat) : MetaM E := do
  let ty := mkNatLit a.params
  let v := mkNatLit i
  let h ← mkDecideProof (← mkAppM ``LT.lt #[v, ty])
  mkAppOptM ``Fin.mk #[some ty, some v, some h]

def Allocation.checked (a : Allocation) (t : Tree) (scan : Bool) : MetaM E := do
  let expr ← t.lower a.params
  let limit ← if scan then mkAppM ``FoldLayout.args #[a.layout] else pure (mkNatLit (1 + a.params))
  let reads ← mkAppM ``NativeReal.Expr.maxRead #[expr]
  let scratch ← mkAppM ``NativeReal.Expr.scratchWords #[expr]
  let allocated ← mkAppM ``FoldLayout.scratchWords #[a.layout]
  let hr ← mkDecideProof (← mkAppM ``LE.le #[reads, limit])
  let hs ← mkDecideProof (← mkAppM ``LE.le #[scratch, allocated])
  mkAppOptM ``CheckedExpr.mk #[some a.layout, some limit, some expr, some hr, some hs]

/-- Along with the action, retain a proof producer for any register which
the action leaves unchanged. Countdown and static input registers are
protected by this compositional proof. -/
structure CompiledAction where
  term : E
  preserves : Nat → MetaM E

private def compileAcc (a : Allocation) (t : Tree) : MetaM CompiledAction := do
  let e ← a.checked t false
  let term ← mkAppM ``Action.acc #[e]
  return ⟨term, fun i => do
    mkAppOptM ``Action.preserves_acc #[some a.layout, some (← a.finite i), some e]⟩

private def compileParam (a : Allocation) (j : Nat) (t : Tree) : MetaM CompiledAction := do
  let e ← a.checked t false
  let k ← a.finite j
  let term ← mkAppOptM ``Action.param #[some a.layout, some k, some e]
  return ⟨term, fun i => do
    let v ← a.finite i
    let h ← mkDecideProof (← mkAppM ``Ne #[v, k])
    mkAppOptM ``Action.preserves_param #[some a.layout, some v, some k, some h, some e]⟩

private def compileScan (a : Allocation) (t : Tree) : MetaM CompiledAction := do
  let e ← a.checked t true
  let term ← mkAppM ``Action.scan #[e]
  return ⟨term, fun i => do
    mkAppOptM ``Action.preserves_scan #[some a.layout, some (← a.finite i), some e]⟩

private def CompiledAction.thenDo (a b : CompiledAction) : MetaM CompiledAction := do
  let term ← mkAppM ``Action.thenDo #[a.term, b.term]
  return ⟨term, fun i => do
    mkAppM ``Action.Preserves.thenDo #[← a.preserves i, ← b.preserves i]⟩

private def CompiledAction.choose (test : E) (yes no : CompiledAction) :
    MetaM CompiledAction := do
  let term ← mkAppM ``Action.choose #[test, yes.term, no.term]
  return ⟨term, fun i => do
    mkAppM ``Action.Preserves.choose #[test, ← yes.preserves i, ← no.preserves i]⟩

/-- Evaluate both new pair coordinates before replacing either old one. -/
private def updatePair (a : Allocation) (left right : Tree) : MetaM CompiledAction := do
  let l ← compileParam a 2 left
  let r ← compileParam a 3 right
  -- Temporary reads are reserved for the copy phase, never for source expressions.
  let l' ← compileParam a 0 (.temporary false)
  let r' ← compileParam a 1 (.temporary true)
  (← l.thenDo r).thenDo (← l'.thenDo r')

structure CompiledPlan where
  allocation : Allocation
  view : E
  pre : CompiledAction
  test : E
  init : CompiledAction
  bodyPre : CompiledAction
  bodyTest : E
  positive : CompiledAction
  negative : CompiledAction
  body : CompiledAction
  after : CompiledAction
  early : CompiledAction
  counter : E
  protect : E
  action : E

def compilePlan (source : E) (s : Shape) (trees : PlanTrees) (fields : Fields) :
    MetaM CompiledPlan := do
  let layout ← makeLayout trees fields
  let a : Allocation := ⟨layout, staticBase + fields.params.size⟩
  let view ← makeView source s fields
  let pre ← (← compileAcc a trees.firstSeed).thenDo (← compileScan a trees.firstFold)
  let test ← a.checked (.app ``RealRAM.Operation.less trees.firstThreshold .acc) false
  let init ← (← compileParam a 0 trees.initLeft).thenDo (← compileParam a 1 trees.initRight)
  let bodyPre ← (← compileAcc a trees.loopSeed).thenDo (← compileScan a trees.loopFold)
  let bodyTest ← a.checked (.app ``RealRAM.Operation.less trees.loopThreshold .acc) false
  let positive ← updatePair a trees.noLeft trees.noRight
  let negative ← updatePair a trees.yesLeft trees.yesRight
  let body ← bodyPre.thenDo (← CompiledAction.choose bodyTest positive negative)
  let after ← compileAcc a (.pair s.projectRight)
  let early ← compileAcc a trees.early
  let counter ← a.finite 4
  let protect ← body.preserves 4
  let action ← mkAppM ``Action.conditionalIteration
    #[pre.term, test, init.term, body.term, after.term, early.term, counter, protect]
  return ⟨a, view, pre, test, init, bodyPre, bodyTest, positive, negative,
    body, after, early, counter, protect, action⟩

end Engine.NativeReal.ControllerQuote
