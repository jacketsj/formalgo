import Engine.AccessTree
import MachineKit.Derive

/-! Reify the source transaction. Generated code can be used only after kernel
conversion checks the entire transaction against its proposed semantics. -/
namespace Engine.Access
open Lean Meta

private structure Names where
  n : Expr
  i : Expr
  x : Expr
  locals : Array Expr := #[]
  lookup : Name
  assign : Name

private def expose (e : Expr) (stop : List Name) : MetaM Expr := do
  let mut a := e
  for _ in [:32] do
    a := (← zetaReduce a.headBeta).consumeMData
    let some k := a.getAppFn.constName? | break
    if stop.contains k then break
    let some b ← unfoldDefinition? a true | break
    a := b
  return a

private partial def value (ns : Names) (t : Expr) : MetaM Expr := do
  let e ← expose t [``advance, ``OfNat.ofNat, ``HDiv.hDiv, ``HMod.hMod, ``HSub.hSub, ``Nat.div,
    ``Nat.mod, ``Nat.sub, ``Nat.pred, ``Nat.zero, ``Nat.succ, ``HAdd.hAdd, ``HMul.hMul]
  if e == ns.n then return mkConst ``Value.size
  if e == ns.i then return mkConst ``Value.index
  if e == ns.x then return mkConst ``Value.payload
  if let some j := ns.locals.idxOf? e then return mkApp (mkConst ``Value.localAt) (mkNatLit j)
  if ← isDefEq e (mkNatLit 0) then return mkConst ``Value.zero
  if ← isDefEq e (mkNatLit 1) then return mkConst ``Value.one
  if let some k ← getNatValue? e then return mkApp (mkConst ``Value.literal) (mkNatLit k)
  if e.isAppOf ``advance then
    return mkApp2 (mkConst ``Value.advanceByOne) (← value ns e.appFn!.appArg!) (← value ns e.appArg!)
  if e.isAppOf ``Nat.pred then return mkApp (mkConst ``Value.pred) (← value ns e.appArg!)
  if e.isAppOf ``HDiv.hDiv || e.isAppOf ``Nat.div || e.isAppOf ``HMod.hMod || e.isAppOf ``Nat.mod then
    let op := if e.isAppOf ``HDiv.hDiv || e.isAppOf ``Nat.div then ``Value.quotient else ``Value.rem
    return mkApp2 (mkConst op) (← value ns e.appFn!.appArg!) (← value ns e.appArg!)
  if e.isAppOf ``HSub.hSub || e.isAppOf ``Nat.sub then
    if ← isDefEq e.appArg! (mkNatLit 1) then
      return mkApp (mkConst ``Value.pred) (← value ns e.appFn!.appArg!)
  throwError "unsupported transaction value {t}"

private partial def tree (ns : Names) (t : Expr) : MetaM Expr := do
  let e ← expose t [``Bind.bind, ``Pure.pure, ``ite, ns.lookup, ns.assign, ``SeqRight.seqRight]
  if e.isAppOf ``Pure.pure then
    return mkApp (mkConst ``Tree.finish) (← value ns e.appArg!)
  if e.isAppOf ns.lookup then
    let last := mkApp (mkConst ``Value.localAt) (mkNatLit ns.locals.size)
    return mkApp2 (mkConst ``Tree.fetch) (← value ns e.appArg!) (mkApp (mkConst ``Tree.finish) last)
  if e.isAppOf ``ite then
    let args := e.getAppArgs
    let c ← expose args[1]! [``LT.lt, ``Nat.lt, ``Eq]
    let op ← if c.isAppOf ``LT.lt || c.isAppOf ``Nat.lt then pure ``Value.less
      else if c.isAppOf ``Eq then pure ``Value.equal
      else throwError "unsupported transaction condition {args[1]!}"
    let test := mkApp2 (mkConst op) (← value ns c.appFn!.appArg!) (← value ns c.appArg!)
    return mkApp3 (mkConst ``Tree.branch) test (← tree ns args[3]!) (← tree ns args[4]!)
  if e.isAppOf ``Bind.bind || e.isAppOf ``SeqRight.seqRight then
    let op ← expose e.appFn!.appArg! [ns.lookup, ns.assign]
    let k := e.appArg!
    if op.isAppOf ns.lookup then
      return ← withLocalDeclD `loaded (mkConst ``Nat) fun v => do
        let tail ← tree {ns with locals := ns.locals.push v} (mkApp k v)
        return mkApp2 (mkConst ``Tree.fetch) (← value ns op.appArg!) tail
    if op.isAppOf ns.assign then
      return mkApp3 (mkConst ``Tree.put) (← value ns op.appFn!.appArg!) (← value ns op.appArg!)
        (← tree ns (mkApp k (mkConst ``Unit.unit)))
    throwError "unsupported transaction action {e.appFn!.appArg!}"
  throwError "unsupported transaction {t}"

def quoteWith (lookup assign denote : Name) (f : Expr) : MetaM Expr := do
  let nat := mkConst ``Nat
  let candidate ← withLocalDeclD `capacity nat fun n =>
    withLocalDeclD `key nat fun i =>
      withLocalDeclD `payload nat fun x =>
        tree {n, i, x, lookup, assign} (mkApp3 f n i x)
  unless ← isDefEq (mkApp (mkConst denote) candidate) f do
    throwError "could not validate the proposed implementation of {f}"
  return candidate

def quoteRequest := quoteWith ``read ``write ``Tree.request

end Engine.Access
