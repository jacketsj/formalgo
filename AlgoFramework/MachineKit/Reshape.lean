import Engine.Scope
import MachineKit.Rearrange
import MachineKit.QuoteAction

/-! Compile a mathematical rearrangement of fields by changing how the
caller observes them. Inside a straight-line region blocks stay in their
original positions. At a join the compiler can drop private blocks or
reorder the remaining references, preserving the entire observation. -/

namespace MachineKit.Control.Quote.Storage
open Lean Meta Engine

private structure Leaf where
  type : Expr
  value : Expr
  deriving Inhabited

private def Leaf.block (f : Leaf) := f.type.isAppOf ``List

/-- Product nesting is irrelevant at this boundary. Array entries can
themselves be records, so a list always occupies a single leaf. -/
private partial def leaves (A t : Expr) : MetaM (Array Leaf) := do
  if A.isAppOf ``Prod then
    -- Project an exposed pair once. Walking the whole action for every
    -- individual leaf repeats all the work hidden in unrelated fields.
    let p ← whnf t
    let (a,b) ← if p.isAppOfArity ``Prod.mk 4 then
        pure (p.appFn!.appArg!,p.appArg!)
      else do pure (← mkAppM ``Prod.fst #[t],← mkAppM ``Prod.snd #[t])
    let l ← leaves A.appFn!.appArg! a
    let r ← leaves A.appArg! b
    return l ++ r
  return #[⟨A, ← expose t primitives⟩]

private partial def fill (A : Expr) (fields : Array Expr) (i : Nat := 0) :
    MetaM (Expr × Nat) := do
  if A.isAppOf ``Prod then
    let (l,j) ← fill A.appFn!.appArg! fields i
    let (r,k) ← fill A.appArg! fields j
    return (← mkAppM ``Prod.mk #[l,r], k)
  let some e := fields[i]? | throwError "missing a field of type {A}"
  return (e,i+1)

-- Keep projection depth logarithmic in the number of live fields.
-- Only the left-to-right order of physical arrays is observable.
private partial def tuple (fields : Array Expr) : MetaM Expr := do
  if fields.isEmpty then throwError "empty representation"
  if fields.size == 1 then return fields[0]!
  let cut := fields.size / 2
  mkAppM ``Prod.mk #[← tuple (fields.extract 0 cut), ← tuple (fields.extract cut fields.size)]

private partial def owner (term : Expr) : MetaM Expr := do
  let e ← expose term primitives
  if e.isAppOfArity ``List.set 4 then return ← owner e.appFn!.appFn!.appArg!
  if e.isAppOfArity ``ite 5 then
    let a ← owner e.appFn!.appArg!
    if ← isDefEq a (← owner e.appArg!) then return a
  return e

private def locate? (xs : Array Leaf) (v : Expr) : MetaM (Option Nat) := do
  for f in xs, i in [:xs.size] do
    if ← isDefEq f.value v then return some i
  return none

private def projection (read view f g : Expr) : MetaM Expr := do
  let X := (← whnf (← inferType read)).bindingDomain!
  let eq ← withLocalDeclD `x X fun x => do
    let visible := mkApp f (mkApp read x)
    unless ← isDefEq (mkApp view (mkApp g x)) visible do
      throwError "the proposed field order would change the returned value {visible}"
    mkLambdaFVars #[x] (← mkEqRefl visible)
  mkAppM ``Kernel.Projection.action #[read,view,f,g,eq]

/-- Preserve blocks in input order, then assign the local scalar fields.
The visible observer reconstructs the requested product. The verification
condition compares the two mathematical functions pointwise. -/
def action (read f : Expr) : MetaM Expr := do
  let X ← shape (← whnf (← inferType read)).bindingDomain!
  let B ← shape (← whnf (← inferType f)).bindingBody!
  withLocalDeclD `x X fun x => do
    let value := mkApp f (mkApp read x)
    let arrays := (← leaves X x).filter Leaf.block
    let output ← leaves B value
    let mut physical := arrays.map Leaf.value
    let mut claimed := #[]
    let mut order := #[]
    for field in output do
      if field.block then
        let origin ← owner field.value
        let some i ← locate? arrays origin |
          throwError "the value {origin} needs an allocation or a traversal"
        if claimed.contains i then
          unless ← isDefEq physical[i]! field.value do
            throwError "this action needs two distinct versions of {origin}"
        physical := physical.set! i field.value
        claimed := claimed.push i
        order := order.push i
      else
        order := order.push physical.size
        physical := physical.push field.value
    if claimed == Array.range arrays.size then
      let ident ← mkAppOptM ``id #[some B]
      return ← projection read ident f (← mkLambdaFVars #[x] value)
    let packed ← tuple physical
    let Y ← shape (← inferType packed)
    withLocalDeclD `y Y fun y => do
      let fields ← leaves Y y
      let (visible,_) ← fill B (order.map fun i => fields[i]!.value)
      projection read (← mkLambdaFVars #[y] visible) f (← mkLambdaFVars #[x] packed)

/-- Extract the visible observer from a checked projection theorem. -/
def observer (h : Expr) : MetaM Expr := do
  let ty ← inferType h
  unless ty.isAppOf ``Kernel.Projection do throwError "expected a projection, found {ty}"
  return ty.appFn!.appFn!.appFn!.appArg!

/-- A loop edge or branch join must return to one fixed layout. Unused
scalars can be cleared. Blocks are retained even if the observer omits
them, and all visible outputs must still agree by conversion. -/
private def alignExact (h target : Expr) : MetaM Expr := do
  let view ← observer h
  if ← isDefEq view target then return h
  let Y ← shape (← whnf (← inferType view)).bindingDomain!
  let Z ← shape (← whnf (← inferType target)).bindingDomain!
  let B ← shape (← whnf (← inferType target)).bindingBody!
  withLocalDeclD `y Y fun y =>
  withLocalDeclD `z Z fun z => do
    let arrays := (← leaves Y y).filter Leaf.block
    let visible ← leaves B (mkApp view y)
    let desired ← leaves B (mkApp target z)
    let mut i := 0
    let mut values := #[]
    for field in ← leaves Z z do
      if field.block then
        let some slot := arrays[i]? | throwError "missing a retained block at a control join"
        values := values.push slot.value
        i := i+1
      else if let some n ← locate? desired field.value then
        values := values.push visible[n]!.value
      else
        values := values.push (← mkAppOptM ``Inhabited.default #[some field.type, none])
    unless i == arrays.size do
      throwError "a repeated body must release its temporary arrays before the next iteration"
    let (result,_) ← fill Z values
    unless ← isDefEq (mkApp target result) (mkApp view y) do
      throwError "the branches expose incompatible fields at the control join"
    let f ← mkLambdaFVars #[y] result
    let eq ← mkLambdaFVars #[y] (← mkEqRefl (mkApp view y))
    mkAppM ``Kernel.Projection.align #[h,target,f,eq]

/-- Rejoin a caller with exactly its original live blocks. Any additional
blocks at the end of the arena belong to this invocation. Retaining the
requested observer through the split is checked by the projection law. -/
private def alignFixed (h target : Expr) : MetaM Expr := do
  let view ← observer h
  if ← isDefEq view target then return h
  let Y ← shape (← whnf (← inferType view)).bindingDomain!
  let Z ← shape (← whnf (← inferType target)).bindingDomain!
  let extra ← withLocalDeclD `y Y fun y =>
    withLocalDeclD `z Z fun z => do
      let arrays := (← leaves Y y).filter Leaf.block
      let kept := ((← leaves Z z).filter Leaf.block).size
      if kept >= arrays.size then return none
      let tail ← tuple ((arrays.extract kept arrays.size).map Leaf.value)
      return some (← inferType tail)
  let some tail := extra | return ← alignExact h target
  let extended ← withLocalDeclD `z (mkApp2 (mkConst ``Prod [0,0]) Z tail) fun z => do
    mkLambdaFVars #[z] (mkApp target (← mkAppM ``Prod.fst #[z]))
  let packed ← alignExact h extended
  mkAppM ``Kernel.Projection.scope #[target, packed]

-- If a branch installs a newly built array, the old slot may no
-- longer denote the public result. Assign each visible block first,
-- then fill private slots with unused blocks of the requested type.
-- A repeated view of a block must still agree at every occurrence.
private partial def alignHandlesAt (h target : Expr) (allowEmpty := false) : MetaM Expr := do
  let view ← observer h
  let Y ← shape (← whnf (← inferType view)).bindingDomain!
  let Z ← shape (← whnf (← inferType target)).bindingDomain!
  let B ← shape (← whnf (← inferType target)).bindingBody!
  withLocalDeclD `y Y fun y =>
  withLocalDeclD `z Z fun z => do
    let arrays := (← leaves Y y).filter Leaf.block
    let source ← leaves B (mkApp view y)
    let desired ← leaves B (mkApp target z)
    let slots ← leaves Z z
    let mut chosen : Array (Option Nat) := #[]
    let mut used : Array Nat := #[]
    for slot in slots do
      let i ← locate? desired slot.value
      chosen := chosen.push i
      if !slot.block then continue
      if let some j := i then
        let some index ← locate? arrays source[j]!.value |
          throwError "the visible array {source[j]!.value} needs a storage location"
        if used.contains index then
          throwError "two distinct live arrays would be aliased at a control join"
        used := used.push index
    let mut values := #[]
    let mut order := #[]
    let mut withEmpty := h
    for field in slots, i in chosen do
      if let some j := i then
        let value := source[j]!.value
        values := values.push value
        if field.block then
          let some index ← locate? arrays value | failure
          order := order.push index
      else if field.block then
        let mut found := false
        for a in arrays, k in [:arrays.size] do
          if !used.contains k && (← isDefEq field.type a.type) then
            order := order.push k
            values := values.push a.value
            used := used.push k
            found := true
            break
        unless found do
          unless allowEmpty do
            throwError "no free block of type {field.type} at this control join"
          withEmpty ← mkAppM ``emptySlot #[field.type.appArg!,withEmpty]
      else
        values := values.push (← mkAppOptM ``Inhabited.default #[some field.type, none])
    if withEmpty != h then
      return ← alignHandlesAt withEmpty target false
    let (result,_) ← fill Z values
    unless ← isDefEq (mkApp target result) (mkApp view y) do
      throwError "the control join would change a visible field"
    let f ← mkLambdaFVars #[y] result
    let eq ← mkLambdaFVars #[y] (← mkEqRefl (mkApp view y))
    let idx ← mkListLit (mkConst ``Nat) (order.toList.map mkNatLit)
    mkAppM ``alignHandles #[h,target,idx,f,eq]

/-- Keep a single slot for each distinct live array. A join may
forget private scratch from either side. If two visible arrays were
shared, both paths still have to justify that sharing pointwise. -/
def compact (view : Expr) : MetaM Expr := do
  let ty ← whnf (← inferType view)
  let Y ← shape ty.bindingDomain!
  let B ← shape ty.bindingBody!
  withLocalDeclD `y Y fun y => do
    let visible ← leaves B (mkApp view y)
    let mut output := #[]
    let mut indices := #[]
    for field in visible do
      if field.block then
        if let some i ← locate? output field.value then
          indices := indices.push i
          continue
      indices := indices.push output.size
      output := output.push field
    let Z ← shape (← inferType (← tuple (output.map Leaf.value)))
    withLocalDeclD `z Z fun z => do
      let slots ← leaves Z z
      let (value,_) ← fill B (indices.map fun i => slots[i]!.value)
      mkLambdaFVars #[z] value

/-- Prefer a fixed layout. A block that changes position can instead
be passed by its handle, with the same public observation. -/
def align (h target : Expr) (allowEmpty := true) : MetaM Expr := do
  if let some direct ← observing? (alignFixed h target) then return direct
  alignHandlesAt h target allowEmpty

end MachineKit.Control.Quote.Storage

namespace MachineKit.Control.Quote.Storage
open Lean Meta

/-- Standalone caller regions may retire original blocks as well
as private allocations. Use the checked handle relocation at their
external boundary, rather than restricting them to a fixed scope. -/
def alignMoving (h target : Expr) : MetaM Expr :=
  alignHandlesAt h target

end MachineKit.Control.Quote.Storage
