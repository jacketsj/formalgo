import Engine.Into
import Engine.Tabulate
import Engine.DeferredWrite
import Engine.RectanglePlan
import Engine.MatrixDomain
import MachineKit.QuoteValue

/-! A computation constructing a new sequence can use an independent
field, or read the old contents while computing a replacement. In both
cases reading the finished field must reproduce the original operation. -/
namespace MachineKit.Control.Quote.Destination
open Lean Meta Engine

private structure Slot where
  focus : Expr
  stored : Expr

private partial def slots (focus : Expr) : MetaM (Array Slot) := do
  let t ← whnf (← inferType focus).appArg!
  if t.isAppOf ``Prod then
    let left ← slots (← mkAppM ``Focus.fst #[focus])
    return left ++ (← slots (← mkAppM ``Focus.snd #[focus]))
  if t.isAppOf ``List then return #[⟨focus,t⟩]
  return #[]

/-- Expose aliases of whole-field producers without looking through
reads or traversals of the old values. Preserve retained subrecords. -/
partial def exposeFields (e : Expr) : MetaM Expr := do
  if e.isAppOfArity ``Prod.mk 4 then
    let left ← exposeFields e.appFn!.appArg!
    let right ← exposeFields e.appArg!
    return mkApp2 e.appFn!.appFn! left right
  let A ← whnf (← inferType e)
  if A.isAppOf ``Prod then
    let pair ← expose e [``Prod.mk, ``Nat.iterate, ``List.foldl]
    if pair.isAppOf ``Prod.mk then return ← exposeFields pair
    return e
  unless A.isAppOf ``List do return e
  let t ← expose e ([``List.map, ``List.reverse, ``List.range, ``List.replicate,
    ``List.cons, ``List.nil, ``List.append, ``IndexView.items,
    ``Rectangle.replace, ``Rectangle.tabulate, ``Rectangle.materialize] ++ primitives)
  if t.isAppOf ``Rectangle.replace || t.isAppOf ``Rectangle.tabulate ||
      t.isAppOf ``List.map || t.isAppOf ``List.reverse || t.isAppOf ``List.set then
    return t
  return e

private def producer? (e : Expr) : Bool :=
  !e.hasLooseBVars && (e.isAppOfArity ``List.reverse 2 || e.isAppOfArity ``List.map 4 ||
    e.isAppOfArity ``Rectangle.replace 4)

-- Preserve constant empty fields as resets of their old locations. This
-- distinction matters for state that is live across repeated requests.
private partial def fields (places : Array Slot) (x e : Expr) (n : Nat := 0) :
    MetaM (Expr × Nat × Option (Slot × Expr)) := do
  if e.isAppOf ``Prod.mk then
    let (l,k,a) ← fields places x e.appFn!.appArg! n
    let (r,j,b) ← fields places x e.appArg! k
    return (← mkAppM ``Prod.mk #[l,r], j, a.or b)
  let t ← whnf (← inferType e)
  -- A whole retained subrecord can itself contain several sequences.
  -- Advance the layout cursor even when there is no constructor to visit.
  if t.isAppOf ``Prod then
    let skipped ← slots (← mkAppM ``Focus.root #[t])
    return (e, n + skipped.size, none)
  unless t.isAppOf ``List do return (e,n,none)
  let some p := places[n]? | return (e,n+1,none)
  unless ← isDefEq p.stored t do return (e,n+1,none)
  if e.isAppOf ``List.nil then
    let old ← mkAppM ``Focus.get #[p.focus,x]
    return (← mkAppM ``Focus.clear #[old], n+1, none)
  return (e, n+1, (e.find? producer?).map (p, ·))

/-- Distinguish resetting a whole output field from creating a new
collection. This applies even when the branch has no traversal. -/
def reset? (x body : Expr) : MetaM (Option Expr) := do
  unless body.isAppOf ``Prod.mk && (body.find? (·.isAppOf ``List.nil)).isSome do return none
  let places ← slots (← mkAppM ``Focus.root #[← inferType x])
  if places.isEmpty then return none
  let (rest,n,_) ← fields places x body
  unless n == places.size && rest != body do return none
  return some (← mkLambdaFVars #[x] rest)

private def install {A B : Type} {change : A → A} (a : Algorithm change)
    (read : A → B) (f : A → B) (same : ∀ s, f s = read (change s)) : Algorithm f :=
  (a.map read).congr (fun s => (same s).symm)

/-- Each completed field may supply the state of another whole-field
transformation. Equality here checks that the selected order has
preserved every value observed by the original expression. -/
private def continueWith {A B : Type} {change : A → A} (a : Algorithm change)
    (read : A → B) (f : A → B) (same : ∀ s, f s = read (change s))
    (next : Algorithm read) : Algorithm f :=
  (a.thenDo next).congr (fun s => (same s).symm)

-- A rectangular traversal passes both indices to its cell procedure.
-- Its last three arguments describe the same traversal whether it
-- initializes a field or replaces one in the existing state.
private def rectanglePlan (x value : Expr) (head : Name) (args : Array Expr)
    (recurse : Expr → MetaM Expr) : MetaM Expr := do
  let dims := value.appFn!
  let cells ← #[dims.appFn!.appArg!, dims.appArg!, value.appArg!].mapM
    (fun e => mkLambdaFVars #[x] e)
  let outer ← mkAppM head (args ++ cells)
  let inner ← recurse (← whnf (← inferType outer)).bindingDomain!.appArg!
  return mkApp outer inner

-- Recognize a simultaneous update by its dimensions. In contrast to a
-- direct write, a new entry can use the entire previous state.
private def rebuild? (target : Slot) (value x : Expr)
    (recurse : Expr → MetaM Expr) : MetaM (Option Expr) := do
  if value.isAppOfArity ``Rectangle.replace 4 then
    return some (← rectanglePlan x value ``Focus.rebuildRectangle #[target.focus] recurse)
  unless value.isAppOfArity ``List.map 4 do return none
  let source ← expose value.appArg! [``List.range, ``List.map, ``List.reverse]
  unless source.isAppOfArity ``List.range 1 do return none
  let previous ← mkAppM ``Focus.get #[target.focus,x]
  unless ← isDefEq source.appArg! (← mkAppM ``List.length #[previous]) do return none
  let entry ← mkLambdaFVars #[x] value.appFn!.appArg!
  let plan ← mkAppM ``Focus.rebuild #[target.focus,entry]
  let ty ← whnf (← inferType plan)
  let inner ← recurse ty.bindingDomain!.appArg!
  return some (mkApp plan inner)

private def write (target : Slot) (value x : Expr) : MetaM Expr := do
  let rev := value.isAppOf ``List.reverse
  let mapped := if rev then value.appArg! else value
  let hasMap := mapped.isAppOf ``List.map
  let src := if hasMap then mapped.appArg! else mapped
  -- A materialized list and a read-only view have the same public
  -- meaning. Keep the latter's indexing operation through this pass.
  let items ← expose src [``IndexView.items, ``List.map, ``Option.getD]
  if hasMap && items.isAppOf ``IndexView.items then
    let view := items.appFn!.appArg!
    let source := items.appArg!
    let mapping := mapped.appFn!.appArg!
    let same := fun e => withLocalDeclD `replacement target.stored fun y => do
      mkLambdaFVars #[x,y] (← mkEqRefl e)
    let op := if rev then ``Focus.reverseMapViewInto else ``Focus.mapViewInto
    return ← mkAppM op #[target.focus,view,← mkLambdaFVars #[x] source,← same source,
      ← mkLambdaFVars #[x] mapping,← same mapping]
  let selector ← mkLambdaFVars #[x] src
  let stable ← withLocalDeclD `replacement target.stored fun y => do
    mkLambdaFVars #[x,y] (← mkEqRefl src)
  if !hasMap then return ← mkAppM ``Focus.reverseInto #[target.focus, selector, stable]
  let f := mapped.appFn!.appArg!
  if f.containsFVar x.fvarId! then
    let param ← mkLambdaFVars #[x] f
    let fixed ← withLocalDeclD `replacement target.stored fun y => do
      mkLambdaFVars #[x,y] (← mkEqRefl f)
    let plan := if rev then ``Focus.reverseMapWithInto else ``Focus.mapWithInto
    return ← mkAppM plan #[target.focus, selector, stable, param, fixed]
  let plan := if rev then ``Focus.reverseMapInto else ``Focus.mapInto
  mkAppM plan #[target.focus, selector, stable, f]

-- New result fields do not overwrite an old location. Evaluate one
-- whole initializer, carry the input along, and let the next stage
-- perform any further initializations. Never select a producer under
-- an arbitrary consumer or an iteration binder.
private partial def initializer? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  if e.isAppOfArity ``Prod.mk 4 then
    if let some r ← initializer? e.appFn!.appArg! then return some r
    return ← initializer? e.appArg!
  if e.isAppOfArity ``List.replicate 3 then return some (e,e.appFn!.appArg!)
  if e.isAppOfArity ``Rectangle.tabulate 4 then
    return some (e,← mkAppM ``Nat.mul #[e.appFn!.appFn!.appArg!,e.appFn!.appArg!])
  unless e.isAppOfArity ``List.map 4 do return none
  let source ← expose e.appArg! [``List.range, ``List.map, ``List.reverse]
  unless source.isAppOfArity ``List.range 1 do return none
  return some (e,source.appArg!)

-- A value may occur in multiple independent output positions. Sharing
-- its computation does not permit two mutable fields to alias each other.
private partial def fillOne (e value field : Expr) : Expr :=
  if e == value then field
  else if e.isAppOfArity ``Prod.mk 4 then
    let a := fillOne e.appFn!.appArg! value field
    let b := if a == e.appFn!.appArg! then fillOne e.appArg! value field else e.appArg!
    mkApp2 e.appFn!.appFn! a b
  else e

private def allocateField (x value len : Expr) (recurse : Expr → MetaM Expr) : MetaM Expr := do
  if value.isAppOf ``Rectangle.tabulate then
    return ← rectanglePlan x value ``Algorithm.appendRectangle #[] recurse
  let size ← mkLambdaFVars #[x] len
  if value.isAppOf ``List.replicate then
    let op := if (← whnf (← inferType value.appArg!)).isConstOf ``Nat
      then ``Algorithm.appendRowsNat else ``Algorithm.appendRows
    return ← mkAppM op #[size,← mkLambdaFVars #[x] value.appArg!]
  let args := #[size, ← mkLambdaFVars #[x] value.appFn!.appArg!]
  let outer ← mkAppM ``Algorithm.appendEntries args
  let inner ← recurse (← whnf (← inferType outer)).bindingDomain!.appArg!
  if inner.isAppOf ``Algorithm.act then return ← mkAppM ``Algorithm.fillRows args
  return mkApp outer inner

/-- Preserve inputs shared between several result fields. Only an
increase in the number of arrays can request a new destination. -/
def extend? (x body : Expr) (recurse : Expr → MetaM Expr) : MetaM (Option Expr) := do
  unless body.isAppOf ``Prod.mk do return none
  let some (value,len) ← initializer? body | return none
  let old ← slots (← mkAppM ``Focus.root #[← inferType x])
  let out ← slots (← mkAppM ``Focus.root #[← inferType body])
  unless out.size > old.size do return none
  observing? do
    let start ← allocateField x value len recurse
    let A ← mkAppM ``Prod #[← inferType x, ← inferType value]
    let next ← withLocalDeclD `fields A fun y => do
      let field ← mkAppM ``Prod.snd #[y]
      let rest := fillOne body value field
      let rest := rest.replaceFVar x (← mkAppM ``Prod.fst #[y])
      mkLambdaFVars #[y] rest
    let result ← mkAppM ``Algorithm.thenDo #[start,← recurse next]
    check result
    return result

/-- A failed independence or reconstruction check leaves ordinary
expression planning available. -/
def plan? (f x body : Expr) (recurse : Expr → MetaM Expr) : MetaM (Option Expr) := do
  unless (body.find? producer?).isSome do return none
  unless body.isAppOf ``Prod.mk || body.isAppOf ``List.map ||
      body.isAppOf ``Rectangle.replace do return none
  let places ← slots (← mkAppM ``Focus.root #[← inferType x])
  if places.isEmpty then return none
  let (rest,n,some (dest,value)) ← fields places x body | return none
  unless n == places.size && value.containsFVar x.fvarId! do return none
  observing? do
    let a ← match ← rebuild? dest value x recurse with
      | some a => pure a
      | none =>
        unless body.isAppOf ``Prod.mk do failure
        write dest value x
    let get ← mkAppM ``Focus.get #[dest.focus,x]
    let finish := (← kabstract rest value).instantiate1 get
    let read ← mkLambdaFVars #[x] finish
    let same ← mkLambdaFVars #[x] (← mkEqRefl (mkApp f x))
    let pending := (finish.find? producer?).isSome && finish != rest
    if let some result ← observing? (do
        let result ← if pending then do
            let plan ← mkAppM ``continueWith #[a,read,f,same]
            pure (mkApp plan (← recurse read))
          else mkAppM ``install #[a,read,f,same]
        check result
        pure result) then
      return result
    -- If another output reads this field, hold the newly computed
    -- values until the consumer finishes. Repeating this construction
    -- handles cycles of any length between simultaneous updates.
    unless (a.isAppOf ``Focus.rebuild || a.isAppOf ``Focus.rebuildRectangle) &&
        finish != rest do failure
    let some i := places.findIdx? (·.focus == dest.focus) | failure
    let targets ← slots (← mkAppM ``Focus.root #[← inferType body])
    let some out := targets[i]? | failure
    let keep ← mkLambdaFVars #[x] (← mkEqRefl get)
    let others ← if pending then recurse read else mkAppM ``Algorithm.act #[read]
    let defer ← if a.isAppOf ``Focus.rebuildRectangle then
        mkAppM ``Focus.deferredRectangle
          #[dest.focus,out.focus,a.appFn!.appFn!.appFn!.appArg!,
            a.appFn!.appFn!.appArg!,a.appFn!.appArg!,a.appArg!,others,keep]
      else mkAppM ``Focus.deferred #[dest.focus,out.focus,a.appFn!.appArg!,a.appArg!,others,keep]
    let result ← mkAppM ``Algorithm.congr #[defer,same]
    check result
    return result

end MachineKit.Control.Quote.Destination
