import MachineKit.AlongIteration
import MachineKit.AlongRules
import MachineKit.Increment

/-! Infer numeric bounds in dependency order. The expressions proved
bounded on earlier passes can pay for growth on later passes. Mutually
dependent fields share one maximum, so a permutation or a conditional
assignment does not create a spurious cycle of arithmetic dependencies. -/
namespace MachineKit.Control.Quote.Dependence
open Lean Meta Engine

private structure Slot where
  value : Expr
  next : Expr
  source : Expr

private partial def fields (x a b t : Expr) : MetaM (Array Slot) := do
  if t.isAppOf ``Prod then
    let proj := fun n y => do normalize (← mkAppM n #[y])
    let left ← fields x (← proj ``Prod.fst a) (← proj ``Prod.fst b) t.appFn!.appArg!
    let right ← fields x (← proj ``Prod.snd a) (← proj ``Prod.snd b) t.appArg!
    return left ++ right
  return #[⟨a, b, ← observation x a⟩]

-- The fields in a group are packed in this order in the auxiliary proof.
-- The implementation and its storage are unchanged.
private def join (pair : Name) (es : Array Expr) : MetaM Expr := do
  let some last := es.back? | throwError "empty group"
  let mut h := last
  for a in es.pop.reverse do h ← mkAppM pair #[a, h]
  return h

private def parts (fst snd : Name) (h : Expr) (n : Nat) : MetaM (Array Expr) := do
  let mut r := #[]
  let mut p := h
  for _ in [:n-1] do
    r := r.push (← mkAppM fst #[p])
    p ← mkAppM snd #[p]
  return r.push p

private inductive Limit where
  | known (h : Expr)
  | current (h : Expr)

private def Limit.increment (field : Expr) : Limit → MetaM Expr
  | .known h => mkAppM ``Along.asIncrement #[field, h]
  | .current h => pure h

private structure Context where
  u : Expr
  x : Expr
  field : Expr
  bounds : Array (Expr × Limit)

private def lookup (bs : Array (Expr × Limit)) (t : Expr) : MetaM (Option Limit) := do
  for (a, h) in bs do
    if a == t then return some h
  if (part? t).isSome then
    for (a, h) in bs do
      if ← isDefEq a t then return some h
  return none

private def Limit.unary (known current : Name) (a : Limit) (args : Array Expr) :
    MetaM Limit := do
  match a with
  | .known h => return .known (← mkAppM known (#[h] ++ args))
  | .current h => return .current (← mkAppM current (#[h] ++ args))

private def combine (c : Context) (known current : Name) (a b : Limit)
    (before : Array Expr := #[]) (between : Array Expr := #[]) : MetaM Limit := do
  if let (.known l, .known r) := (a, b) then
    return .known (← mkAppM known (before ++ #[l] ++ between ++ #[r]))
  let l ← a.increment c.field
  let r ← b.increment c.field
  return .current (← mkAppM current (before ++ #[l] ++ between ++ #[r]))

private def plus (a b : Limit) (t : Expr) : MetaM Limit := do
  match a, b with
  | .known l, .known r => return .known (← mkAppM ``Along.add #[l, r])
  | .current l, .known r => return .current (← mkAppM ``Increment.addRight #[l, r])
  | .known l, .current r => return .current (← mkAppM ``Increment.addLeft #[l, r])
  | _, _ => throwError "the current bound is needed twice in {t}"

private partial def estimate (c : Context) (t : Expr) : MetaM Limit := do
  let child := estimate c
  let bind := fun v => mkLambdaFVars #[c.x] v
  let constant := fun n => do
    let h ← mkAppM ``FixedBound.literal #[c.u, mkNatLit n]
    return Limit.known (← mkAppM ``Along.ofFixed #[h])
  if let some n ← numeral? t then return ← constant n
  if let some v ← lookup c.bounds t then return v
  if let some (xs, i, z) := lookup? t then
    unless ← isDefEq z (mkNatLit 0) do throwError "missing fallback bound for {t}"
    -- A moving cursor may only read the as-yet unchanged suffix.
    if let some h ← fixedOf? c.u c.x t then return .known (← mkAppM ``Along.ofFixed #[h])
    return ← (← child xs).unary ``Along.get ``Increment.get #[← bind i]
  if t.isAppOf ``List.length then
    return ← (← child t.appArg!).unary ``Along.size ``Increment.size #[]
  if t.isAppOf ``List.set then
    return ← combine c ``Along.set ``Increment.set (← child t.appFn!.appFn!.appArg!)
      (← child t.appArg!) #[] #[← bind t.appFn!.appArg!]
  if t.isAppOf ``ite then
    let args := t.getAppArgs
    return ← combine c ``Along.choose ``Increment.choose
      (← child args[3]!) (← child args[4]!) #[← bind args[1]!]
  if t.isAppOf ``Nat.succ then return ← plus (← child t.appArg!) (← constant 1) t
  if t.isAppOf ``Nat.pred then
    return ← (← child t.appArg!).unary ``Along.sub ``Increment.sub #[← bind (mkNatLit 1)]
  if t.getAppNumArgs >= 2 then
    let l := t.appFn!.appArg!
    let r := t.appArg!
    if t.isAppOf ``Min.min || t.isAppOf ``Nat.min then
      if let some (.known a) ← observing? (child l) then
        return .known (← mkAppM ``Along.minLeft #[a, ← bind r])
      if let some (.known b) ← observing? (child r) then
        return .known (← mkAppM ``Along.minRight #[← bind l, b])
    let a ← child l
    if t.isAppOf ``HSub.hSub || t.isAppOf ``Nat.sub then
      return ← a.unary ``Along.sub ``Increment.sub #[← bind r]
    let b ← child r
    if t.isAppOf ``HAdd.hAdd || t.isAppOf ``Nat.add then return ← plus a b t
    if t.isAppOf ``HMul.hMul || t.isAppOf ``Nat.mul then
      if let (.known l, .known r) := (a, b) then
        return .known (← mkAppM ``Along.mul #[l, r])
    if t.isAppOf ``Prod.mk then return ← combine c ``Along.pair ``Increment.pair a b
    if t.isAppOf ``Max.max || t.isAppOf ``Nat.max then
      return ← combine c ``Along.max ``Increment.max a b
    if t.isAppOf ``Min.min || t.isAppOf ``Nat.min then
      return ← combine c ``Along.min ``Increment.min a b
  throwError "missing an earlier bound for {t}"

private abbrev Bounds := Array (Expr × Limit)

/-- Shrink the proposed group until every remaining field has a valid
increment relative to this group's maximum. Each unsuccessful pass
removes at least one candidate. -/
private def closeGroup (u x : Expr) (known : Bounds) (remaining : Array Slot) :
    MetaM (Bounds × Array Slot) := do
  let mut group := remaining
  for _ in [:remaining.size] do
    if group.isEmpty then break
    let src ← join ``Source.pair (group.map (·.source))
    let field := (← inferType src).appArg!
    let start ← mkAppM ``Increment.self #[u, field]
    let current ← parts ``Increment.fst ``Increment.snd start group.size
    let inputs := known ++ (group.zip current).map (fun (s, h) => (s.value, .current h))
    let ctx := Context.mk u x field inputs
    let mut accepted := #[]
    let mut increments := #[]
    for s in group do
      if let some h ← observing? (estimate ctx s.next) then
        accepted := accepted.push s
        increments := increments.push (← h.increment field)
    if group.size != accepted.size then
      group := accepted
      continue
    let prove ← mkAppM ``Along.close #[u, field, src]
    let result := mkApp prove (← join ``Increment.pair increments)
    let closed ← parts ``Along.fst ``Along.snd result group.size
    let values := group.map (·.value)
    let rest := remaining.filter fun s => !values.contains s.value
    return (known ++ (values.zip closed).map (fun (v, h) => (v, .known h)), rest)
  throwError "could not bound dependent updates of {remaining.map (·.value)}"

private partial def collect (known : Bounds) (x t : Expr) : MetaM Expr := do
  if t.isAppOf ``Prod then
    let a ← normalize (← mkAppM ``Prod.fst #[x])
    let b ← normalize (← mkAppM ``Prod.snd #[x])
    return ← mkAppM ``Along.pair
      #[← collect known a t.appFn!.appArg!, ← collect known b t.appArg!]
  let some (.known h) ← lookup known x | throwError "missing bound for {x}"
  return h

/-- Prove a polynomial estimate for every reachable prefix of the loop.
Groups with no dependence on higher fields are handled first. -/
def bound (p : Expr) : MetaM Expr := do
  let summary ← computes p
  let u := (← inferType summary).appArg!
  let A ← shape (← whnf (← inferType u)).bindingDomain!
  withLocalDeclD `state A fun x => do
    let next ← normalize (mkApp u x)
    let slots ← fields x x next A
    let mut known := #[]
    let mut pending := #[]
    for s in slots do
      if let some h ← fixedOf? u x s.value then
        known := known.push (s.value, Limit.known (← mkAppM ``Along.ofFixed #[h]))
      else pending := pending.push s
    for _ in [:pending.size] do
      if pending.isEmpty then break
      let (more, rest) ← closeGroup u x known pending
      known := more
      pending := rest
    let applyBound ← mkAppM ``IterationBound.ofComputes #[summary]
    let result := mkApp applyBound (← collect known x A)
    check result
    return result

end MachineKit.Control.Quote.Dependence
