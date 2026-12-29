import MachineKit.Expanding
import MachineKit.Focus
import MachineKit.Inline
import Lean.Meta.Tactic.Simp

/-! The reifier returns typed expressions, including an evaluation proof.
It keeps a stronger, nonexpansive proof wherever it can. A loop only
requires an additive growth bound, while straight-line compositions
can freely use polynomial arithmetic. -/
namespace MachineKit.Control.Quote
open Lean Meta

/-- Defer literal inequalities until the whole program has been traversed.
The chosen common bound is an implementation parameter. -/
structure Needs where
  minimum : Nat := 0
  pending : Array MVarId := #[]

abbrev M := StateRefT Needs MetaM

def requireAtLeast (n : Nat) (prop : Expr) : M Expr := do
  let h ← mkFreshExprMVar prop .syntheticOpaque
  modify fun s => {minimum := max n s.minimum, pending := s.pending.push h.mvarId!}
  return h

-- Both kinds of evidence occupy the same list of pending goals.
-- A symbolic bound needs an order proof instead of numerical decision.
private def ParameterFits (n limit : Nat) : Prop := n ≤ limit + 1

def withLimit (k : Expr → M Expr) : MetaM Expr := do
  let lim ← mkFreshExprMVar (mkConst ``Nat) .syntheticOpaque
  let (e, needs) ← (k lim).run {}
  let base := mkNatLit needs.minimum
  let mut parameters := #[]
  let mut numeric := #[]
  for h in needs.pending do
    let goal ← h.getType
    if goal.isAppOf ``ParameterFits then
      parameters := parameters.push (goal.appFn!.appArg!,h)
    else numeric := numeric.push h
  if parameters.isEmpty then
    lim.mvarId!.assign base
    for h in needs.pending do
      h.assign (← mkDecideProof (← instantiateMVars (← h.getType)))
    return ← instantiateMVars e
  -- Mathematical rate proofs can supply a uniform coefficient without
  -- computing a numeral. The program may use that same closed constant.
  let mut bound := base
  for (value,_) in parameters do
    bound ← mkAppM ``Nat.max #[bound,value]
  let mut le ← mkAppM ``Nat.le_refl #[bound]
  let mut cur := bound
  for (_,h) in parameters.reverse do
    let l := cur.appFn!.appArg!
    let r := cur.appArg!
    let fits ← mkAppM ``Nat.le_trans #[← mkAppM ``Nat.le_max_right #[l,r],le]
    h.assign (← mkAppM ``Nat.le_succ_of_le #[fits])
    le ← mkAppM ``Nat.le_trans #[← mkAppM ``Nat.le_max_left #[l,r],le]
    cur := l
  for h in numeric do
    let goal ← h.getType
    let value := goal.appFn!.appArg!
    let small ← mkDecideProof (← mkAppM ``LE.le #[value,base])
    let fits ← mkAppM ``Nat.le_trans #[small,le]
    if goal.appArg! == lim then h.assign fits
    else h.assign (← mkAppM ``Nat.le_succ_of_le #[fits])
  lim.mvarId!.assign bound
  instantiateMVars e

/-- A stable proof has no change in the range. When a pass grows, the
optional Rate proof describes an additive bound per step. -/
inductive Result where
  | stable (proof : Expr)
  | grows (proof : Expr) (rate : Option Expr)

namespace Result

def promote (lift : Name) : Result → M Expr
  | .stable p => mkAppM lift #[p]
  | .grows p _ => pure p

def rate? : Result → Option Expr
  | .stable _ => some (mkConst ``Envelope.Rate.stable)
  | .grows _ r => r

def stableAt (a : Result) (source : Expr) : M Expr := do
  let .stable t := a |
    throwError "the observation {source} needs an intermediate value. Bind it before this operation"
  return t

def combineRate (op : Name) (a b : Result) : M (Option Expr) := do
  let some r := a.rate? | return none
  let some s := b.rate? | return none
  return some (← mkAppM op #[r,s])

def combine (simple full lift rate : Name) (left right : Result)
    (before : Array Expr := #[]) (after : Array Expr := #[]) : M Result := do
  if let (.stable a, .stable b) := (left,right) then
    return .stable (← mkAppM simple (before ++ #[a,b] ++ after))
  let a ← left.promote lift
  let b ← right.promote lift
  return .grows (← mkAppM full (before ++ #[a,b])) (← combineRate rate left right)

def map (simple full : Name) : Result → M Result
  | .stable t => return .stable (← mkAppM simple #[t])
  | .grows t r => return .grows (← mkAppM full #[t]) r

end Result

/-- Recover the represented type behind opaque component projections.
Typeclass search deliberately does not unfold ordinary user definitions. -/
partial def shape (type : Expr) : MetaM Expr := do
  let t ← whnf type
  if t.isAppOf ``Prod then
    return mkApp2 t.appFn!.appFn! (← shape t.appFn!.appArg!) (← shape t.appArg!)
  if t.isAppOf ``List then return mkApp t.appFn! (← shape t.appArg!)
  return t

-- A layout for a product contains one dictionary per node of the
-- product type. Derive the required result size from the represented
-- shape, so composing two valid frames cannot exhaust the fixed default
-- size for typeclass results. No search or proof heartbeat limit changes.
partial def layoutNodes (t : Expr) : Nat :=
  if t.isAppOfArity ``Prod 2 then 1 + layoutNodes t.appFn!.appArg! + layoutNodes t.appArg!
  else 1

def withLayoutSize {α : Type} (n : Nat) (build : M α) : M α := do
  if n < synthInstance.maxSize.get (← getOptions) then return ← build
  withOptions (fun opts => synthInstance.maxSize.set opts (n + 1)) build

structure Context where
  A : Expr
  arg : Expr
  limit : Expr

def Context.room (c : Context) : M Expr :=
  mkAppM ``oneFits #[c.A, c.limit]

def Context.literal (c : Context) (n : Nat) : M Expr := do
  let goal ← mkAppM ``LE.le #[mkNatLit n, mkApp (mkConst ``Nat.succ) c.limit]
  mkAppM ``constant #[c.A, c.limit, mkNatLit n, ← requireAtLeast n goal]

/-- A closed mathematical parameter may be noncomputable. It is fixed
before seeing any input and contributes to the same static limit. -/
private def Context.parameter (c : Context) (value : Expr) : M Expr := do
  let goal ← mkAppM ``ParameterFits #[value,c.limit]
  let h ← mkFreshExprMVar goal .syntheticOpaque
  modify fun s => {s with pending := s.pending.push h.mvarId!}
  mkAppM ``constant #[c.A, c.limit, value, h]

def part? (e : Expr) : Option (Bool × Expr) :=
  if e.isAppOfArity ``Prod.fst 3 then some (false,e.appArg!)
  else if e.isAppOfArity ``Prod.snd 3 then some (true,e.appArg!)
  else match e with
    | .proj ``Prod i x => some (i == 1, x)
    | _ => none

/-- Unfold source abbreviations up to an operation understood by this
pass. Preserve projections from unknown variables. -/
partial def expose (term : Expr) (stop : List Name) : MetaM Expr := do
  let mut e := term
  let mut visited : Std.HashSet Expr := {}
  repeat
    e := (← zetaReduce e.headBeta).consumeMData
    -- Substitution can expose a second beta redex, sometimes under
    -- source metadata. Stop only after reducing the whole application.
    if e.isApp && e.getAppFn.consumeMData.isLambda then
      e := (mkAppN e.getAppFn.consumeMData e.getAppArgs).headBeta
      continue
    if let some (snd, pair) := part? e then
      -- Reduce only the pair, leaving a selected scalar operation intact.
      let value ← whnf pair
      if !value.isAppOf ``Prod.mk then return e
      e := if snd then value.appArg! else value.appFn!.appArg!
      visited := {}
      continue
    if e.getAppFn.isProj then
      let some v ← reduceProj? e.getAppFn | return e
      e := mkAppN v e.getAppArgs
      continue
    -- A known constructor can arise only after the caller's record has
    -- been unpacked. Preserve lookups on unknown options as primitives.
    if e.isAppOfArity ``Option.getD 3 then
      let o := e.appFn!.appArg!.headBeta.consumeMData
      if o.isAppOf ``Option.some || o.isAppOf ``Option.none then
        e := if o.isAppOf ``Option.some then o.appArg! else e.appArg!
        continue
    let some name := e.getAppFn.constName? | break
    if stop.contains name || visited.contains e then break
    visited := visited.insert e
    -- Case selection can expose an ordinary expression without unfolding
    -- any of its arguments. Eliminate the constructor before inspecting
    -- branch functions for their dependencies.
    if let some v ← reduceRecMatcher? e then
      e := v
      continue
    let some v ← unfoldDefinition? e true | break
    e := v
  return e

partial def location (c : Context) (e : Expr) : M Expr := do
  let t ← expose e []
  if t == c.arg then return ← mkAppM ``Location.root #[c.A,c.limit]
  if let some (snd,x) := part? t then
    let op := if snd then ``Location.snd else ``Location.fst
    return ← mkAppM op #[← location c x]
  throwError "expected a field of the input state, found {e}"

def field (c : Context) (e : Expr) : M Expr := do
  mkAppM ``Location.field #[← location c e]

def primitives : List Name :=
  [``Prod.mk, ``ite, ``OfNat.ofNat, ``Nat.zero, ``Nat.succ, ``Nat.pred,
   ``HAdd.hAdd, ``Nat.add, ``HSub.hSub, ``Nat.sub, ``HMul.hMul, ``Nat.mul,
   ``HDiv.hDiv, ``Nat.div, ``HMod.hMod, ``Nat.mod, ``Min.min, ``Max.max,
   ``Nat.min, ``Nat.max, ``List.length, ``Option.getD, ``List.getD, ``List.set]

def numeral? (e : Expr) : MetaM (Option Nat) := do
  if e.isConstOf ``Nat.zero then return some 0
  if let some n ← getNatValue? e then return some n
  if e.hasFVar then return none
  let value ← whnf e
  if value.isConstOf ``Nat.zero then return some 0
  getNatValue? value

def shift (a : Result) (n : Nat) : M Result := do
  let h ← mkAppM ``Value.shift #[← a.promote ``Scalar.value, mkNatLit n]
  let some r := a.rate? | return .grows h none
  let delta ← mkAppM ``Envelope.Rate.linear #[mkNatLit n]
  return .grows h (some (← mkAppM ``Envelope.Rate.thenDo #[r,delta]))

mutual

partial def scalar (c : Context) (term : Expr) : M Result := do
  let t ← expose term primitives
  if let some n ← numeral? t then return .stable (← c.literal n)
  if !t.hasFVar && !t.hasMVar && (← isDefEq (← inferType t) (mkConst ``Nat)) then
    return .stable (← c.parameter t)
  if t == c.arg || (part? t).isSome then
    return .stable (← mkAppM ``Field.scalar #[← field c t])
  if t.isAppOf ``List.length then
    return .stable (← mkAppM ``Field.size #[← field c t.appArg!])
  if t.isAppOf ``Nat.succ then return ← shift (← scalar c t.appArg!) 1
  if t.isAppOf ``Nat.pred then
    return ← Result.combine ``Scalar.sub ``Value.sub ``Scalar.value ``Envelope.Rate.join
      (← scalar c t.appArg!) (.stable (← c.literal 1)) #[] #[← c.room]
  if t.isAppOf ``ite then
    let args := t.getAppArgs
    return ← Result.combine ``Guard.choose ``Value.choose ``Scalar.value ``Envelope.Rate.join
      (← scalar c args[3]!) (← scalar c args[4]!) #[← guard c args[1]!] #[← c.room]
  if t.getAppNumArgs >= 2 then
    let left := t.appFn!.appArg!
    let right := t.appArg!
    if t.isAppOf ``HAdd.hAdd || t.isAppOf ``Nat.add then
      if let some n ← numeral? right then return ← shift (← scalar c left) n
    if t.isAppOf ``HAdd.hAdd || t.isAppOf ``Nat.add || t.isAppOf ``HMul.hMul ||
        t.isAppOf ``Nat.mul then
      let op := if t.isAppOf ``HAdd.hAdd || t.isAppOf ``Nat.add then ``Value.add else ``Value.mul
      let a ← (← scalar c left).promote ``Scalar.value
      let b ← (← scalar c right).promote ``Scalar.value
      return .grows (← mkAppM op #[a,b]) none
    for (heads, simple, full) in [
        ([``HSub.hSub,``Nat.sub],``Scalar.sub,``Value.sub),
        ([``Min.min,``Nat.min],``Scalar.min,``Value.min),
        ([``Max.max,``Nat.max],``Scalar.max,``Value.max)] do
      if heads.any (t.isAppOf ·) then
        return ← Result.combine simple full ``Scalar.value ``Envelope.Rate.join
          (← scalar c left) (← scalar c right) #[] #[← c.room]
    for (heads, op) in [([``HDiv.hDiv,``Nat.div],``Scalar.div),
        ([``HMod.hMod,``Nat.mod],``Scalar.mod)] do
      if heads.any (t.isAppOf ·) then
        let a ← (← scalar c left).stableAt left
        let b ← (← scalar c right).stableAt right
        return .stable (← mkAppM op #[a,b])
  throwError "no scalar implementation for {term}"

partial def guard (c : Context) (p : Expr) : M Expr := do
  let t ← expose p [``LT.lt, ``Nat.lt, ``LE.le, ``Nat.le, ``Eq, ``Ne, ``And, ``Or, ``Not, ``ite]
  if t.isConstOf ``True then return ← mkAppM ``Guard.always #[c.A,c.limit]
  if t.isConstOf ``False then return ← mkAppM ``Guard.never #[c.A,c.limit]
  if t.isAppOfArity ``ite 5 then
    let args := t.getAppArgs
    return ← mkAppM ``Guard.select #[← guard c args[1]!,← guard c args[3]!,← guard c args[4]!]
  if t.isArrow then
    if ← isProp t.bindingDomain! then
      return ← mkAppM ``Guard.implies #[← guard c t.bindingDomain!, ← guard c t.bindingBody!]
  if t.isAppOf ``Not then return ← mkAppM ``Guard.neg #[← guard c t.appArg!]
  if t.isAppOf ``And || t.isAppOf ``Or then
    let op := if t.isAppOf ``And then ``Guard.and else ``Guard.or
    return ← mkAppM op #[← guard c t.appFn!.appArg!, ← guard c t.appArg!, ← c.room]
  for (heads, op) in [([``LT.lt,``Nat.lt],``Scalar.lt), ([``LE.le,``Nat.le],``Scalar.le),
      ([``Eq],``Scalar.eq), ([``Ne],``Scalar.ne)] do
    if heads.any (t.isAppOf ·) then
      let left := t.appFn!.appArg!
      let right := t.appArg!
      let a ← (← scalar c left).stableAt left
      let b ← (← scalar c right).stableAt right
      -- A source order can be the dual of the ordinary order. Check
      -- the actual predicate before committing to an operand order.
      if op == ``Scalar.lt || op == ``Scalar.le then
        let cmp := mkConst (if op == ``Scalar.lt then ``Nat.lt else ``Nat.le)
        unless ← isDefEq (mkApp2 cmp left right) t do
          if ← isDefEq (mkApp2 cmp right left) t then
            return ← mkAppM op #[b,a,← c.room]
          throwError "the order on {left} and {right} needs a comparison rule"
      return ← mkAppM op #[a,b,← c.room]
  throwError "no comparison implementation for {p}"

end

partial def tuple (c : Context) (term : Expr) : M Result := do
  let e ← expose term primitives
  if e == c.arg || (part? e).isSome then
    return .stable (← mkAppM ``Field.terms #[← field c e])
  if e.isAppOf ``Prod.mk then
    return ← Result.combine ``Terms.pair ``Updates.pair ``Terms.updates ``Envelope.Rate.join
      (← tuple c e.appFn!.appArg!) (← tuple c e.appArg!)
  return ← (← scalar c term).map ``Scalar.terms ``Value.updates

end MachineKit.Control.Quote
