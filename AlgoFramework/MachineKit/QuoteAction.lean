import MachineKit.Sequence
import MachineKit.ArraySpine
import MachineKit.AccessPass

/-! Lower pure state transformations. Reads are shared before any writes
and become ordinary local variables. Replacing the source by the proposed
composition is checked by definitional equality of its mathematical value. -/
namespace MachineKit.Control.Quote
open Lean Meta

private def tests : List Name :=
  [``LT.lt, ``Nat.lt, ``LE.le, ``Nat.le, ``Eq, ``Ne, ``And, ``Or, ``Not]

private def dataArgs (t : Expr) : Array Nat := Id.run do
  let n := t.getAppNumArgs
  if t.isAppOfArity ``ite 5 then return #[1,3,4]
  if t.isAppOf ``OfNat.ofNat || t.isAppOf ``Nat.zero || (part? t).isSome then return #[]
  let count := if t.isAppOf ``List.set || t.isAppOf ``List.getD then 3
    else if [``Nat.succ,``Nat.pred,``Not,``List.length].any (t.isAppOf ·) then 1
    else if (primitives ++ tests ++ [``GetElem?.getElem?]).any (t.isAppOf ·) then 2
    else 0
  if count == 0 || count > n then return #[]
  return (Array.range count).map (fun i => n-count+i)

/-- Destructuring a product may expose the match implementing a lookup.
Recognize it by its two branches and definitional equality. This works
independently of the name Lean assigned to the match. -/
private def asRead? (e : Expr) : MetaM (Option Expr) := do
  let some m ← matchMatcherApp? e | return none
  unless m.discrs.size == 1 && m.alts.size == 2 do return none
  let d := m.discrs[0]!
  unless d.isAppOf ``GetElem?.getElem? do return none
  let T ← whnf (← inferType d)
  unless T.isAppOf ``Option do return none
  for a in m.alts do
    let a := a.consumeMData
    if a.isLambda && !a.bindingBody!.hasLooseBVars then
      let z := a.bindingBody!
      if ← isDefEq (← inferType z) T.appArg! then
        let r ← mkAppM ``Option.getD #[d,z]
        if ← isDefEq e r then return some r
  return none

/-- Expand aliases only along data arguments. Never recurse into the
instances or proofs that elaborate an operation. -/
partial def normalize (term : Expr) : MetaM Expr := do
  let t ← expose term (Sequence.heads ++ primitives ++ tests ++ [``GetElem?.getElem?])
  -- An implication is a nondependent binder in Lean. Traverse its
  -- two propositions in the same way as the operands of conjunction.
  if t.isArrow then
    return ← mkArrow (← normalize t.bindingDomain!) (← normalize t.bindingBody!)
  if let some (snd,pair) := part? t then
    -- A projection can enclose an indexed read of a record. Normalize
    -- its address and index before passing it to representation laws.
    return ← mkAppM (if snd then ``Prod.snd else ``Prod.fst) #[← normalize pair]
  let t := (← asRead? t).getD t
  let mut args := t.getAppArgs
  for i in dataArgs t do args := args.set! i (← normalize args[i]!)
  -- When a later pass abstracts a choice inside a predicate, its
  -- decision procedure must mention the very same normalized choice.
  -- A hidden use of the unexpanded alias would evade abstraction.
  if t.isAppOfArity ``ite 5 && args[1]! != t.getAppArgs[1]! then
    if let some d ← synthInstance? (mkApp (mkConst ``Decidable) args[1]!) then
      if ← isDefEq args[2]! d then args := args.set! 2 d
  return mkAppN t.getAppFn args

def lookup? (e : Expr) : Option (Expr × Expr × Expr) := do
  if e.isAppOfArity ``List.getD 4 then
    return (e.appFn!.appFn!.appArg!,e.appFn!.appArg!,e.appArg!)
  unless (e.isAppOfArity ``Option.getD 3) do none
  let f := e.appFn!.appArg!
  unless (f.isAppOf ``GetElem?.getElem?) do none
  return (f.appFn!.appArg!,f.appArg!,e.appArg!)

private partial def inner? (select : Expr → Bool) (t : Expr) : Option Expr := do
  if t.isArrow then
    if let some found := inner? select t.bindingDomain! then return found
    if let some found := inner? select t.bindingBody! then return found
  let args := t.getAppArgs
  if let some found := (dataArgs t).findSome? (fun i => inner? select args[i]!) then
    return found
  if select t then some t else none

private def subst (term target replacement : Expr) : Expr :=
  term.replace fun e => if e == target then some replacement else none

private def inlineResult (a b : Result) : M Result :=
  Result.combine ``Compiled.inline ``Pass.inline ``Compiled.toPass ``Envelope.Rate.thenDo a b

/-- A description of the arrays owned by the standard product layouts.
Other layouts keep the definitional proof below. -/
private partial def spine? (A : Expr) : MetaM (Option Expr) := do
  if A.isConstOf ``Nat then return some (mkConst ``Layout.Spine.nat)
  if A.isConstOf ``Unit then return some (mkConst ``Layout.Spine.unit)
  if A.isAppOfArity ``List 1 && A.appArg!.isConstOf ``Nat then
    return some (mkConst ``Layout.Spine.list)
  if A.isAppOfArity ``Prod 2 then
    let some l ← spine? A.appFn!.appArg! | return none
    let some r ← spine? A.appArg! | return none
    return some (← mkAppM ``Layout.Spine.pair #[l,r])
  return none

private def ownership (c : Context) (B value f : Expr) : MetaM Expr := do
  if let some a ← spine? c.A then
    if let some b ← spine? B then
      let nil := mkApp (mkConst ``List.nil [0]) (mkApp (mkConst ``Array [0]) (mkConst ``Nat))
      let old := (mkApp2 (← inferType a).appArg! c.arg nil).headBeta
      let refl ← mkLambdaFVars #[c.arg] (← mkEqRefl old)
      if let some proof ← observing? (mkAppM ``Layout.Spine.preserve #[a,b,f,refl]) then
        return proof
  let before ← mkAppM ``Layout.arrays #[c.arg]
  let after ← mkAppOptM ``Layout.arrays #[some B, none, some value]
  unless ← isDefEq after before do
    throwError "this transformation changes ownership of an array in {value}"
  mkLambdaFVars #[c.arg] (← mkEqRefl before)

private def assign (c : Context) (value : Expr) : M Result := do
  let terms ← tuple c value
  let B ← shape (← inferType value)
  let t := match terms with | .stable t | .grows t _ => t
  let frame ← ownership c B value (← inferType t).appArg!
  match terms with
  | .stable t => return .stable (← mkAppM ``Terms.assign #[t,frame])
  | .grows t r => return .grows (← mkAppM ``Updates.assign #[t,frame]) r

private def growing (t : Expr) : Bool :=
  [``HAdd.hAdd, ``Nat.add, ``HMul.hMul, ``Nat.mul, ``Nat.succ].any (t.isAppOf ·)

-- A write preserves size propositionally. Read the size of a modified
-- field before writing so the suffix can use definitional equality.
private def needsSize (root e : Expr) : Bool :=
  e.isAppOfArity ``List.length 2 && (root.find? fun u =>
    u.isAppOfArity ``List.set 4 && u.appFn!.appFn!.appArg! == e.appArg!).isSome

/-- Visit operations in dependency order. A read may itself depend on a
guard or an earlier read in its index. Stage arithmetic only where its
consumer requires operands that already fit the current range. -/
private partial def prerequisite? (root t : Expr) (stable := false) : Option Expr := do
  if t.isArrow then
    if let some v := prerequisite? root t.bindingDomain! true then return v
    return ← prerequisite? root t.bindingBody! true
  let args := t.getAppArgs
  let read := (lookup? t).isSome
  let requires := (stable && !read) ||
    [``HDiv.hDiv,``Nat.div,``HMod.hMod,``Nat.mod].any (t.isAppOf ·)
  for i in dataArgs t do
    let test := i == 1 && t.isAppOfArity ``ite 5
    if let some v := prerequisite? root args[i]! (requires || test) then return v
  if read || (stable && growing t) || needsSize root t then return t
  none

private def observe (c : Context) (e : Expr) : M Result := do
  if let some (xs,i,z) := lookup? e then
    unless ← isDefEq z (mkNatLit 0) do
      throwError "use an explicit guard for the out-of-range value of {e}"
    let loc ← location c xs
    match ← scalar c i with
    | .stable ix => return .stable (← mkAppM ``Location.read #[loc,ix])
    | .grows ix r => return .grows (← mkAppM ``Location.readValue #[loc,ix]) r
  assign c (← mkAppM ``Prod.mk #[c.arg,e])

/-- Staging an observation extends the input by a single scalar. The
recursive call reuses the very same pipeline over the enlarged state. -/
private partial def schedule (c : Context) (t : Expr) : M Result := do
  if let some e := prerequisite? t t then
    -- A staged read allocates a transient field even if the two
    -- endpoints need no such field. Include it during recombination.
    return ← withLayoutSize (layoutNodes c.A + 2) do
      let load ← observe c e
      let pair := mkApp2 (mkConst ``Prod [0,0]) c.A (mkConst ``Nat)
      return ← withLocalDeclD `observed pair fun y => do
        let first ← mkAppM ``Prod.fst #[y]
        let second ← mkAppM ``Prod.snd #[y]
        let v := (subst t e second).replaceFVar c.arg first
        inlineResult load (← schedule {c with A := pair, arg := y} v)
  if t.isAppOf ``ite then
    let args := t.getAppArgs
    let test ← guard c args[1]!
    return ← Result.combine ``Compiled.select ``Pass.select ``Compiled.toPass
      ``Envelope.Rate.join (← schedule c args[3]!) (← schedule c args[4]!) #[test]
  if let some e := inner? (·.isAppOfArity ``List.set 4) t then
    let xs := e.appFn!.appFn!.appArg!
    let i := e.appFn!.appArg!
    let v := e.appArg!
    let store ← Result.combine ``Location.write ``Location.writeValue ``Scalar.value
      ``Envelope.Rate.join (← scalar c i) (← scalar c v) #[← location c xs]
    return ← inlineResult store (← schedule c (subst t e xs))
  assign c t

/-- Normalize once. Scheduling substitutes projections of the saved
values, so every subsequent operand is already in normal form. -/
def action (c : Context) (term : Expr) : M Result := do
  schedule c (← normalize term)

end MachineKit.Control.Quote
