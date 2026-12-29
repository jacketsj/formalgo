import Engine.Reset
import Lean.Meta.Match.MatcherApp
import MachineKit.QuoteAction

/-! Lift local expressions over representations with spare space.
Arithmetic and arbitrary pure observers use ordinary congruence. Only
operations which observe or change the representation need extra laws. -/
namespace MachineKit.Control.Quote.Buffers
open Lean Meta Engine

variable {A X B Y : Type} {u : Reserve A X} {v : Reserve B Y} {p : A → Prop} {q : X → Prop}

theorem guard (h : Reserve.Maps u (Reserve.same Prop) p q 0) :
    ∀ a x, u.fits 0 a x → (q x ↔ p a) :=
  fun a x hax => iff_of_eq (h.run 0 a x hax)

private theorem choose {f g : A → B} {k l : X → Y} {r s : Nat}
    (h : Reserve.Maps u (Reserve.same Prop) p q 0)
    (yes : Reserve.Maps u v f k r) (no : Reserve.Maps u v g l s)
    (left : DecidablePred p) (right : DecidablePred q) :
    Reserve.Maps u v (fun a => @ite B (p a) (left a) (f a) (g a))
      (fun x => @ite Y (q x) (right x) (k x) (l x)) (max r s) := by
  constructor
  intro n a x hx
  have he := guard h a x (u.mono (Nat.zero_le _) hx)
  by_cases hp : p a
  · simpa only [if_pos hp, if_pos (he.mpr hp)] using
      yes.run n a x (u.mono (Nat.add_le_add_right (Nat.le_max_left r s) n) hx)
  · simpa only [if_neg hp, if_neg (mt he.mp hp)] using
      no.run n a x (u.mono (Nat.add_le_add_right (Nat.le_max_right r s) n) hx)

private theorem rewriteInput {f : A → B} {g : X → Y} {r : Nat}
    (h : Reserve.Maps u v f g r) (src : A → B) (eq : ∀ a, src a = f a) :
    Reserve.Maps u v src g r :=
  (funext eq).symm ▸ h

def destination (h : Expr) : MetaM Expr := do
  let ty ← inferType h
  return ty.appFn!.appFn!.appFn!.appArg!

def physical (h : Expr) : MetaM Expr := do
  return (← inferType h).appFn!.appArg!

private def plain (h : Expr) : MetaM Bool := do
  return (← destination h).isAppOf ``Reserve.same

def pair (l r : Expr) : MetaM Expr := do
  let op := if (← plain l) && (← plain r) then ``Reserve.Maps.pairSame else ``Reserve.Maps.pair
  mkAppM op #[l,r]

def project (h : Expr) (snd : Bool) : MetaM Expr := do
  let op := match ← plain h, snd with
    | true,true => ``Reserve.Maps.sndSame
    | true,false => ``Reserve.Maps.fstSame
    | false,true => ``Reserve.Maps.snd
    | false,false => ``Reserve.Maps.fst
  mkAppM op #[h]

-- Apply an unchanged function to the tuple of the arguments which
-- actually depend on the state. Types and evidence stay in the context.
private def congruent (x t : Expr) (compile : Expr → MetaM Expr) : MetaM Expr := do
  let args := t.getAppArgs.filter fun e => e.containsFVar x.fvarId!
  let some first := args[0]? | throwError "expected an observation of {x} in {t}"
  let mut h ← compile first
  let mut observers := #[← physical h]
  for a in args[1:] do
    let p ← compile a
    observers := observers.push (← physical p)
    h ← pair h p
  unless ← plain h do throwError "this operation requires a representation rule for {t}"
  let input := (← inferType (← destination h)).appArg!
  withLocalDeclD `args input fun y => do
    -- Work by argument position. Replacing terms inside each other
    -- would break f (g x) x and give repeated arguments spurious uses.
    let mut actual := t.getAppArgs
    let mut z := y
    let mut remaining := args.size
    for i in [:actual.size] do
      let j := actual.size - i - 1
      if actual[j]!.containsFVar x.fvarId! then
        remaining := remaining - 1
        let arg ← if remaining == 0 then pure z else mkAppM ``Prod.snd #[z]
        actual := actual.set! j arg
        if remaining != 0 then z ← mkAppM ``Prod.fst #[z]
    let body := mkAppN t.getAppFn actual
    if body.containsFVar x.fvarId! then throwError "unrepresented dependency in {body}"
    let proof ← mkAppM ``Reserve.Maps.pure #[h, ← mkLambdaFVars #[y] body]
    -- The proof can use a tuple of observations. Rebuild the application
    -- directly from its arguments for the next layer. Substituting the
    -- entire tuple into every projection here grows exponentially with
    -- the depth of a nested expression.
    let ty ← inferType proof
    let X := (← whnf (← inferType (← physical proof))).bindingDomain!
    let code ← withLocalDeclD `storage X fun s => do
      let mut operands := t.getAppArgs
      let mut i := 0
      for j in [:operands.size] do
        if operands[j]!.containsFVar x.fvarId! then
          operands := operands.set! j (mkApp observers[i]! s).headBeta
          i := i + 1
      mkLambdaFVars #[s] (mkAppN t.getAppFn operands)
    let law := mkApp3 ty.appFn!.appFn!.appFn! (← mkLambdaFVars #[x] t) code ty.appArg!
    return mkExpectedPropHint proof law

private def decisions (test : Expr) : MetaM Expr := do
  let X := (← whnf (← inferType test)).bindingDomain!
  withLocalDeclD `state X fun x => do
    let p ← expose (mkApp test x) [``LT.lt, ``LE.le, ``Eq, ``Ne, ``And, ``Or, ``Not]
    mkLambdaFVars #[x] (← synthInstance (mkApp (mkConst ``Decidable) p))

def heads : List Name := Sequence.heads ++ primitives ++ [``List.cons, ``List.nil, ``List.append,
  ``HAppend.hAppend, ``List.tail, ``List.dropLast, ``Focus.clear, ``GetElem?.getElem?,
  ``Eq, ``Ne, ``LT.lt, ``LE.le, ``And, ``Or, ``Not]

-- A case analysis on a computed sum must be performed before
-- re-encoding its fields. Distribute only the discriminant being
-- eliminated, preserving sharing outside the consumer.
private def acrossMatch? (t : Expr) : MetaM (Option Expr) := do
  let some m ← matchMatcherApp? t true | return none
  for i in [:m.discrs.size] do
    let d ← expose m.discrs[i]! heads
    unless d.isAppOfArity ``ite 5 do continue
    let a := d.getAppArgs
    let f ← withLocalDeclD `value a[0]! fun v =>
      mkLambdaFVars #[v] ({m with discrs := m.discrs.set! i v}).toExpr
    return some (← mkAppOptM ``apply_ite #[none,none,some f,some a[1]!,some a[2]!,
      some a[3]!,some a[4]!])
  return none

-- A test may consume a choice produced by a helper. Express it
-- using just tests on the payload data and propositional operations.
private theorem testIf (p : Prop) [Decidable p] (a b : Bool) :
    ((if p then a else b) = true) = ((p ∧ a = true) ∨ (¬p ∧ b = true)) := by
  by_cases h : p <;> simp [h]

private theorem testNot (a : Bool) : ((!a) = true) = (¬a = true) := by
  cases a <;> decide

private theorem testAnd (a b : Bool) :
    ((a && b) = true) = (a = true ∧ b = true) := by simp

private theorem testOr (a b : Bool) :
    ((a || b) = true) = (a = true ∨ b = true) := by simp

private theorem yesTest : (true = true) = (0 = (0 : Nat)) := by simp

private theorem noTest : (false = true) = (0 = (1 : Nat)) := by simp

private def asTest (b : Bool) : Prop := b = true

private def logical? (t : Expr) : MetaM (Option Expr) := do
  unless t.isAppOfArity ``Eq 3 && t.appArg!.isConstOf ``Bool.true do return none
  let v ← expose t.appFn!.appArg! ([``decide, ``Bool.and, ``Bool.or, ``Bool.not] ++ heads)
  if v.isAppOfArity ``Bool.not 1 then return some (mkApp (mkConst ``testNot) v.appArg!)
  if v.isAppOfArity ``Bool.and 2 then return some (mkAppN (mkConst ``testAnd) v.getAppArgs)
  if v.isAppOfArity ``Bool.or 2 then return some (mkAppN (mkConst ``testOr) v.getAppArgs)
  if v.isConstOf ``Bool.true then return some (mkConst ``yesTest)
  if v.isConstOf ``Bool.false then return some (mkConst ``noTest)
  if v.isAppOfArity ``decide 2 then
    return some (← mkAppOptM ``decide_eq_true_eq #[some v.appFn!.appArg!, some v.appArg!])
  if v.isAppOfArity ``ite 5 then
    return some (← mkAppOptM ``testIf ((v.getAppArgs.extract 1 5).map some))
  if let some h ← acrossMatch? v then
    return some (← mkCongrArg (mkConst ``asTest) h)
  return none

/-- Observe a list case by its length, head and remaining suffix.
Neither branch depends on an unverified choice of an index. -/
private theorem byList {A B : Type} [Inhabited A] (xs : List A) (f : List A → B) :
    f xs = if xs.length = 0 then f [] else f (((xs[0]?).getD default) :: xs.tail) := by
  cases xs <;> simp

/-- The branch function can have other free parameters. Reconstructing
the original match on the two constructors lets Lean reduce it. When
that match returns a fresh empty result in place of its input, keep the
input buffer available for subsequent operations. -/
private def listCase? (t : Expr) (compile : Expr → MetaM Expr) :
    MetaM (Option (Expr × Expr)) := do
  let some m ← matchMatcherApp? t true | return none
  for i in [:m.discrs.size] do
    let d := m.discrs[i]!
    let T ← whnf (← inferType d)
    unless T.isAppOf ``List do continue
    let s ← expose d heads
    if s.isAppOf ``List.nil || s.isAppOf ``List.cons then continue
    let some r ← observing? (compile d) | continue
    if ← plain r then continue
    let f ← withLocalDeclD `value T fun v =>
      mkLambdaFVars #[v] ({m with discrs := m.discrs.set! i v}).toExpr
    let some h ← observing? (mkAppM ``byList #[d,f]) | continue
    let target := (← inferType h).appArg!
    let clear ← mkAppM ``Focus.clear #[d]
    let arm := fun branch => do
      let e ← expose branch heads
      return e.replace fun term =>
        if term.isAppOf ``List.nil && term.appArg! == T.appArg! then some clear else none
    let result := mkApp2 target.appFn!.appFn! (← arm target.appFn!.appArg!) (← arm target.appArg!)
    return some (result,h)
  return none

partial def expression (u x e : Expr) : MetaM Expr := do
  let recurse := expression u x
  let t ← expose e heads
  if let some h ← logical? t then
    let value ← recurse (← inferType h).appArg!
    return ← mkAppM ``rewriteInput #[value,← mkLambdaFVars #[x] t,← mkLambdaFVars #[x] h]
  if !t.containsFVar x.fvarId! then return ← mkAppM ``Reserve.Maps.constant #[u,t]
  if t == x then return ← mkAppM ``Reserve.Maps.root #[u]
  if u.isAppOf ``Reserve.same then
    return ← mkAppM ``Reserve.Maps.pure
      #[← mkAppM ``Reserve.Maps.root #[u],← mkLambdaFVars #[x] t]
  if let some (snd,v) := part? t then return ← project (← recurse v) snd
  if t.isAppOf ``Prod.mk then
    return ← pair (← recurse t.appFn!.appArg!) (← recurse t.appArg!)
  if t.isAppOfArity ``ite 5 then
    let args := t.getAppArgs
    let test ← recurse args[1]!
    return ← mkAppM ``choose #[test, ← recurse args[3]!, ← recurse args[4]!,
      ← mkLambdaFVars #[x] args[2]!, ← decisions (← physical test)]
  if t.isAppOf ``List.cons then
    return ← mkAppM ``IntervalBuffer.pushLeftMap #[← recurse t.appArg!,← recurse t.appFn!.appArg!]
  if t.isAppOf ``HAppend.hAppend || t.isAppOf ``List.append then
    let tail ← expose t.appArg! heads
    if tail.isAppOf ``List.cons && tail.appArg!.isAppOf ``List.nil then
      return ← mkAppM ``IntervalBuffer.pushRightMap
        #[← recurse t.appFn!.appArg!,← recurse tail.appFn!.appArg!]
  for (key,law) in [(``Focus.clear, ``IntervalBuffer.clearMap),
      (``List.tail,``IntervalBuffer.dropLeftMap),
      (``List.dropLast,``IntervalBuffer.dropRightMap),(``List.length,``IntervalBuffer.sizeMap)] do
    if t.isAppOf key then
      let a ← recurse t.appArg!
      if !(← plain a) then return ← mkAppM law #[a]
  if let some h ← Sequence.observation? t then
    let value ← recurse (← inferType h).appArg!
    return ← mkAppM ``rewriteInput #[value, ← mkLambdaFVars #[x] t, ← mkLambdaFVars #[x] h]
  if t.isAppOf ``List.set then
    let a ← recurse t.appFn!.appFn!.appArg!
    if !(← plain a) then
      return ← mkAppM ``IntervalBuffer.writeMap
        #[a,← recurse t.appFn!.appArg!,← recurse t.appArg!]
  if let some (xs,i,z) := lookup? t then
    let a ← recurse xs
    if !(← plain a) then
      return ← mkAppM ``IntervalBuffer.readMapWith #[a,← recurse i,← recurse z]
  if let some h ← acrossMatch? t then
    let value ← recurse (← inferType h).appArg!
    return ← mkAppM ``rewriteInput #[value,← mkLambdaFVars #[x] t,← mkLambdaFVars #[x] h]
  if let some (choice,h) ← listCase? t recurse then
    let value ← recurse choice
    return ← mkAppM ``rewriteInput #[value,← mkLambdaFVars #[x] t,← mkLambdaFVars #[x] h]
  congruent x t recurse

def transform (u f : Expr) : MetaM Expr := do
  let A := (← inferType u).appFn!.appArg!
  withLocalDeclD `state A fun x => do
    let h ← expression u x (mkApp f x)
    if h.containsFVar x.fvarId! then throwError "open representation for {f}"
    return h

end MachineKit.Control.Quote.Buffers
