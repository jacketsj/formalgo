import Engine.RecodeStep
import Engine.Coordinates
import MachineKit.ChargeLaws
import MachineKit.Packing
import MachineKit.PlanRules
import MachineKit.MatchViews
import MachineKit.QuoteAction

/-! Share encoded fields across state updates. An unchanged list can pass
through a program without visiting all its entries, even if a cell has
several possible mathematical forms. The transport proof uses only the
round trip on canonical values. -/
namespace MachineKit.Control.Quote.Packing
open Lean Meta Engine

def variant (d : Expr) : Bool :=
  (d.find? (fun e => e.isConstOf ``Variant.boolean || e.isConstOf ``Variant.optional ||
    e.isConstOf ``Variant.either || e.isConstOf ``Variant.custom)).isSome

def presented (d : Expr) : MetaM Bool := do
  let names ← labelled `source_domain
  return (d.find? (fun e => (e.constName?.map names.contains).getD false)).isSome

private theorem encodeChoice {A X : Type} (d : Domain A X) (p : Prop) [Decidable p] (a b : A) :
    d.encode (if p then a else b) = if p then d.encode a else d.encode b := by split <;> rfl

/-- Project the requested entry before decoding. This applies to all
cell representations, including user-defined records and sums. -/
private theorem readEncoded {A X : Type} [Inhabited A] (d : Domain A X) (xs : List X)
    (i : Nat) : Coordinates.read (xs.map d.decode) i =
      d.decode ((xs[i]?).getD (d.encode default)) :=
  Variant.getEncoded d xs i default

private theorem mapChoice {A B : Type} (f : A → B) (p : Prop) [Decidable p]
    (xs ys : List A) :
    (if p then xs else ys).map f = if p then xs.map f else ys.map f := by
  split <;> rfl

private theorem decodeOptional {A X : Type} [Inhabited X] (d : Domain A X) (x : Nat × X) :
    (Variant.optional d).decode x = if x.1 = 0 then none else some (d.decode x.2) := rfl

-- Observe a choice locally before commuting cases through its caller.
-- In particular, seeing whether a cell is present does not require a
-- branch that duplicates every other field of the state.
private theorem absent {A X : Type} [Inhabited X] (d : Domain A X) (x : Nat × X) :
    ((Variant.optional d).decode x).isNone = decide (x.1 = 0) := by
  by_cases h : x.1 = 0 <;> simp [decodeOptional, h]

private theorem present {A X : Type} [Inhabited X] (d : Domain A X) (x : Nat × X) :
    ((Variant.optional d).decode x).isSome = decide (x.1 ≠ 0) := by
  by_cases h : x.1 = 0 <;> simp [decodeOptional, h]

private theorem fallback {A X : Type} [Inhabited X] (d : Domain A X) (x : Nat × X) (v : A) :
    ((Variant.optional d).decode x).getD v = if x.1 = 0 then v else d.decode x.2 := by
  by_cases h : x.1 = 0 <;> simp [decodeOptional, h]

-- Simplify scalar uses of a choice before moving cases through a larger
-- expression. The default is consulted only for a missing observation.
private theorem getChoice {A : Type} (p : Prop) [Decidable p] (x y : Option A) (v : A) :
    (if p then x else y).getD v = if p then x.getD v else y.getD v := by
  split <;> rfl

private theorem someChoice {A : Type} (p : Prop) [Decidable p] (x y : Option A) :
    (if p then x else y).isSome = if p then x.isSome else y.isSome := by
  split <;> rfl

private theorem testChoice (p : Prop) [Decidable p] (x y : Bool) :
    ((if p then x else y) = true) = if p then x = true else y = true := by
  split <;> rfl

private theorem flag (b : Nat) : (Variant.boolean.decode b = true) = (b ≠ 0) := by
  change ((if b = 0 then false else true) = true) = (b ≠ 0)
  by_cases h : b = 0 <;> simp [h]

private theorem mappedRead {A B : Type} [Inhabited A] (f : A → B) (xs : List A)
    (i : Nat) (d : B) :
    ((xs.map f)[i]?).getD d = if i < xs.length then f ((xs[i]?).getD default) else d := by
  by_cases h : i < xs.length <;> simp [h]

-- Decoding a projected cell can leave a map of pairs under a read.
-- Restrict the fallback to individual cells. A list-valued read can
-- expose a slice with its own representation and asymptotic cost.
private def readCell (e : Expr) : SimpM Simp.Step := do
  unless e.isAppOfArity ``Option.getD 3 do return .continue
  let some (xs,i,d) := lookup? e | return .continue
  unless xs.isAppOfArity ``List.map 4 do return .continue
  if (← shape (← inferType d)).isAppOf ``List then return .continue
  let some proof ← (observing? (mkAppM ``mappedRead #[xs.appFn!.appArg!, xs.appArg!, i, d]) :
      MetaM _) | return .continue
  let eq ← inferType proof
  unless ← isDefEq e eq.appFn!.appArg! do return .continue
  return .visit {expr := eq.appArg!, proof? := some proof}

private theorem defaultFirst {A B : Type} [Inhabited A] [Inhabited B] :
    (default : A × B).1 = default := rfl

private theorem defaultSecond {A B : Type} [Inhabited A] [Inhabited B] :
    (default : A × B).2 = default := rfl

private theorem defaultList {A : Type} : (default : List A) = [] := rfl

private theorem defaultBool : (default : Bool) = false := rfl

private theorem defaultOption {A : Type} : (default : Option A) = none := rfl

private def shapes (reads : Bool := false) : MetaM Simp.Context := do
  let mut laws : SimpTheorems := {}
  for n in [``Domain.list, ``Domain.id, ``Domain.prod, ``Domain.comp] do
    laws ← laws.addDeclToUnfold n
  for n in [``List.map_set, ``List.map_nil, ``List.map_cons, ``List.map_append,
            ``List.map_replicate, ``List.length_map, ``Prod.mk.eta,
            ``Variant.fstChoice, ``Variant.sndChoice, ``encodeChoice, ``mapChoice] do
    laws ← laws.addConst n
  if reads then
    laws ← Input.identities `source_observation laws
    laws ← laws.addConst ``Variant.getEncoded
    for n in [``defaultFirst, ``defaultSecond, ``defaultList, ``defaultBool, ``defaultOption,
        ``readEncoded, ``absent, ``present, ``fallback, ``flag,
        ``getChoice, ``someChoice, ``testChoice, ``Option.getD_some, ``Option.getD_none,
        ``Option.isSome_some, ``Option.isSome_none, ``Bool.false_eq_true,
        ``eq_self_iff_true, ``decide_eq_true_eq, ``if_true, ``if_false, ``ite_self,
        ``and_true, ``and_false, ``true_and, ``false_and, ``or_true, ``or_false,
        ``true_or, ``false_or] do
      laws ← laws.addConst n
  Simp.mkContext {failIfUnchanged := false} #[laws]

-- Open computations returning fields or updating a list, stopping
-- before the cell representation and any operation on a scalar.
private partial def fields (stop : List Name) (e : Expr) : MetaM Expr := do
  let t ← expose e ([``List.tail, ``List.headD, ``List.reverse, ``List.foldl, ``List.flatten,
    ``List.replicate, ``Nat.iterate, ``Decidable.decide,
    ``Eq, ``Ne, ``LT.lt, ``LE.le, ``Not, ``And, ``Or,
    ``List.map, ``Domain.encode, ``GetElem?.getElem?, ``Option.none,
    ``Option.some, ``Sum.inl, ``Sum.inr] ++ stop ++ primitives)
  if t.isAppOfArity ``Domain.encode 4 then
    return mkApp t.appFn! (← fields stop t.appArg!)
  if t.isAppOf ``Prod.mk then
    return ← mkAppM ``Prod.mk #[← fields stop t.appFn!.appArg!,← fields stop t.appArg!]
  if t.isAppOf ``List.map then
    let items ← expose t.appArg! (stop ++ [``List.map, ``List.set, ``ite, ``List.nil, ``List.cons,
      ``HAppend.hAppend, ``List.append, ``List.replicate])
    return mkApp t.appFn! items
  return t

-- Replace entire representations first. Any remaining uses of the
-- public value can still be implemented by decoding the physical input.
private partial def reuseWith (exactSyntax : Bool) (encoded physical body : Expr) : MetaM Expr := do
  if encoded.isAppOf ``Prod.mk then
    let body ← reuseWith exactSyntax encoded.appFn!.appArg! (← mkAppM ``Prod.fst #[physical]) body
    return ← reuseWith exactSyntax encoded.appArg! (← mkAppM ``Prod.snd #[physical]) body
  if !encoded.hasFVar then return body
  if exactSyntax then
    let moved := body.replace fun q => if q == encoded then some physical else none
    -- A list may be returned through an alias or an eta-expanded projection.
    -- It is still the original allocation. Compare only whole map nodes,
    -- never every projection or intermediate subterm by conversion.
    unless encoded.isAppOfArity ``List.map 4 do return moved
    unless (moved.find? (·.isAppOfArity ``List.map 4)).isSome do return moved
    return ← Lean.Meta.transform moved (pre := fun t => do
      if t.isAppOfArity ``List.map 4 && !t.hasLooseBVars && t.hasFVar then
        if ← isDefEq t encoded then return .done physical
      return .continue)
  let result := (← kabstract body encoded).instantiate1 physical
  -- A presentation can expose fields of an aggregate directly. Substitute
  -- the entire value first, then any remaining individual observations.
  if encoded.isAppOf ``Domain.encode then
    let product ← whnf encoded
    if product.isAppOf ``Prod.mk then return ← reuseWith exactSyntax product physical result
  return result

/-- A transported step may further reduce a representation, so
permit conversion when recovering fields in the step. -/
def reuse (encoded physical body : Expr) : MetaM Expr :=
  reuseWith false encoded physical body

/-- Canonical inputs were constructed by substitution. Recover their
fields structurally without comparing them for definitional equality
against every subterm of a loop. -/
def reuseExact (encoded physical body : Expr) : MetaM Expr :=
  reuseWith true encoded physical body

-- Record the logical types whose physical encoding is a custom variant.
-- The encode/decode functions may themselves contain packed payload domains.
private partial def customTypes (e : Expr) (found : Array Expr := #[]) : Array Expr := Id.run do
  if e.isAppOfArity ``Variant.custom 5 then
    let args := e.getAppArgs
    let found := if found.contains args[0]! then found else found.push args[0]!
    return customTypes args[3]! (customTypes args[2]! found)
  match e with
  | .app f a => return customTypes a (customTypes f found)
  | .lam _ _ body _ => return customTypes body found
  | .letE _ _ value body _ => return customTypes body (customTypes value found)
  | .mdata _ body | .proj _ _ body => return customTypes body found
  | _ => return found

private partial def findDecoded (types : Array Expr) (t : Expr) :
    MonadCacheT Expr (Option Expr) MetaM (Option Expr) := checkCache t fun _ => do
  if t.hasLooseBVars then return none
  let options := [``Variant.boolean, ``Variant.optional, ``Variant.either, ``Variant.custom]
  if t.isAppOfArity ``Domain.decode 4 && options.any (t.appFn!.appArg!.isAppOf ·) then
    return some t
  if t.isAppOfArity ``ite 5 then
    let type ← whnf t.getAppArgs[0]!
    if [``Option, ``Sum, ``Bool].any (type.isAppOf ·) || types.contains type then return some t
  if let .proj _ _ x := t then return ← findDecoded types x
  for arg in t.getAppArgs do
    if let some result ← findDecoded types arg then return some result
  return none

/-- Commute a case split with the function consuming it. The proof works
with arbitrary pattern matches, including locally defined consumers. -/
private partial def casesOf (types : Array Expr) (body : Expr) : MetaM (Expr × Expr) := do
  let some u ← (findDecoded types body).run | return (body,← mkEqRefl body)
  -- Independent fields should give independent decisions. Splitting at
  -- the root of a record would duplicate all unrelated computations.
  if body.isAppOf ``Prod.mk then
    let (_,left) ← casesOf types body.appFn!.appArg!
    let (_,right) ← casesOf types body.appArg!
    let step ← mkCongr (← mkCongrArg body.appFn!.appFn! left) right
    return ((← inferType step).appArg!,step)
  let t ← expose u [``ite]
  unless t.isAppOfArity ``ite 5 do
    let next := body.replace fun e => if e == u then some t else none
    unless next != body do throwError "expected a case split in {u}"
    let (out,rest) ← casesOf types next
    return (out,← mkAppM ``Eq.trans #[← mkEqRefl body,rest])
  -- The decoder was selected from this expression. Abstract exactly its
  -- occurrences, without converting unrelated guards or loop bodies.
  let k ← withLocalDeclD `choice (← inferType t) fun c =>
    mkLambdaFVars #[c] (body.replace fun e => if e == u then some c else none)
  let args := t.getAppArgs
  let h ← mkAppOptM ``apply_ite #[none,none,some k,some args[1]!,some args[2]!,
    some args[3]!,some args[4]!]
  let next := (← inferType h).appArg!
  let (out,rest) ← casesOf types (← zetaReduce next)
  return (out,← mkEqTrans h rest)

private theorem presentFalse {A : Type} (a : A) : (some a = none) = False := by simp

private theorem testNone {A : Type} : ((none : Option A).isSome = true) = False := by simp

private theorem testSome {A : Type} (x : A) : ((some x).isSome = true) = True := by simp

private theorem whenTrue (p q : Prop) [Decidable p] :
    (if p then q else False) = (p ∧ q) := by by_cases h : p <;> simp [h]

private theorem whenFalse (p q : Prop) [Decidable p] :
    (if p then False else q) = (¬p ∧ q) := by by_cases h : p <;> simp [h]

private theorem ifNegation (p : Prop) [Decidable p] : (if p then False else True) = ¬ p := by
  by_cases h : p <;> simp [h]

private theorem ifTruth (p : Prop) [Decidable p] : (if p then True else False) = p := by
  by_cases h : p <;> simp [h]

-- Unfolding a packed constructor may reveal another logical payload
-- choice (for example, an optional field). Distribute and simplify until
-- these newly exposed choices have also been represented.
private partial def finishCases (types : Array Expr) (ctx : Simp.Context)
    (body : Expr) : MetaM (Expr × Expr) := do
  let (choices,h) ← casesOf types body
  let (normal,hm) ← MatchViews.normalize choices
  let (reduced,_) ← simp normal ctx
  let proof ← mkEqTrans h (← mkEqTrans hm (← reduced.getProof))
  if reduced.expr == body then return (body,proof)
  let (out,rest) ← finishCases types ctx reduced.expr
  return (out,← mkEqTrans proof rest)

-- An action which only moves a represented value does not need to
-- inspect that representation. Rebuild the product projections at the
-- new types, then check the commuting square by conversion. An actual
-- change of an encoded value goes through the full transport below.
private partial def moveFields (x y t : Expr) : MetaM Expr := do
  if t == x then return y
  if !t.containsFVar x.fvarId! then return t
  if let some (snd,u) := part? t then
    let v ← moveFields x y u
    return ← mkAppM (if snd then ``Prod.snd else ``Prod.fst) #[v]
  if t.isAppOfArity ``Prod.mk 4 then
    return ← mkAppM ``Prod.mk
      #[← moveFields x y t.appFn!.appArg!,← moveFields x y t.appArg!]
  if t.isMData then return ← moveFields x y t.consumeMData
  -- A case split can inspect a field whose type changed. Translate
  -- its predicate and arms independently, with their own proofs.
  if t.isAppOf ``ite || t.isAppOf ``dite then failure
  if t.isApp && !t.getAppFn.containsFVar x.fvarId! then
    return mkAppN t.getAppFn (← t.getAppArgs.mapM (moveFields x y))
  failure

private def structural? (stop : List Name) (a b f : Expr) : MetaM (Option (Expr × Expr)) :=
  observing? do
    -- Comparisons must retain their decision procedures across recoding.
    if (← inferType b).appArg! == mkSort .zero then failure
    let ty ← inferType a
    withLocalDeclD `source ty.appFn!.appArg! fun x =>
    withLocalDeclD `stored ty.appArg! fun y => do
      let t ← expose (mkApp f x) (stop ++ primitives)
      let v ← moveFields x y t
      check v
      let left ← mkAppM ``Domain.encode #[a,x]
      let right ← mkAppM ``Domain.encode #[b,mkApp f x]
      unless ← isDefEq (v.replaceFVar y left) right do failure
      return (← mkLambdaFVars #[y] v, ← mkLambdaFVars #[x] (← mkEqRefl right))

-- Keep an update of several fields under one decision. Distributing a
-- growing sequence across unrelated scalar projections can otherwise
-- manufacture independent branches for the very same test.
private theorem observeChoice {A B C X Y : Type} (a : Domain A X) (b : Domain B Y)
    (p : A → Prop) (q : X → Prop) (d : DecidablePred p) (e : DecidablePred q)
    (l r : A → C) (use : A → C → B) (g h : X → Y)
    (test : ∀ x, q (a.encode x) = p x)
    (yes : ∀ x, g (a.encode x) = b.encode (use x (l x)))
    (no : ∀ x, h (a.encode x) = b.encode (use x (r x))) (x : A) :
    (@ite Y (q (a.encode x)) (e _) (g (a.encode x)) (h (a.encode x))) =
      b.encode (use x (@ite C (p x) (d x) (l x) (r x))) := by
  by_cases hx : p x
  · simpa only [if_pos hx, if_pos (show q (a.encode x) by rw [test]; exact hx)] using yes x
  · simpa only [if_neg hx, if_neg (show ¬q (a.encode x) by rw [test]; exact hx)] using no x

private partial def resultChoice? (value : Expr) : MetaM (Option Expr) := do
  if !value.hasFVar then return none
  if value.isAppOfArity ``ite 5 then
    let A ← shape value.getAppArgs[0]!
    if A.isAppOf ``Prod || A.isAppOf ``List then return some value
  if let some (_,u) := part? value then return ← resultChoice? u
  if value.isAppOf ``Prod.mk then
    if let some e ← resultChoice? value.appFn!.appArg! then return some e
    return ← resultChoice? value.appArg!
  return none

private def acrossChoice? (a b x y value : Expr)
    (recurse : Expr → Expr → Expr → MetaM (Expr × Expr)) :
    MetaM (Option (Expr × Expr)) := do
  let some c ← resultChoice? value | return none
  observing? do
    let args := c.getAppArgs
    let close := fun z => mkLambdaFVars #[x] z
    let p ← close args[1]!
    let (q,test) ← recurse a (← mkAppM ``Domain.id #[mkSort .zero]) p
    -- Open the predicate and its decision together. A later stage can
    -- replace a shared call in the predicate by a fresh local value.
    -- Hiding the call under a lambda in the decision breaks that step.
    let testAt ← Core.betaReduce (mkApp q y)
    let instanceAt ← synthInstance (mkApp (mkConst ``Decidable) testAt)
    let dec ← mkLambdaFVars #[y] instanceAt
    let use ← withLocalDeclD `chosen args[0]! fun chosen => do
      let body := value.replace fun e => if e == c then some chosen else none
      mkLambdaFVars #[x,chosen] body
    check use
    let sub := fun z => do
      let next ← close ((mkApp2 use x z).headBeta)
      recurse a b next
    let (g,yes) ← sub args[3]!
    let (h,no) ← sub args[4]!
    let proof ← mkAppM ``observeChoice #[a,b,p,q,← close args[2]!,dec,
        ← close args[3]!,← close args[4]!,use,g,h,test,yes,no]
    let out ← mkAppOptM ``ite #[none,some testAt,some instanceAt,
      some (mkApp g y),some (mkApp h y)]
    return (← mkLambdaFVars #[y] out,proof)

/-- Transport an observation while preserving the heads that carry its
interface laws. Use the same boundary when recognizing a projection,
opening a cell, and translating either side of a decision. -/
partial def transportWith (stop : List Name) (a b f : Expr) : MetaM (Expr × Expr) := do
  if let some moved ← structural? stop a b f then return moved
  let ty ← inferType a
  let ctx ← shapes
  let ctxRead ← shapes true
  withLocalDeclD `source ty.appFn!.appArg! fun x =>
  withLocalDeclD `rep ty.appArg! fun y => do
    let ax ← mkAppM ``Domain.encode #[a,x]
    -- Splitting a choice here preserves sharing across projections of
    -- an encoded row. A scalar constructor alone does not need a row
    -- transformation. Keep whole-list operations together in that case.
    let cells := (a.find? fun e => e.isAppOf ``Domain.list && variant e).isSome
    let value ← if (← presented a) || cells then
        Input.reveal (mkApp f x) (stop ++ (← Plans.rules).map Plans.Rule.head)
      else pure (mkApp f x)
    if cells || (← presented a) then
      if let some result ← acrossChoice? a b x y value (transportWith stop) then return result
    let raw ← mkAppM ``Domain.encode #[b,value]
    let (stored,_) ← simp ax ctx
    let (opened,_) ← simp raw ctx
    let (result,_) ← simp (← fields stop opened.expr) ctx
    -- Custom presentations can expose aggregate fields by a separate
    -- equation. A structural encoding already has its fields in place.
    let body ← if ← presented a then reuse stored.expr y result.expr
      else reuseExact stored.expr y result.expr
    let r ← mkLambdaFVars #[x,y] body
    let eq ← mkEqTrans (← opened.getProof) (← result.getProof)
    let same ← mkAppM ``Domain.agreeDecoded #[a,b,f,r,← mkLambdaFVars #[x] (← mkEqSymm eq)]
    let (decoded,_) ← simp (← mkAppM ``Domain.decode #[a,y]) ctxRead
    let physical := (mkApp2 r decoded.expr y).headBeta
    -- Normalize the registered observations before inspecting any
    -- remaining projections of encoded cells.
    let (observed,_) ← simp physical ctxRead
    let (values,_) ← Simp.main observed.expr ctxRead (methods := { pre := readCell })
    let (result,equation) ← if values.expr != observed.expr then do
        let (v,hv) ← MatchViews.normalize values.expr
        let (u,_) ← simp v ctxRead
        pure (u.expr, ← mkEqTrans hv (← u.getProof))
      else pure (values.expr, ← mkEqRefl values.expr)
    let mut laws : SimpTheorems := {}
    for n in [``Variant.unit, ``Variant.boolean, ``Variant.optional, ``Variant.either,
        ``Variant.custom,
        ``Domain.id, ``Domain.prod, ``Domain.comp, ``Domain.list] do
      laws ← laws.addDeclToUnfold n
    for n in [``Option.getD_some, ``Option.getD_none, ``Bool.false_eq_true,
              ``eq_self_iff_true, ``decide_eq_true_eq, ``if_true, ``if_false, ``ite_self,
              ``testNone, ``testSome, ``ifNegation, ``presentFalse,
              ``and_true, ``and_false, ``true_and, ``false_and, ``or_true, ``or_false,
              ``true_or, ``false_or, ``whenTrue, ``whenFalse, ``ifTruth,
              ``Variant.components, ``Variant.fstChoice, ``Variant.sndChoice]
            ++ Charges.projections do
      laws ← laws.addConst n
    -- Simplifying a constructor case can expose a new observation of
    -- the decoded input, for example an optional lookup with a default.
    if ← presented a then laws ← Input.identities `source_observation laws
    let ctxCases ← Simp.mkContext {failIfUnchanged := false} #[laws]
    let (out,h) ← finishCases (customTypes b (customTypes a)) ctxCases result
    let simplified ← mkEqTrans (← observed.getProof) (← values.getProof)
    let proof ← mkLambdaFVars #[y] (← mkEqTrans simplified (← mkEqTrans equation h))
    let full ← mkEqTrans (← mkEqSymm (mkApp proof ax)) (mkApp same x)
    return (← mkLambdaFVars #[y] out, ← mkLambdaFVars #[x] full)

def transport (a b f : Expr) : MetaM (Expr × Expr) :=
  transportWith [] a b f

def uncurried (a step : Expr) : MetaM Expr := do
  let input := (← inferType a).appFn!.appArg!
  withLocalDeclD `input input fun x => do
    mkLambdaFVars #[x] (mkApp2 step (← mkAppM ``Prod.fst #[x]) (← mkAppM ``Prod.snd #[x]))

end MachineKit.Control.Quote.Packing
