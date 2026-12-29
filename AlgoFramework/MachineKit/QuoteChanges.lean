import Engine.Computes
import MachineKit.Caps
import MachineKit.ScalarBounds
import MachineKit.RowChanges
import MachineKit.Guarded
import MachineKit.QuoteAction

/-! Infer the effect of a repeated update separately from the bounds
needed for its subexpressions. All intermediate stages have already
been implemented. The proof here controls only what survives a step. -/
namespace MachineKit.Control
open Engine

/-- A single update requires its increment even if its price is zero. -/
def Envelope.once (r : Envelope) : Envelope where
  eval m _ := r.eval m 1
  mono h _ := r.mono h le_rfl
  covers m _ := r.covers m 1
  small h _ := r.small h (g := fun _ => 1) inferInstance

def Drift.ofComputes {A : Type} [Layout A] {p : Kernel A A} {u : A → A}
    (h : p.Computes u) (a : Change u u) : Drift p where
  invariant := Fixed u
  delta := a.delta.once
  start := Fixed.start
  step := by
    intro m n x y i hm hle hs hfix hr
    rw [h.eq hr]
    exact ⟨a.sound hm hle hs hfix, hfix.step⟩

namespace Quote
open Lean Meta

private def unchanged {A B : Type} [Layout A] [Layout B] (u : A → A)
    {f : A → B} (a : Source f) (h : ∀ x, f (u x) = f x) : FixedBound u f :=
  a.fixed h

private def current {A B : Type} [Layout A] [Layout B] (u : A → A)
    {f : A → B} (a : Source f) : Change u f := a.change

private inductive Estimate where
  | fixed (h : Expr)
  | varying (h : Expr)

/-- Extract the projection path (outermost last) from `x` to `e`. -/
private partial def fieldPath? (x e : Expr) (acc : List Bool := []) : Option (List Bool) :=
  if e == x then some acc
  else match part? e with
    | some (snd, p) => fieldPath? x p (snd :: acc)
    | none => none

/-- Syntactically follow a projection path through `Prod.mk` constructors. -/
private def followProdPath : Expr → List Bool → Option Expr
  | e, [] => some e
  | e, snd :: rest =>
    if e.isAppOfArity ``Prod.mk 4 then
      followProdPath (if snd then e.appArg! else e.appFn!.appArg!) rest
    else none

private partial def hasMissingBVar0 (e : Expr) : Bool :=
  if e.isAppOfArity ``Prod.mk 4 then
    hasMissingBVar0 e.appFn!.appArg! || hasMissingBVar0 e.appArg!
  else
    !e.hasLooseBVar 0 && !e.isConstOf ``PUnit.unit &&
      !(e.isAppOf ``Inhabited.default && e.appFn!.appArg!.isConstOf ``PUnit)

/-- Fast syntactic check of whether `t[u x / x]` equals `t` when `u` is a
product-building lambda (e.g., `Mask.keep`, `Mask.merge y`, or a straight-line
update). Returns `none` to fall back to `isDefEq`. -/
def fastUnchanged? (u x t : Expr) : Option Bool := do
  let path ← fieldPath? x t
  let (rawBody, subst) ←
    match u with
    | .lam _ _ b _ => some (b, #[x])
    | .app (.lam _ _ (.lam _ _ b _) _) arg => some (b, #[x, arg])
    | _ => none
  let rawProj ← followProdPath rawBody path
  if rawProj.isAppOfArity ``Prod.mk 4 && hasMissingBVar0 rawProj then
    return false
  if !rawProj.hasLooseBVar 0 then
    if rawProj.isConstOf ``PUnit.unit ||
        (rawProj.isAppOf ``Inhabited.default && rawProj.appFn!.appArg!.isConstOf ``PUnit) then
      failure
    return false
  let projected := rawProj.instantiate subst
  if projected == t then return true
  failure

private def applyFixedBoundChange (h : Expr) : MetaM Expr := do
  let ty ← inferType h
  if ty.isAppOfArity ``FixedBound 6 then
    let a := ty.getAppArgs
    return mkAppN (mkConst ``FixedBound.change) #[a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, h]
  mkAppM ``FixedBound.change #[h]

def applyFixedBoundPair (l r : Expr) : MetaM Expr := do
  let lt ← inferType l
  let rt ← inferType r
  if lt.isAppOfArity ``FixedBound 6 && rt.isAppOfArity ``FixedBound 6 then
    let la := lt.getAppArgs
    let ra := rt.getAppArgs
    return mkAppN (mkConst ``FixedBound.pair)
      #[la[0]!, la[1]!, ra[1]!, la[2]!, la[3]!, ra[3]!, la[4]!, la[5]!, ra[5]!, l, r]
  mkAppM ``FixedBound.pair #[l, r]

def applyChangePair (l r : Expr) : MetaM Expr := do
  let lt ← inferType l
  let rt ← inferType r
  if lt.isAppOfArity ``Change 6 && rt.isAppOfArity ``Change 6 then
    let la := lt.getAppArgs
    let ra := rt.getAppArgs
    return mkAppN (mkConst ``Change.pair)
      #[la[0]!, la[1]!, ra[1]!, la[2]!, la[3]!, ra[3]!, la[4]!, la[5]!, ra[5]!, l, r]
  mkAppM ``Change.pair #[l, r]

private def applyUnchanged (u s eq : Expr) : MetaM Expr := do
  let st ← inferType s
  if st.isAppOfArity ``Source 5 then
    let sa := st.getAppArgs
    return mkAppN (mkConst ``unchanged) #[sa[0]!, sa[1]!, sa[2]!, sa[3]!, u, sa[4]!, s, eq]
  mkAppM ``unchanged #[u, s, eq]

private def applyCurrent (u s : Expr) : MetaM Expr := do
  let st ← inferType s
  if st.isAppOfArity ``Source 5 then
    let sa := st.getAppArgs
    return mkAppN (mkConst ``current) #[sa[0]!, sa[1]!, sa[2]!, sa[3]!, u, sa[4]!, s]
  mkAppM ``current #[u, s]

private def Estimate.live : Estimate → MetaM Expr
  | .fixed h => applyFixedBoundChange h
  | .varying h => pure h

private def Estimate.both (stable live : Name) (a b : Estimate)
    (args : Array Expr := #[]) : MetaM Estimate := do
  if let (.fixed l, .fixed r) := (a,b) then
    if args.isEmpty && stable == ``FixedBound.pair then
      return .fixed (← applyFixedBoundPair l r)
    return .fixed (← mkAppM stable (args ++ #[l,r]))
  let l ← a.live
  let r ← b.live
  if args.isEmpty && live == ``Change.pair then
    return .varying (← applyChangePair l r)
  return .varying (← mkAppM live (args ++ #[l, r]))

private def Estimate.left (stable live : Name) (a : Estimate)
    (args : Array Expr := #[]) : MetaM Estimate := do
  match a with
  | .fixed h => return .fixed (← mkAppM stable (#[h] ++ args))
  | .varying h => return .varying (← mkAppM live (#[h] ++ args))

partial def observation (x e : Expr) : MetaM Expr := do
  let t ← expose e []
  if t == x then return ← mkAppOptM ``Source.root #[some (← inferType x),none]
  if let some (snd,p) := part? t then
    let inner ← observation x p
    let st ← inferType inner
    if st.isAppOfArity ``Source 5 then
      let sa := st.getAppArgs
      let BC := sa[1]!
      let instBC := sa[3]!
      if BC.isAppOfArity ``Prod 2 && instBC.isAppOfArity ``Layout.pair 4 then
        let ia := instBC.getAppArgs
        let op := if snd then ``Source.snd else ``Source.fst
        return mkAppN (mkConst op) #[sa[0]!, ia[0]!, ia[1]!, sa[2]!, ia[2]!, ia[3]!, sa[4]!, inner]
    return ← mkAppM (if snd then ``Source.snd else ``Source.fst) #[inner]
  throwError "expected a source field in {e}"

private def Estimate.plus (a b : Estimate) (e : Expr) : MetaM Estimate := do
  match a, b with
  | .fixed l, .fixed r => return .fixed (← mkAppM ``FixedBound.add #[l,r])
  | .varying l, .fixed r => return .varying (← mkAppM ``Change.addFixed #[l,r])
  | .fixed l, .varying r => return .varying (← mkAppM ``FixedBound.addChange #[l,r])
  | _, _ => throwError "both summands in {e} may depend on earlier results"

private partial def estimate (u x t : Expr) : MetaM Estimate := do
  profileitM Exception "QuoteChanges.estimate" (← getOptions) do
    let child := estimate u x
    let bind := fun a => mkLambdaFVars #[x] a
    let literal := fun n => mkAppM ``FixedBound.literal #[u,mkNatLit n]
    if let some n ← numeral? t then return .fixed (← literal n)
    if t == x || (part? t).isSome then
      if let some s ← observing? (observation x t) then
        let same ← match fastUnchanged? u x t with
          | some b => pure b
          | none => isDefEq (t.replaceFVar x (mkApp u x)) t
        if same then
          return .fixed (← applyUnchanged u s (← bind (← mkEqRefl t)))
        return .varying (← applyCurrent u s)
      if let some (snd,p) := part? t then
        let part ← child p
        if snd then return ← part.left ``FixedBound.snd ``Change.snd
        return ← part.left ``FixedBound.fst ``Change.fst
    if let some (xs,i,d) := lookup? t then
      let a ← child xs
      unless ← isDefEq d (mkNatLit 0) do
        let b ← child d
        if let (.fixed l, .fixed r) := (a,b) then
          return .fixed (← mkAppM ``FixedBound.rowGet #[l,← bind i,r])
        return .varying (← mkAppM ``Change.rowGet #[← a.live,← bind i,← b.live])
      if let .varying _ := a then
        let after ← expose (xs.replaceFVar x (mkApp u x)) primitives
        if after.isAppOfArity ``List.set 4 then
          if (← isDefEq after.appFn!.appFn!.appArg! xs)
              && (← isDefEq after.appFn!.appArg! i)
              && (← isDefEq (i.replaceFVar x (mkApp u x)) (← mkAppM ``Nat.succ #[i])) then
            let store ← bind (← mkEqRefl after)
            let advance ← bind (← mkEqRefl (← mkAppM ``Nat.succ #[i]))
            return .fixed (← mkAppM ``Source.fixedGetNext
              #[u,← observation x xs,← bind i,← bind after.appArg!,store,advance])
      return ← a.left ``FixedBound.get ``Change.get #[← bind i]
    if t.isAppOf ``List.length then
      return ← (← child t.appArg!).left ``FixedBound.rowSize ``Change.rowSize
    if t.isAppOf ``List.set then
      let a ← child t.appFn!.appFn!.appArg!
      let b ← child t.appArg!
      if let (.fixed l, .fixed r) := (a, b) then
        return .fixed (← mkAppM ``FixedBound.rowSet #[l, ← bind t.appFn!.appArg!, r])
      return .varying (← mkAppM ``Change.rowSet #[← a.live,← bind t.appFn!.appArg!,← b.live])
    if let some (limit,le) ← Bounds.reduce? x t then
      return ← (← child limit).left ``FixedBound.of_le ``Change.under #[le]
    if t.isAppOf ``ite then
      let args := t.getAppArgs
      return ← Estimate.both ``FixedBound.choose ``Change.choose
        (← child args[3]!) (← child args[4]!) #[← bind args[1]!]
    if t.isAppOf ``Nat.succ then
      return ← (← child t.appArg!).plus (.fixed (← literal 1)) t
    if t.isAppOf ``Nat.pred then
      return ← (← child t.appArg!).left ``FixedBound.sub ``Change.sub #[← bind (mkNatLit 1)]
    if t.getAppNumArgs >= 2 then
      if t.isAppOf ``Min.min || t.isAppOf ``Nat.min then
        if let some (.fixed b) ← observing? (child t.appArg!) then
          return .fixed (← mkAppM ``FixedBound.minRight #[← bind t.appFn!.appArg!, b])
        if let some (.fixed a) ← observing? (child t.appFn!.appArg!) then
          return .fixed (← mkAppM ``FixedBound.minLeft #[a, ← bind t.appArg!])
      let a ← child t.appFn!.appArg!
      if t.isAppOf ``HSub.hSub || t.isAppOf ``Nat.sub then
        return ← a.left ``FixedBound.sub ``Change.sub #[← bind t.appArg!]
      let b ← child t.appArg!
      if t.isAppOf ``Prod.mk then return ← Estimate.both ``FixedBound.pair ``Change.pair a b
      if t.isAppOf ``HAdd.hAdd || t.isAppOf ``Nat.add then return ← a.plus b t
      if t.isAppOf ``HMul.hMul || t.isAppOf ``Nat.mul then
        if let (.fixed l,.fixed r) := (a,b) then
          return .fixed (← mkAppM ``FixedBound.mul #[l,r])
        throwError "a factor in {t} may depend on earlier results"
      if t.isAppOf ``Min.min || t.isAppOf ``Nat.min then
        return ← Estimate.both ``FixedBound.min ``Change.min a b
      if t.isAppOf ``Max.max || t.isAppOf ``Nat.max then
        return ← Estimate.both ``FixedBound.max ``Change.max a b
    throwError "no bound for the repeated expression {t}"

/-- Extract the closed `Envelope` denoted by a `Change` or `FixedBound` proof
without unfolding `Envelope.join` or referencing the state variable. -/
partial def extractEnvelope (e : Expr) : Option Expr := do
  let fn := e.getAppFn.constName?
  let some name := fn | failure
  let a := e.getAppArgs
  if name == ``unchanged || name == ``current || name == ``Source.stable ||
      name == ``Source.fixed || name == ``Source.fixedSize || name == ``Source.fixedGetNext ||
      name == ``Source.change || name == `MachineKit.Control.FixedBound.cleared then
    return mkConst ``Envelope.stable
  if name == ``FixedBound.literal then
    return mkApp (mkConst ``Envelope.linear) a.back!
  if name == ``FixedBound.change || name == ``FixedBound.fst || name == ``FixedBound.snd ||
      name == ``FixedBound.size || name == ``FixedBound.rowSize || name == ``FixedBound.minRight ||
      name == ``Change.fst || name == ``Change.snd || name == ``Change.size ||
      name == ``Change.rowSize then
    return ← extractEnvelope a.back!
  if name == ``FixedBound.sub || name == ``FixedBound.get || name == ``FixedBound.of_le ||
      name == ``FixedBound.minLeft || name == ``Change.sub || name == ``Change.get ||
      name == ``Change.under then
    return ← extractEnvelope a[a.size - 2]!
  if name == ``FixedBound.pair || name == ``FixedBound.min || name == ``FixedBound.max ||
      name == ``FixedBound.choose || name == ``Change.pair || name == ``Change.min ||
      name == ``Change.max || name == ``Change.choose then
    let l ← extractEnvelope a[a.size - 2]!
    let r ← extractEnvelope a.back!
    return mkApp2 (mkConst ``Envelope.join) l r
  if name == ``FixedBound.set || name == ``FixedBound.getD || name == ``FixedBound.rowGet ||
      name == ``FixedBound.rowSet || name == ``Change.set || name == ``Change.rowGet ||
      name == ``Change.rowSet then
    let l ← extractEnvelope a[a.size - 3]!
    let r ← extractEnvelope a.back!
    return mkApp2 (mkConst ``Envelope.join) l r
  if name == ``FixedBound.add || name == ``Change.addFixed then
    let l ← extractEnvelope a[a.size - 2]!
    let r ← extractEnvelope a.back!
    return mkApp2 (mkConst ``Envelope.thenDo) (mkApp2 (mkConst ``Envelope.join) l r)
      (mkConst ``Envelope.plus)
  if name == ``FixedBound.addChange then
    let l ← extractEnvelope a[a.size - 2]!
    let r ← extractEnvelope a.back!
    return mkApp2 (mkConst ``Envelope.thenDo) (mkApp2 (mkConst ``Envelope.join) r l)
      (mkConst ``Envelope.plus)
  if name == ``FixedBound.mul then
    let l ← extractEnvelope a[a.size - 2]!
    let r ← extractEnvelope a.back!
    return mkApp2 (mkConst ``Envelope.thenDo) (mkApp2 (mkConst ``Envelope.join) l r)
      (mkConst ``Envelope.square)
  failure

/-- Reuse proofs of fixed observations, including untouched portions
of updated arrays, in other analyses of the same loop. -/
def fixedOf? (u x term : Expr) : MetaM (Option Expr) := do
  if let some (.fixed h) ← observing? (estimate u x term) then return some h
  return none

/-- Analyze an expression in any supplied fixed-field context. -/
def changeOf (u x term : Expr) : MetaM Expr := do
  (← estimate u x term).live

/-- Calculate a functional description of a straight-line region, including
the crossing of boundaries between independently written components. -/
partial def computes (p : Expr) : MetaM Expr := do
  profileitM Exception "QuoteChanges.computes" (← getOptions) do
    let t ← expose p [``Kernel.act, ``Kernel.thenDo, ``Kernel.first, ``Kernel.second, ``Kernel.branch]
    if t.isAppOf ``Kernel.act then return ← mkAppM ``Kernel.Computes.action #[t.appArg!]
    if t.isAppOf ``Kernel.first || t.isAppOf ``Kernel.second then
      let op := if t.isAppOf ``Kernel.first then ``Kernel.Computes.first else ``Kernel.Computes.second
      return ← mkAppM op #[← computes t.appFn!.appArg!,t.appArg!]
    if t.isAppOf ``Kernel.thenDo then
      return ← mkAppM ``Kernel.Computes.thenDo
        #[← computes t.appFn!.appArg!,← computes t.appArg!]
    if t.isAppOf ``Kernel.branch then
      return ← mkAppM ``Kernel.Computes.branch
        #[t.appFn!.appFn!.appArg!,← computes t.appFn!.appArg!,← computes t.appArg!]
    throwError "no functional summary of {p}"

/-- The net growth of a loop iteration may be smaller than the growth
needed by any intermediate step or scratch value. -/
def drift (p : Expr) : MetaM Expr := do
  profileitM Exception "QuoteChanges.drift" (← getOptions) do
    let summary ← computes p
    let u := (← inferType summary).appArg!
    let A ← shape (← whnf (← inferType u)).bindingDomain!
    withLocalDeclD `input A fun x => do
      let t ← normalize (mkApp u x)
      let bound ← estimate u x t
      mkAppM ``Drift.ofComputes #[summary, ← bound.live]

private theorem capLT {a b : Nat} (h : a < b) : a = min a b :=
  (min_eq_left (Nat.le_of_lt h)).symm

private theorem capLE {a b : Nat} (h : a ≤ b) : a = min a b :=
  (min_eq_left h).symm

def guardBound (g : Expr) : MetaM Name := do
  if g.isAppOf ``LT.lt || g.isAppOf ``Nat.lt then return ``capLT
  if g.isAppOf ``LE.le || g.isAppOf ``Nat.le then return ``capLE
  throwError "no numeric upper bound in {g}"

/-- Analyze the net effect only on iterations allowed by the guard.
The equality under that guard is a proof about the source update, so
the extra minimum in the analysis adds no instructions. -/
def driftDuring (guard p : Expr) : MetaM Expr := do
  let summary ← computes p
  let u := (← inferType summary).appArg!
  let A ← shape (← whnf (← inferType u)).bindingDomain!
  withLocalDeclD `input A fun x => do
    let g ← normalize (mkApp guard x)
    let op ← guardBound g
    let t ← normalize (mkApp u x)
    let left := g.appFn!.appArg!
    let body ← kabstract t left
    let ctx := Lean.mkLambda `index .default (mkConst ``Nat) body
    let clipped ← mkAppM ``Min.min #[left,g.appArg!]
    let step := body.instantiate1 clipped
    let v ← mkLambdaFVars #[x] step
    let eq ← withLocalDeclD `valid g fun hg => do
      mkLambdaFVars #[x,hg] (← mkCongrArg ctx (← mkAppM op #[hg]))
    let inside ← mkAppM ``Kernel.Computes.during #[summary,guard,v,eq]
    let bound ← estimate v x step
    mkAppM ``Drift.ofComputes #[inside, ← bound.live]

end Quote
end MachineKit.Control
