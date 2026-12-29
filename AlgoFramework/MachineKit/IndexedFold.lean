import Engine.DomainStages
import MachineKit.BuildStages
import Engine.InclusionList
import Engine.InclusionChoice
import MachineKit.FiniteIteration
import MachineKit.FieldLayout
import MachineKit.TailIteration

/-! Representation by commuting squares for folds over families selected
by the input. The step proof quantifies over the original types. -/
namespace MachineKit.Control.Quote.IndexedFold
open Lean Meta Engine

/-- A predicate can use a computed value shared by several tests.
Keep its decision procedure under the same binder as the predicate. -/
instance bindDecision {A : Type} (a : A) (q : A → Prop) [d : DecidablePred q] :
    Decidable (bindValue a q) := d a

attribute [source_size] Inclusion.encode_domain Inclusion.via_encode
  Inclusion.length_family Inclusion.length_members

@[source_size] private theorem putPair {A X B Y : Type} (a : Inclusion A X)
    (b : Inclusion B Y) (x : A × B) : (a.pair b).encode x =
      (a.encode x.1, b.encode x.2) := rfl

@[source_size] private theorem putSigma {A X Y : Type} {V : A → Type} (a : Inclusion A X)
    (b : ∀ i, Inclusion (V i) Y) (x : Sigma V) : (a.sigma b).encode x =
      (a.encode x.1, (b x.1).encode x.2) := rfl

@[source_size] private theorem putList {A X : Type} (a : Inclusion A X) (xs : List A) :
    a.list.encode xs = xs.map a.encode := rfl

@[source_size] private theorem flattenedSize {A X : Type} (a : Inclusion A X)
    (rows : List (List A)) :
    (rows.map a.list.encode).flatten.length = rows.flatten.length :=
  (congrArg List.length (a.listFlatten rows).symm).trans (a.listLength rows.flatten).symm

@[source_size] private theorem putSame {A : Type} (a : A) :
    (Inclusion.id A).encode a = a := rfl

/-- Natural range indices already have the identity scalar representation. -/
private theorem naturalRange (n : Nat) :
    (Inclusion.id Nat).list.encode (List.range n) = List.range n :=
  List.map_id _

/-- Keep componentwise reads, updates and whole-vector observations
on the same two-column representation, including inside nested folds. -/
def signedColumns (n : Nat) : Inclusion (Fin n → Int) (List Nat × List Nat) :=
  let d := Domain.columns n Signed.domain
  ⟨d.encode,d.encode_injective⟩

private partial def embedding (type : Expr) : MetaM Expr := do
  let t ← whnf type
  if ← isScalarLeaf t then return ← mkAppM ``Inclusion.id #[type]
  if t.isConstOf ``Int then
    let v := mkConst ``Signed.domain
    let pack ← withLocalDeclD `z t fun z => do
      mkLambdaFVars #[z] (← mkAppM ``Prod.mk
        #[mkApp (mkConst ``Signed.pos) z,mkApp (mkConst ``Signed.neg) z])
    let raw ← mkAppM ``Inclusion.id #[(← inferType v).appArg!]
    return ← mkAppM ``Inclusion.via #[pack,← mkAppM ``Domain.decode #[v],
      ← mkAppM ``Domain.left #[v],raw]
  if t.isAppOfArity ``Sigma 2 then
    let tag ← embedding t.appFn!.appArg!
    let fields ← withLocalDeclD `key t.appFn!.appArg! fun i =>
      do mkLambdaFVars #[i] (← embedding (mkApp t.appArg! i))
    return ← mkAppOptM ``Inclusion.sigma
      #[none, none, none, some t.appArg!, some tag, some fields]
  if t.isAppOfArity ``Prod 2 then
    return ← mkAppM ``Inclusion.pair #[← embedding t.appFn!.appArg!,← embedding t.appArg!]
  if t.isAppOfArity ``List 1 then
    return ← mkAppM ``Inclusion.list #[← embedding t.appArg!]
  if t.isAppOfArity ``Option 1 then
    return ← mkAppM ``Inclusion.option #[← embedding t.appArg!]
  if t.isAppOfArity ``Fin 1 then return ← mkAppM ``Inclusion.index #[t.appArg!]
  if t.isAppOfArity ``Finset 1 then
    let I ← whnf t.appArg!
    if I.isAppOf ``Fin then return ← mkAppM ``Inclusion.members #[I.appArg!]
  if t.isForall && !t.bindingBody!.hasLooseBVars then
    let j ← whnf t.bindingDomain!
    if j.isAppOfArity ``Fin 1 then
      if (← whnf t.bindingBody!).isConstOf ``Int then
        return ← mkAppM ``signedColumns #[j.appArg!]
      let d ← embedding t.bindingBody!
      if d.isAppOf ``Inclusion.id then
        return ← mkAppOptM ``Inclusion.coords #[some j.appArg!,some t.bindingBody!,none]
      return ← mkAppM ``Inclusion.family #[j.appArg!,d]
  if let some name := t.getAppFn.constName? then
    if isStructure (← getEnv) name && name != ``Subtype then
      if let some v ← observing? (Layout.split t) then
        return ← mkAppM ``Inclusion.via #[v.pack,v.unpack,v.left,← embedding v.type]
  mkAppM ``Inclusion.id #[type]

/-- Open a record when its layout depends on an earlier field or
contains finite indices. Ordinary records retain their usual layout. -/
def needed (A : Expr) : MetaM Bool := do
  let t ← whnf A
  if t.isAppOf ``Sigma then return true
  let some n := t.getAppFn.constName? | return false
  if n == ``Prod || !isStructure (← getEnv) n then return false
  let some v ← observing? (Layout.split t) | return false
  return (v.type.find? (fun e => e.isConstOf ``Sigma || e.isConstOf ``Fin)).isSome

private def select (a : Expr) (right : Bool) : MetaM Expr := do
  let a := a.headBeta
  if a.isAppOfArity ``Prod.mk 4 || a.isAppOfArity ``Sigma.mk 4 then
    return if right then a.appArg! else a.appFn!.appArg!
  let sigma := (← whnf (← inferType a)).isAppOf ``Sigma
  let name := if sigma then (if right then ``Sigma.snd else ``Sigma.fst)
    else if right then ``Prod.snd else ``Prod.fst
  mkAppM name #[a]

-- Expose product fields independently. An opaque embedding need
-- never be inverted.
private partial def image (d a : Expr) : MetaM Expr := do
  if d.isAppOf ``Inclusion.via then
    return ← image d.appArg! (mkApp d.getAppArgs[3]! a).headBeta
  if d.isAppOf ``Inclusion.sigma || d.isAppOf ``Inclusion.pair then
    let i ← select a false
    let right := if d.isAppOf ``Inclusion.sigma then (mkApp d.appArg! i).headBeta else d.appArg!
    return ← mkAppM ``Prod.mk #[← image d.appFn!.appArg! i,← image right (← select a true)]
  if d.isAppOf ``signedColumns then
    let some v ← SignedColumns.represent? a | failure
    return v
  if d.isAppOf ``Inclusion.id then return a.headBeta
  if d.isAppOf ``Inclusion.index then return ← mkAppM ``Fin.val #[a]
  if d.isAppOf ``Inclusion.coords then return ← mkAppM ``Coordinates.materialize #[a]
  mkAppM ``Inclusion.encode #[d,a]

private partial def replaceImage (src dst body : Expr) : MetaM Expr := do
  if src.isAppOfArity ``Prod.mk 4 then
    -- Dependent fields mention earlier indices in their types.
    -- Abstract them before abstracting those indices.
    let body ← replaceImage src.appArg! (← select dst true) body
    return ← replaceImage src.appFn!.appArg! (← select dst false) body
  let body := (← kabstract body src).instantiate1 dst
  -- Lean may expose a record field as either its named projection or
  -- a primitive projection. Both must use the same represented value.
  if let some name := src.getAppFn.constName? then
    if let some p := (← getEnv).getProjectionFnInfo? name then
      if src.getAppNumArgs == p.numParams + 1 then
        let ty ← whnf (← inferType src.appArg!)
        if let some record := ty.getAppFn.constName? then
          let raw := mkProj record p.i src.appArg!
          if ← isDefEq raw src then return (← kabstract body raw).instantiate1 dst
  return body

private def abstractImage (d x y body : Expr) : MetaM Expr := do
  let value ← replaceImage (← image d x) y body
  if value.containsFVar x.fvarId! then
    throwError "the operation {value} still refers to an index of the source type"
  return value

private def copy (a : Expr) : MetaM (Expr × Expr) := do return (a,← mkEqRefl a)

private def listLaw? (n : Name) : Option (Name × Nat) :=
  [(``List.set,``Inclusion.listSet,3), (``List.reverse,``Inclusion.listReverse,1),
   (``List.tail,``Inclusion.listTail,1), (``List.take,``Inclusion.listTake,2),
   (``List.drop,``Inclusion.listDrop,2), (``List.replicate,``Inclusion.listReplicate,2),
   (``List.flatten,``Inclusion.listFlatten,1), (``List.append,``Inclusion.listAppend,2),
   (``HAppend.hAppend,``Inclusion.listAppend,2)].lookup n

private def reads : List Name :=
  [``List.reverse, ``List.tail, ``List.take, ``List.drop, ``List.flatten,
   ``List.append, ``HAppend.hAppend, ``List.headD, ``List.filterMap,
   ``GetElem?.getElem?, ``Option.some, ``Option.none, ``Option.map,
   ``Option.isSome, ``Option.isNone, ``Eq, ``Ne, ``Not, ``LT.lt, ``LE.le, ``And, ``Or]

private def heads : List Name :=
  SignedColumns.heads ++ reads ++
  [``List.cons, ``List.nil, ``Nat.iterate, ``List.foldl, ``List.foldr,
   ``List.map, ``List.range, ``List.replicate,
   ``Function.update, ``Sigma.fst, ``Sigma.snd, ``Bool.not, ``Bool.and, ``Bool.or,
   ``Fin.val, ``Coordinates.materialize, ``Inclusion.encode,
   ``Finset.sum, ``Membership.mem, ``Decidable.decide, ``Finset.filter, ``Finset.univ,
   ``Singleton.singleton, ``EmptyCollection.emptyCollection, ``Insert.insert,
   ``Finset.erase] ++ primitives

private theorem choice {A X : Type} (d : Inclusion A X) (p : Prop) [Decidable p] (a b : A) :
    d.encode (if p then a else b) = if p then d.encode a else d.encode b := by
  split <;> rfl

-- Follow projections exposed by an abbreviation without moving the
-- abstraction site inside it. The caller must still be able to replace
-- the visible application in every field of the result.
private partial def producesFields (value : Expr) : MetaM Bool := do
  let src ← expose value heads
  if src.isAppOfArity ``ite 5 || src.isAppOfArity ``Nat.iterate 4 ||
      src.isAppOfArity ``List.foldl 5 || src.isAppOfArity ``List.foldr 5 then
    return true
  if let some (_,base) := part? src then return ← producesFields base
  return false

-- Detect the producer before a projection hides it. Treat the result
-- as one value, even when several output fields use different views.
private def projected? (e : Expr) : MetaM (Option Expr) := do
  let env ← getEnv
  let candidate := fun a => !a.hasLooseBVars && a.hasFVar && a.isApp
  let some field := e.find? (fun t =>
    if let .proj _ _ b := t then candidate b
    else if let some n := t.getAppFn.constName? then
      if let some info := env.getProjectionFnInfo? n then
        t.getAppNumArgs == info.numParams + 1 && candidate t.appArg!
      else false
    else false) | return none
  let mut base := if let .proj _ _ b := field then b else field.appArg!
  repeat
    if (part? base).isNone then
      if ← producesFields base then return some base
    if let .proj _ _ b := base then
      base := b
      continue
    let some name := base.getAppFn.constName? | break
    let some info := env.getProjectionFnInfo? name | break
    unless base.getAppNumArgs == info.numParams + 1 do break
    base := base.appArg!
  return none

-- Inspect the guard first. Do not hoist work out of either arm of a
-- conditional or move a computation across a binder it depends on.
private partial def nestedCall? (t : Expr) : MetaM (Option Expr) := do
  if !t.hasFVar then return none
  if t.isLambda then return ← nestedCall? t.bindingBody!
  let args := t.getAppArgs
  let ys := if t.isAppOfArity ``ite 5 then #[args[1]!] else args
  for arg in ys do
    if !arg.hasFVar then continue
    if arg.isApp && !arg.hasLooseBVars then
      let ty ← whnf (← inferType arg)
      if ty.isForall || (ty.isSort && ty != mkSort .zero) then continue
      let s ← expose arg heads
      if s.isAppOfArity ``List.foldl 5 || s.isAppOfArity ``List.foldr 5 ||
          s.isAppOfArity ``Nat.iterate 4 || s.isAppOfArity ``List.filterMap 4 then
        return some arg
      if let some (_,z) := part? s then
        let b ← expose z heads
        if b.isAppOfArity ``Nat.iterate 4 || b.isAppOfArity ``List.foldl 5 ||
            b.isAppOfArity ``List.foldr 5 then return some arg
    if let some op ← nestedCall? arg then return some op
  return none

-- In a call like f (g x) the argument may also occur in a sibling
-- expression. Bind g before f so that all uses refer to one value.
private partial def argumentsFirst (call : Expr) : MetaM Expr := do
  if let some arg ← nestedCall? call then return ← argumentsFirst arg
  return call

-- Each represented operation has a local equation. Combine the
-- equalities for its operands by congruence.
private def operands (law : Expr) (arity : Nat)
    (compile : Expr → Expr → MetaM (Expr × Expr)) : MetaM (Expr × Expr) := do
  let rhs := (← inferType law).appArg!
  let args := rhs.getAppArgs
  let mut v := mkAppN rhs.getAppFn (args.extract 0 (args.size - arity))
  let mut h ← mkEqRefl v
  for a in args.extract (args.size - arity) args.size do
    let (y,p) ← if a.isAppOfArity ``Inclusion.encode 4 then
        compile a.appFn!.appArg! a.appArg!
      else do compile (← mkAppM ``Inclusion.id #[← inferType a]) a
    h ← mkCongr h p
    v := mkApp v y
  return (v,← mkEqTrans law h)

private def readLaw? (d t : Expr) : MetaM (Option (Expr × Nat)) := do
  let some n := t.getAppFn.constName? | return none
  let args := t.getAppArgs
  let apply := fun (law : Name) (item : Expr) (k : Nat) => do
    let h ← mkAppM law (#[item] ++ args.extract (args.size-k) args.size)
    return some (h,k)
  if d.isAppOf ``Inclusion.list then
    if let some (law,k) := listLaw? n then return ← apply law d.appArg! k
  if n == ``GetElem?.getElem? && d.isAppOf ``Inclusion.option then
    return ← apply ``Inclusion.listRead d.appArg! 2
  if n == ``List.getD then return ← apply ``Inclusion.listGetD d 3
  if n == ``List.headD then return ← apply ``Inclusion.listHeadD d 2
  if n == ``Option.getD then return ← apply ``Inclusion.optionDefault d 2
  unless d.isAppOf ``Inclusion.id do return none
  if n == ``List.length || n == ``Option.isNone || n == ``Option.isSome then
    let ty ← whnf (← inferType t.appArg!)
    let op := if n == ``List.length then ``Inclusion.listLength
      else if n == ``Option.isNone then ``Inclusion.optionIsNone else ``Inclusion.optionIsSome
    return ← apply op (← embedding ty.appArg!) 1
  if n == ``Eq || n == ``Ne then
    let item ← embedding args[0]!
    if !item.isAppOf ``Inclusion.id then
      return ← apply (if n == ``Eq then ``Inclusion.equal else ``Inclusion.different) item 2
  return none

private theorem decide_congr (p q : Prop) [Decidable p] [Decidable q] (h : p = q) :
    decide p = decide q := by
  by_cases hp : p <;> simp [← h,hp]

-- Lower a mathematical expression and produce a proof that its image
-- equals the resulting expression. Binders are processed one at a time.
private partial def lower (d value : Expr) : MetaM (Expr × Expr) := do
  if let some eq ← TailIteration.translate? value heads then
    let (v,h) ← lower d (← inferType eq).appArg!
    let encoder ← mkAppM ``Inclusion.encode #[d]
    return (v,← mkEqTrans (← mkCongrArg encoder eq) h)
  let t ← expose value heads
  let t ← if t.isAppOfArity ``ite 5 then Core.betaReduce t else pure t
  let op ← projected? t
  if let some producer ← (if op.isSome then pure op else nestedCall? t) then
    let producer ← argumentsFirst producer
    let A ← inferType producer
    let rep ← embedding A
    let (made,first) ← lower rep producer
    return ← withLocalDeclD `result A fun y => do
      withLocalDeclD `view (← inferType rep).appArg! fun v => do
        let next := (← kabstract t producer).instantiate1 y
        let (value,h) ← lower d next
        let g ← mkLambdaFVars #[v] (← abstractImage rep y v value)
        let last ← mkCongrArg g first
        -- A projected result remains a projection. Otherwise retain the
        -- binder across input substitution and representation changes.
        -- Keep a proposition and its Decidable evidence in lockstep.
        -- Only data can be the runtime result of a shared operation.
        let result ← if ← isProp value then
            pure (mkApp g made).headBeta
          else if (part? g.bindingBody!).isSome || g.bindingBody!.isBVar then
            pure (mkApp g made)
          else mkAppM ``bindValue #[made,g]
        return (result,← mkEqTrans (h.replaceFVar y producer) last)
  if t.isAppOfArity ``ite 5 then
    let a := t.getAppArgs
    let h ← mkAppOptM ``choice #[none,none,some d,some a[1]!,some a[2]!,some a[3]!,some a[4]!]
    let (p,hp) ← lower (← mkAppM ``Inclusion.id #[mkSort .zero]) a[1]!
    let (l,hl) ← lower d a[3]!
    let (r,hr) ← lower d a[4]!
    let out ← mkAppM ``ite #[p,l,r]
    let branch ← mkAppOptM ``if_congr #[none,some a[1]!,some p,some a[2]!,
      some out.getAppArgs[2]!,none,none,none,none,
      some (← mkAppM ``iff_of_eq #[hp]),some hl,some hr]
    return (out, ← mkEqTrans h branch)
  if t.isAppOfArity ``Fin.val 2 then
    return ← lower (← mkAppM ``Inclusion.index #[t.appFn!.appArg!]) t.appArg!
  if let some (eq,k) ← readLaw? d t then return ← operands eq k lower
  if d.isAppOf ``Inclusion.option then
    if t.isAppOfArity ``Option.none 1 then
      let X := (← inferType d.appArg!).appArg!
      return ← copy (← mkAppOptM ``Option.none #[some X])
    if t.isAppOfArity ``Option.some 2 then
      let (a,h) ← lower d.appArg! t.appArg!
      let out ← mkAppM ``Option.some #[a]
      return (out, ← mkCongrArg out.appFn! h)
  if t.isAppOfArity ``Decidable.decide 2 then
    let (p,h) ← lower (← mkAppM ``Inclusion.id #[mkSort .zero]) t.appFn!.appArg!
    let out ← mkDecide p
    let law ← mkAppOptM ``decide_congr #[some t.appFn!.appArg!,some p,
      some t.appArg!,some out.appArg!,some h]
    return (out,law)
  if d.isAppOf ``Inclusion.id then
    let ops := [``Nat.add,``Nat.sub,``Nat.mul,``Nat.div,``Nat.mod,``Nat.min,``Nat.max,
      ``HAdd.hAdd,``HSub.hSub,``HMul.hMul,``HDiv.hDiv,``HMod.hMod,``Min.min,``Max.max,
      ``LT.lt,``LE.le,``Eq,``Ne,``And,``Or,``Bool.and,``Bool.or]
    if ops.any t.isAppOf then
      unless (← whnf (← inferType t.appArg!)).isConstOf ``Int do
        return ← operands (← mkEqRefl t) 2 lower
    if [``Nat.succ,``Nat.pred,``Not,``Bool.not].any t.isAppOf then
      return ← operands (← mkEqRefl t) 1 lower
  if (t.isAppOfArity ``Option.map 4 && d.isAppOf ``Inclusion.option) ||
      (t.isAppOfArity ``List.filterMap 4 && d.isAppOf ``Inclusion.list) then
    let filter := t.isAppOf ``List.filterMap
    let f := t.appFn!.appArg!
    let data := t.appArg!
    let A := (← whnf (← inferType data)).appArg!
    let item ← embedding A
    let out ← if filter then mkAppM ``Inclusion.option #[d.appArg!] else pure d.appArg!
    let source ← mkAppM (if filter then ``Inclusion.list else ``Inclusion.option) #[item]
    let (xs,hxs) ← lower source data
    let (run,move) ← withLocalDeclD `entry A fun a => do
      withLocalDeclD `value (← inferType item).appArg! fun v => do
        let (next,h) ← lower out (mkApp f a)
        return (← mkLambdaFVars #[v] (← abstractImage item a v next), ← mkLambdaFVars #[a] h)
    let law ← mkAppM (if filter then ``Inclusion.filterMap else ``Inclusion.optionMap)
      #[item,d.appArg!,f,run,move,data]
    let target ← mkAppM (if filter then ``List.filterMap else ``Option.map) #[run,xs]
    return (target,← mkEqTrans law (← mkCongrArg target.appFn! hxs))
  if t.isAppOfArity ``Coordinates.materialize 3 && d.isAppOf ``Inclusion.id then
    return ← lower (← embedding (← inferType t.appArg!)) t.appArg!
  if t.isAppOfArity ``Nat.iterate 4 then
    let step := t.appFn!.appFn!.appArg!
    let ticks := t.appFn!.appArg!
    let init := t.appArg!
    let (start,hs) ← lower d init
    let (n,hn) ← lower (← mkAppM ``Inclusion.id #[mkConst ``Nat]) ticks
    let (run,move) ← withLocalDeclD `state (← inferType init) fun s => do
      withLocalDeclD `stored (← inferType d).appArg! fun u => do
        let (next,h) ← lower d (mkApp step s)
        return (← mkLambdaFVars #[u] (← abstractImage d s u next), ← mkLambdaFVars #[s] h)
    let law ← mkAppM ``Inclusion.iterate #[d,step,run,move,ticks,init]
    let iter ← mkAppM ``Nat.iterate #[run,n]
    let h ← mkCongr (← mkCongrArg iter.appFn! hn) hs
    return (mkApp iter start,← mkEqTrans law h)
  if t.isAppOfArity ``List.map 4 && (d.isAppOf ``Inclusion.list || d.isAppOf ``Inclusion.id) then
    let f := t.appFn!.appArg!
    let items := t.appArg!
    let A := (← whnf (← inferType items)).appArg!
    let item ← embedding A
    let result ← if d.isAppOf ``Inclusion.list then pure d.appArg! else
      mkAppM ``Inclusion.id #[(← whnf (← inferType t)).appArg!]
    let (xs,hxs) ← lower (← mkAppM ``Inclusion.list #[item]) items
    let (run,move) ← withLocalDeclD `entry A fun a => do
      withLocalDeclD `value (← inferType item).appArg! fun v => do
        let (next,h) ← lower result (mkApp f a)
        return (← mkLambdaFVars #[v] (← abstractImage item a v next), ← mkLambdaFVars #[a] h)
    let law ← if d.isAppOf ``Inclusion.list then
        mkAppM ``Inclusion.map #[item,result,f,run,move,items]
      else mkAppM ``Inclusion.mapResult #[item,f,run,move,items]
    let out ← mkAppM ``List.map #[run,xs]
    return (out,← mkEqTrans law (← mkCongrArg out.appFn! hxs))
  if t.isAppOfArity ``List.foldl 5 || t.isAppOfArity ``List.foldr 5 then
    let right := t.isAppOf ``List.foldr
    let step := t.appFn!.appFn!.appArg!
    let init := t.appFn!.appArg!
    let items := t.appArg!
    let A ← inferType init
    let B := (← whnf (← inferType items)).appArg!
    let item ← embedding B
    let (start,hs) ← lower d init
    let (xs,hxs) ← lower (← mkAppM ``Inclusion.list #[item]) items
    let (run,applyStep,move) ← withLocalDeclD `state A fun s =>
      withLocalDeclD `entry B fun b => do
      withLocalDeclD `stored (← inferType d).appArg! fun u => do
      withLocalDeclD `value (← inferType item).appArg! fun v => do
        let (next,h) ← lower d (if right then mkApp2 step b s else mkApp2 step s b)
        let raw ← abstractImage d s u (← abstractImage item b v next)
        let run ← mkLambdaFVars #[u,v] raw
        if right then
          return (run, ← mkLambdaFVars #[v,u] raw, ← mkLambdaFVars #[b,s] h)
        return (run,run, ← mkLambdaFVars #[s,b] h)
    let kind := if right then ``Inclusion.foldRight else ``Inclusion.fold
    let law ← mkAppM kind #[d,item,step,applyStep,move,init,items]
    let (xs,hxs) ← if right then do
        let rev ← mkAppM ``List.reverse #[xs]
        pure (rev, ← mkCongrArg rev.appFn! hxs)
      else pure (xs,hxs)
    let out ← mkAppM ``List.foldl #[run,start,xs]
    let h ← mkCongr (← mkCongrArg out.appFn!.appFn! hs) hxs
    return (out,← mkEqTrans law h)
  if let some (right,base) := part? t then
    let src ← expose base heads
    if src.isAppOf ``List.foldl || src.isAppOf ``Nat.iterate ||
        src.isAppOf ``Option.getD || src.isAppOf ``List.getD || src.isAppOf ``List.headD ||
        src.isAppOf ``ite then
      let (b,h) ← lower (← embedding (← inferType base)) src
      let part ← select b right
      return (part,← mkCongrArg part.appFn! h)
  if d.isAppOf ``Inclusion.coords && t.isLambda && t.bindingBody!.hasLooseBVars then
    let n := (← whnf t.bindingDomain!).appArg!
    let (g,h) ← withLocalDeclD `i t.bindingDomain! fun i =>
      withLocalDeclD `index (mkConst ``Nat) fun j => do
        let (v,p) ← lower (← mkAppM ``Inclusion.id #[← inferType (mkApp t i)]) (mkApp t i)
        let body ← abstractImage (← mkAppM ``Inclusion.index #[n]) i j v
        return (← mkLambdaFVars #[j] body,← mkLambdaFVars #[i] p)
    let law ← mkAppOptM ``Coordinates.materialize_eq #[none,none,none,some t,some g,some h]
    return ((← inferType law).appArg!,law)
  if d.isAppOf ``Inclusion.members then
    let mut laws : SimpTheorems := {}
    for k in [``Inclusion.members_empty,``Inclusion.members_univ,``Inclusion.members_singleton,
        ``Inclusion.members_insert,``Inclusion.members_erase,
        ``Inclusion.members_filter] do
      laws ← laws.addConst k
    if t.isAppOf ``Finset.filter && !t.appArg!.isAppOf ``Finset.univ then
      laws ← laws.addConst ``Inclusion.members_filter_set
    let ctx ← Simp.mkContext {failIfUnchanged := false} #[laws]
    let (r,_) ← simp (← image d t) ctx
    if let some h := r.proof? then
      let (v,proof) ← if r.expr.isAppOf ``Coordinates.materialize then
          lower (← embedding (← inferType r.expr.appArg!)) r.expr.appArg!
        else Families.lowerValue r.expr
      return (v,← mkEqTrans h proof)
  if d.isAppOf ``Inclusion.via then
    return ← lower d.appArg! (mkApp d.getAppArgs[3]! t).headBeta
  if d.isAppOf ``Inclusion.id && t.isAppOf ``Prod.mk then
    let a := t.appFn!.appArg!
    let b := t.appArg!
    let (l,hl) ← lower (← mkAppM ``Inclusion.id #[← inferType a]) a
    let (r,hr) ← lower (← mkAppM ``Inclusion.id #[← inferType b]) b
    let out ← mkAppM ``Prod.mk #[l,r]
    return (out,← mkCongr (← mkCongrArg out.appFn!.appFn! hl) hr)
  if d.isAppOf ``Inclusion.pair && t.isAppOf ``Prod.mk then
    let (a,ha) ← lower d.appFn!.appArg! t.appFn!.appArg!
    let (b,hb) ← lower d.appArg! t.appArg!
    let out ← mkAppM ``Prod.mk #[a,b]
    return (out,← mkCongr (← mkCongrArg out.appFn!.appFn! ha) hb)
  if d.isAppOf ``Inclusion.list then
    if t.isAppOf ``List.range && d.appArg!.isAppOf ``Inclusion.id then
      let eq ← mkAppM ``naturalRange #[t.appArg!]
      return ← operands eq 1 lower
    if t.isAppOf ``List.nil then
      return ← copy (← mkListLit (← inferType d.appArg!).appArg! [])
    if t.isAppOf ``List.cons then
      let (a,ha) ← lower d.appArg! t.appFn!.appArg!
      let (b,hb) ← lower d t.appArg!
      let out ← mkAppM ``List.cons #[a,b]
      return (out,← mkCongr (← mkCongrArg out.appFn!.appFn! ha) hb)
    return ← copy (← image d t)
  if d.isAppOf ``signedColumns then return ← Families.lowerValue (← image d t)
  if d.isAppOf ``Inclusion.coords || d.isAppOf ``Inclusion.id || d.isAppOf ``Inclusion.index then
    return ← Families.lowerValue (← image d t)
  copy (← image d t)

/-- Stage a family into a uniform function. The returned certificate
only requires an implementation of the latter. -/
def present (f : Expr) : MetaM (Expr × Expr) := do
  let A := (← whnf (← inferType f)).bindingDomain!
  let input ← embedding A
  withLocalDeclD `source A fun x => do
    withLocalDeclD `stored (← inferType input).appArg! fun y => do
      let expr := (mkApp f x).headBeta
      let (value,h) ← if expr.isAppOfArity ``Inclusion.encode 4 then
          lower expr.appFn!.appArg! expr.appArg!
        else do lower (← mkAppM ``Inclusion.id #[← inferType expr]) expr
      let lowered ← mkLambdaFVars #[y] (← abstractImage input x y value)
      let law ← mkLambdaFVars #[x] h
      let agreement ← mkAppOptM ``Inclusion.presents #[none,none,none,
        some (← Layout.inhabitant A),some input,some f,some lowered,some law]
      return (lowered,← Build.evidence `indexedInput agreement)

def derive (f post proof : Expr) : MetaM Expr := do
  let (_,h) ← present f
  mkAppM ``Domain.Presents.solves #[h,post,proof]

end MachineKit.Control.Quote.IndexedFold
