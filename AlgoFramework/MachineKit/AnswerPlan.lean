import Engine.Inclusion
import MachineKit.TableViews

/-! A family of domains presents input-dependent mathematical results in
one uniform type. The published specification includes validity of that
presentation and the original theorem applied to the decoded value. -/
namespace MachineKit.Control.Quote.AnswerPlan
open Lean Meta Engine

private theorem present {A B : Type} {V : A → Type}
    (f : ∀ x, V x) (d : ∀ x, Domain (V x) B)
    (post : ∀ x, V x → Prop) (h : ∀ x, post x (f x)) :
    ∀ x, (d x).reports (post x) ((d x).encode (f x)) :=
  fun x => ((d x).reports_encode _ _).mpr (h x)

/-- A mathematical function with a proof of its pointwise postcondition. -/
structure Statement where
  fn : Expr
  post : Expr
  proof : Expr

-- Build the entire embedding before choosing an inverse. There may be
-- no inhabitant at an intermediate type such as Fin 0.
private partial def inclusion (x V : Expr) : MetaM Expr := do
  let t ← whnf V
  if t.isAppOfArity ``Fin 1 then
    return ← mkAppM ``Inclusion.index #[t.appArg!]
  if t.isAppOfArity ``Prod 2 then
    return ← mkAppM ``Inclusion.pair
      #[← inclusion x t.appFn!.appArg!, ← inclusion x t.appArg!]
  if t.isAppOfArity ``List 1 then
    return ← mkAppM ``Inclusion.list #[← inclusion x t.appArg!]
  if t.isAppOfArity ``Option 1 then
    return ← mkAppM ``Inclusion.option #[← inclusion x t.appArg!]
  if t.containsFVar x.fvarId! then
    throwError "provide a representation for the field {V}"
  mkAppM ``Inclusion.id #[V]

-- A product can have any number of fields with different
-- input-dependent dimensions.
private partial def domain (x V : Expr) : MetaM Expr := do
  let t ← whnf V
  if let some d ← TableViews.domain? t then return d
  if let some d ← SignedColumns.domain? t then return d
  if t.isAppOfArity ``Prod 2 then
    return ← mkAppM ``Domain.prod #[← domain x t.appFn!.appArg!, ← domain x t.appArg!]
  if t.isForall && !t.bindingBody!.hasLooseBVars then
    let I ← whnf t.bindingDomain!
    if I.isAppOfArity ``Fin 1 && !t.bindingBody!.containsFVar x.fvarId! then
      return ← mkAppOptM ``Domain.coords #[some I.appArg!, some t.bindingBody!, none]
  if t.containsFVar x.fvarId! && (t.isAppOf ``List || t.isAppOf ``Option) then
    return ← mkAppM ``Inclusion.domain #[← inclusion x t]
  if t.containsFVar x.fvarId! then
    throwError "provide an output domain for the input-dependent type {V}"
  mkAppM ``Domain.id #[V]

-- Stop at the vector constructor. Reducing the projection further
-- would expand a materialization into the recursive definition of ofFn.
private partial def write (d v : Expr) : MetaM Expr := do
  let t ← expose d [``Domain.prod, ``Domain.id, ``Domain.coords, ``Domain.comp,
    ``Inclusion.domain, ``Domain.grid, ``Domain.gridPair, ``Domain.columns, ``Signed.domain]
  if t.isAppOf ``Inclusion.domain then return ← mkAppM ``Inclusion.encode #[t.appArg!, v]
  if t.isAppOf ``Domain.grid then return ← mkAppM ``Rectangle.materialize #[v]
  if t.isAppOf ``Domain.gridPair && t.appArg!.isConstOf ``Signed.domain then
    if let some value ← TableViews.represent? v then return value
  if t.isConstOf ``Signed.domain ||
      (t.isAppOf ``Domain.columns && t.appArg!.isConstOf ``Signed.domain) then
    if let some value ← SignedColumns.represent? v then return value
  if t.isAppOf ``Domain.id then return v
  if t.isAppOf ``Domain.coords then return ← mkAppM ``Coordinates.materialize #[v]
  if t.isAppOf ``Domain.comp then return ← write t.appArg! (← write t.appFn!.appArg! v)
  if t.isAppOf ``Domain.prod then
    let fields ← expose v ([``Prod.mk, ``Nat.iterate, ``List.foldl] ++ primitives)
    let (a,b) ← if fields.isAppOf ``Prod.mk then pure (fields.appFn!.appArg!, fields.appArg!)
      else do pure (← mkAppM ``Prod.fst #[v], ← mkAppM ``Prod.snd #[v])
    return ← mkAppM ``Prod.mk #[← write t.appFn!.appArg! a, ← write t.appArg! b]
  mkAppM ``Domain.encode #[d,v]

-- A dimension can also be constant. Dependence on input alone does
-- not determine whether a returned mathematical function needs a view.
private partial def needsView (V : Expr) : MetaM Bool := do
  let t ← whnf V
  if t.isAppOf ``Prod then return (← needsView t.appFn!.appArg!) || (← needsView t.appArg!)
  if t.isForall then
    if (← whnf t.bindingDomain!).isAppOf ``Fin then return true
  SignedColumns.needed t

private theorem mapTwice {A B C : Type} (f : A → B) (g : B → C) (xs : List A)
    (p : List C → Prop) (h : p ((xs.map f).map g)) :
    p (xs.map fun a => g (f a)) := by
  rwa [List.map_map] at h

-- Eliminate a dependent intermediate type before planning the list map.
-- The transformed postcondition follows from the ordinary composition law.
private def fuse? (x dx v p h : Expr) : MetaM (Option Statement) := do
  unless dx.isAppOf ``Inclusion.domain && dx.appArg!.isAppOf ``Inclusion.list do return none
  let inner ← expose v ([``List.map] ++ primitives)
  unless inner.isAppOf ``List.map do return none
  let f := inner.appFn!.appArg!
  let xs := inner.appArg!
  let g ← mkAppM ``Inclusion.encode #[dx.appArg!.appArg!]
  let proof ← mkAppM ``mapTwice #[f,g,xs,p,mkApp h x]
  let newBody ← withLocalDeclD `item (← whnf (← inferType f)).bindingDomain! fun a => do
    let y ← expose (mkApp g (mkApp f a).headBeta) ([``Prod.mk] ++ primitives)
    mkLambdaFVars #[a] y
  let fn ← mkAppM ``List.map #[newBody,xs]
  return some ⟨← mkLambdaFVars #[x] fn, ← mkLambdaFVars #[x] p, ← mkLambdaFVars #[x] proof⟩

/-- Encode at the outermost boundary. The postcondition comes from the
same domain as the encoding, including for custom views. -/
def adapt (s : Statement) (custom : Option Expr := none) : MetaM Statement := do
  let type ← whnf (← inferType s.fn)
  unless type.isForall do throwError "expected a function, got {type}"
  if !type.bindingBody!.hasLooseBVars && custom.isNone then
    if !(← needsView type.bindingBody!) then return s
  let d ← match custom with
    | some d => pure d
    | none => withLocalDeclD `input type.bindingDomain! fun x => do
        let v := type.bindingBody!.instantiate1 x
        mkLambdaFVars #[x] (← domain x v)
  let h ← mkAppM ``present #[s.fn,d,s.post,s.proof]
  withLocalDeclD `input type.bindingDomain! fun x => do
    let dx := (mkApp d x).headBeta
    let fn ← write dx (mkApp s.fn x)
    let spec ← mkAppM ``Domain.reports #[dx,(mkApp s.post x).headBeta]
    if let some st ← fuse? x dx (mkApp s.fn x) spec h then return st
    return ⟨← mkLambdaFVars #[x] fn, ← mkLambdaFVars #[x] spec, h⟩

end MachineKit.Control.Quote.AnswerPlan
