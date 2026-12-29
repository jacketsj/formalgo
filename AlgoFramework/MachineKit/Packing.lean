import Engine.Domain
import MachineKit.InputViews
import MachineKit.Variant

/-! A source record is related to its product of fields by a left
inverse. These encodings exist only in a particular implementation
proof. No instances or declarations are added for the user's types. -/
namespace MachineKit.Control.Quote
open Lean Meta Engine

structure Packing where
  domain : Expr
  plain : Bool

namespace Packing

def direct (A : Expr) : MetaM Packing := do
  return ⟨← mkAppM ``Domain.id #[A], true⟩

def forward (p : Packing) : MetaM Expr := mkAppM ``Domain.encode #[p.domain]

private def tuple (xs : Array Expr) : MetaM Expr := do
  let mut r := xs.back!
  for x in xs.pop.reverse do r ← mkAppM ``Prod.mk #[x,r]
  return r

private def untuple (x : Expr) (n : Nat) : MetaM (Array Expr) := do
  let mut args := #[]
  let mut t := x
  for _ in [:n-1] do
    args := args.push (← mkAppM ``Prod.fst #[t])
    t ← mkAppM ``Prod.snd #[t]
  return args.push t

/-- Products and records share the same field order. The constructor
and projection equations, including eta, are checked by the kernel. -/
def splitRecord (A : Expr) (name : Name) : MetaM (Expr × Expr) := do
  let env ← getEnv
  let ctor := getStructureCtor env name
  let fields := getStructureFields env name
  unless fields.size > 0 && A.getAppNumArgs == ctor.numParams do
    throwError "no ordinary field representation of {A}"
  withLocalDeclD `record A fun x => do
    let values := (Array.range fields.size).map fun i => mkProj name i x
    for v in values do
      let ty ← inferType v
      if ty.containsFVar x.fvarId! || (← isProp ty) then
        throwError "{A} has dependent or logical fields. Use a Domain for its data"
    let packed ← tuple values
    let X ← inferType packed
    withLocalDeclD `fields X fun y => do
      let ctor := mkAppN (mkConst ctor.name A.getAppFn.constLevels!) A.getAppArgs
      let reconstructed := mkAppN ctor (← untuple y fields.size)
      let f ← mkLambdaFVars #[x] packed
      let g ← mkLambdaFVars #[y] reconstructed
      let left ← mkLambdaFVars #[x] (← mkEqRefl x)
      let d ← mkAppM ``Domain.mk #[f,g,left]
      check d
      return (X,d)

private structure Alternative where
  ctor : Expr
  fields : Array Packing
  offset : Nat

/-- A nonrecursive constructor family uses a tag and one set of physical
slots for all payload fields. Only the active constructor's slots are read
on decoding; the remaining slots use the canonical physical default. -/
private def splitInductive (A : Expr) (ind : InductiveVal)
    (packField : Expr → MetaM Packing) : MetaM Packing := do
  unless !ind.isRec && ind.numIndices == 0 && !ind.ctors.isEmpty &&
      A.getAppNumArgs == ind.numParams do
    throwError "{A} needs an explicit representation"
  let mut alts : Array Alternative := #[]
  let mut defaults := #[mkNatLit 0]
  for name in ind.ctors do
    let ctor := mkAppN (mkConst name A.getAppFn.constLevels!) A.getAppArgs
    let fields ← forallTelescope (← inferType ctor) fun xs result => do
      unless ← isDefEq result A do throwError "dependent constructor of {A}"
      xs.mapM fun x => do
        let type ← inferType x
        if xs.any (fun v => type.containsFVar v.fvarId!) || (← isProp type) then
          throwError "{A} has dependent or logical constructor fields"
        packField type
    let offset := defaults.size
    alts := alts.push ⟨ctor,fields,offset⟩
    for field in fields do
      let X := (← inferType field.domain).appArg!
      defaults := defaults.push (← mkAppOptM ``Inhabited.default #[some X,none])
  let X ← inferType (← tuple defaults)
  let branches ← alts.mapIdxM fun i alt => do
    forallTelescope (← inferType alt.ctor) fun xs _ => do
      let mut values := defaults.set! 0 (mkNatLit i)
      let mut j := alt.offset
      for (field,x) in alt.fields.zip xs do
        let v ← mkAppM ``Domain.encode #[field.domain,x]
        values := values.set! j v
        j := j + 1
      mkLambdaFVars xs (← tuple values)
  let casesOn := ind.name ++ `casesOn
  let encode ← withLocalDeclD `value A fun x => do
    let motive ← mkLambdaFVars #[x] X
    let body ← mkAppOptM casesOn ((A.getAppArgs.map some) ++ #[some motive,some x] ++
      branches.map some)
    mkLambdaFVars #[x] body
  let decode ← withLocalDeclD `fields X fun y => do
    let values ← untuple y defaults.size
    let choices ← alts.mapM fun alt => do
      let args ← alt.fields.mapIdxM fun j field =>
        mkAppM ``Domain.decode #[field.domain,values[alt.offset + j]!]
      return mkAppN alt.ctor args
    let mut body := choices.back!
    for i in (Array.range (choices.size - 1)).reverse do
      body ← mkAppM ``ite #[← mkEq values[0]! (mkNatLit i),choices[i]!,body]
    mkLambdaFVars #[y] body
  let proofs ← alts.mapM fun alt => do
    forallTelescope (← inferType alt.ctor) fun xs _ => do
      let mut proof ← mkEqRefl alt.ctor
      for (field,x) in alt.fields.zip xs do
        proof ← mkCongr proof (← mkAppM ``Domain.left #[field.domain,x])
      mkLambdaFVars xs proof
  let left ← withLocalDeclD `value A fun x => do
    let motive ← mkLambdaFVars #[x] (← mkEq (mkApp decode (mkApp encode x)) x)
    let body ← mkAppOptM casesOn ((A.getAppArgs.map some) ++ #[some motive,some x] ++
      proofs.map some)
    mkLambdaFVars #[x] body
  let d ← mkAppM ``Variant.custom #[encode,decode,left]
  check d
  return ⟨d,false⟩

partial def ofType (A : Expr) (seen : List Expr := []) : MetaM Packing := do
  let t ← shape A
  if seen.contains t then throwError "a recursive value such as {t} needs a representation"
  if t.isAppOf ``Prod then
    let a ← ofType t.appFn!.appArg! seen
    let b ← ofType t.appArg! seen
    if a.plain && b.plain then return ← direct t
    return ⟨← mkAppM ``Domain.prod #[a.domain,b.domain], false⟩
  if let some d ← Input.domain? t then
    let X := (← inferType d).appArg!
    let rest ← ofType X (t :: seen)
    if rest.plain then return ⟨d,false⟩
    return ⟨← mkAppM ``Domain.comp #[d,rest.domain],false⟩
  if t.isConstOf ``Bool then return ⟨mkConst ``Variant.boolean,false⟩
  if t.isAppOf ``Option then
    let a ← ofType t.appArg! seen
    return ⟨← mkAppM ``Variant.optional #[a.domain], false⟩
  if t.isAppOf ``Sum then
    let a ← ofType t.appFn!.appArg! seen
    let b ← ofType t.appArg! seen
    return ⟨← mkAppM ``Variant.either #[a.domain,b.domain], false⟩
  if t.isAppOf ``List then
    let a ← ofType t.appArg! seen
    if a.plain then return ← direct t
    return ⟨← mkAppM ``Domain.list #[a.domain], false⟩
  if t.isConstOf ``PUnit then return ⟨mkConst ``Variant.unit, false⟩
  if t.isConstOf ``Nat then return ← direct t
  let some name := t.getAppFn.constName? | return ← direct t
  if isStructure (← getEnv) name && !(getStructureFields (← getEnv) name).isEmpty then
    let (X,fields) ← splitRecord t name
    let rest ← ofType X (t :: seen)
    if rest.plain then return ⟨fields,false⟩
    return ⟨← mkAppM ``Domain.comp #[fields,rest.domain],false⟩
  let .inductInfo ind ← getConstInfo name | return ← direct t
  if ind.isRec || ind.numIndices != 0 || ind.ctors.isEmpty then return ← direct t
  splitInductive t ind (fun field => ofType field (t :: seen))

end Packing
end MachineKit.Control.Quote
