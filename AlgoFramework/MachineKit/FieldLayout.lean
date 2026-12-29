import MachineKit.Packing

/-! Split a record into nested products. A field that indexes a later
field introduces a dependent pair. The constructor recovers the record
definitionally in either case. -/

namespace MachineKit.Control.Quote.Layout
open Lean Meta Engine

/-- A checked record presentation, before any field is encoded. -/
structure Fields where
  type : Expr
  pack : Expr
  unpack : Expr
  left : Expr

private def constructor (A : Expr) : MetaM (Name × Expr × Array Name) := do
  let .const name levels := A.getAppFn | throwError "expected a record, got {A}"
  let env ← getEnv
  unless isStructure env name do throwError "not a record type {A}"
  let c := getStructureCtor env name
  let fields := getStructureFields env name
  unless fields.size > 0 && A.getAppNumArgs == c.numParams do
    throwError "expected a nonempty record, got {A}"
  return (name,mkAppN (mkConst c.name levels) A.getAppArgs,fields)

def split (A : Expr) : MetaM Fields := do
  let (name,ctor,fields) ← constructor A
  forallTelescope (← inferType ctor) fun xs _ => do
    unless xs.size == fields.size do throwError "unexpected fields of {A}"
    for x in xs do
      if ← isProof x then throwError "the field {x} of {A} carries a proof"
    let mut body := xs.back!
    let mut T ← inferType body
    for v in xs.pop.reverse do
      if T.containsFVar v.fvarId! then
        let fam ← mkLambdaFVars #[v] T
        body ← mkAppOptM ``Sigma.mk #[none,some fam,some v,some body]
        T ← mkAppM ``Sigma #[fam]
      else
        body ← mkAppM ``Prod.mk #[v,body]
        T ← mkAppM ``Prod #[← inferType v,T]
    let unpack ← withLocalDeclD `fields T fun y => do
      let mut values := #[]
      let mut rest := y
      for _ in fields.pop do
        let sigma := (← whnf (← inferType rest)).isAppOf ``Sigma
        let l := if sigma then ``Sigma.fst else ``Prod.fst
        let r := if sigma then ``Sigma.snd else ``Prod.snd
        values := values.push (← mkAppM l #[rest])
        rest ← mkAppM r #[rest]
      mkLambdaFVars #[y] (mkAppN ctor (values.push rest))
    withLocalDeclD `record A fun a => do
      let vs ← fields.mapM fun field => do
        let some proj := getProjFnForField? (← getEnv) name field |
          throwError "missing projection {field} of {A}"
        mkAppM proj #[a]
      let pack ← mkLambdaFVars #[a] (body.replaceFVars xs vs)
      let left ← mkLambdaFVars #[a] (← mkEqRefl a)
      unless ← isDefEq (mkApp unpack (mkApp pack a)) a do
        throwError "unable to reconstruct {A} from {vs}"
      return ⟨T,pack,unpack,left⟩

/-- Only a *whole input* needs a fallback for malformed encodings.
Prefer ordinary inhabitants. If earlier natural fields are dimension
parameters, try a singleton dimension before constructing later fields.
No inhabitant of an element type is needed to construct an empty list. -/
private partial def value (A : Expr) : MetaM Expr := do
  let t ← whnf A
  if t.isConstOf ``Nat then return mkNatLit 1
  if let some x ← observing? (mkAppOptM ``Inhabited.default #[some A,none]) then
    return x
  let (_,ctor,fields) ← constructor t
  let mut out := ctor
  for _ in fields do
    let arg := (← whnf (← inferType out)).bindingDomain!
    out := mkApp out (← value arg)
  check out
  return out

def inhabitant (A : Expr) : MetaM Expr := do
  let type ← mkAppM ``Inhabited #[A]
  if let some h ← synthInstance? type then return h
  mkAppM ``Inhabited.mk #[← value A]

end MachineKit.Control.Quote.Layout
