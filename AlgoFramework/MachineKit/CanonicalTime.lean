import MachineKit.PackedStep
import MachineKit.IndexInputs

/-! Some observations have simpler prices on canonical encodings than
on arbitrary physical values. Exact equality on encoded public inputs
is sufficient for representing mathematical work. -/
namespace MachineKit.Control.Quote.Packing
open Lean Meta Engine

private theorem payloadLength {A : Type} (xs : List (List A)) :
    (Segments.encode xs).2.length = xs.flatten.length := rfl

private theorem sumLengths {A : Type} (xs : List (List A)) :
    (xs.map List.length).sum = xs.flatten.length := List.length_flatten.symm

private theorem foldLengths {A : Type} (xs : List (List A)) :
    (xs.map List.length).foldr (· + ·) 0 = xs.flatten.length := sumLengths xs

private def decodedRows? (e : Expr) : MetaM (Option Expr) := do
  if e.isAppOfArity ``List.length 2 && e.appArg!.isAppOfArity ``List.flatten 2 then
    return some e.appArg!.appArg!
  if e.isAppOfArity ``List.foldr 5 then
    unless ← isDefEq e.getAppArgs[2]! (mkConst ``Nat.add) do return none
    unless ← isDefEq e.getAppArgs[3]! (mkNatLit 0) do return none
  else
    unless e.isAppOf ``List.sum do return none
    unless e.isApp do return none
  let items := e.appArg!
  if items.isAppOfArity ``List.map 4 then
    if items.getAppArgs[2]!.isAppOfArity ``List.length 1 then return some items.appArg!
  return none

private def flattenedLength (e : Expr) : MetaM TransformStep := do
  let some rows ← decodedRows? e | return .continue
  unless rows.isAppOfArity ``Segments.decode 2 do return .continue
  let payload ← mkAppM ``Prod.snd #[rows.appArg!]
  return .done (← mkAppM ``List.length #[payload])

/-- Simplify a priced observation on canonical presentations. The general
transport is retained whenever the proposed equality cannot be proved. -/
def canonicalPrice (a time : Expr) : MetaM (Expr × Expr) := do
  -- A registered charge can carry its own growth proof. Recode its
  -- arguments without unfolding the charge into its implementation.
  let atoms := (← labelled `charge_atom).toList
  let (price,agree) ← transportWith atoms a (← mkAppM ``Domain.id #[mkConst ``Nat]) time
  let revised ← Meta.transform price (post := flattenedLength)
  if revised == price then return (price,agree)
  let some result ← observing? (do
    let mut laws ← Input.identities `source_observation
    for n in [``Segments.decode_encode, ``payloadLength, ``sumLengths, ``foldLengths,
        ``List.length_map,
        ``List.map_map, ``List.map_id, ``List.map_id', ``Function.comp_def] do
      laws ← laws.addConst n
    let ctx ← Simp.mkContext {failIfUnchanged := false} #[laws]
    let A := (← inferType a).appFn!.appArg!
    let eq ← withLocalDeclD `source A fun x => do
      let encoded ← mkAppM ``Domain.encode #[a,x]
      let (l,_) ← simp (mkApp revised encoded) ctx
      let (r,_) ← simp (mkApp price encoded) ctx
      let same ← mkEqTrans (← l.getProof) (← mkEqSymm (← r.getProof))
      let full ← mkEqTrans same (mkApp agree x)
      mkLambdaFVars #[x] full
    return (revised,eq)) | return (price,agree)
  return result

end MachineKit.Control.Quote.Packing
