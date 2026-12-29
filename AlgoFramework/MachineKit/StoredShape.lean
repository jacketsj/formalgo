import Engine.Library.StoredListCase
import Lean.Meta.Match.MatcherApp

/-! Determine which parts of a mathematical state need persistent storage.
Only the representation of a cell depends on the stored label type. -/
namespace MachineKit.Control.Quote.Stored
open Lean Meta Engine

/-- A single store can hold several roots, including lists whose elements
are themselves roots. Ordinary fields remain in the product state. -/
partial def arenaLabel? (T : Expr) : MetaM (Option Expr) := do
  let T ← whnf T
  if T.isAppOfArity ``BinaryTree 1 then return some T.appArg!
  if T.isAppOfArity ``List 1 then
    return some ((← arenaLabel? T.appArg!).getD T.appArg!)
  if T.isAppOfArity ``Prod 2 then
    if let some α ← arenaLabel? T.appFn!.appArg! then return some α
    return ← arenaLabel? T.appArg!
  return none

private def sameLabel (actual expected : Expr) : MetaM Unit := do
  unless ← isDefEq actual expected do
    throwError "these roots need different label types, {actual} and {expected}"

/-- Instantiate the packing law for the element of a list. -/
partial def headCode (α V : Expr) : MetaM Expr := do
  let V ← whnf V
  if V.isAppOfArity ``List 1 then
    return ← mkAppM ``Engine.Stored.Head.nested #[← headCode α V.appArg!]
  if V.isAppOfArity ``BinaryTree 1 then
    sameLabel V.appArg! α
    return ← mkAppM ``Engine.Stored.Head.subtree #[α]
  sameLabel V α
  mkAppM ``Engine.Stored.Head.value #[α]

/-- Prove that all the roots in the provided initial state can be
created in an empty store. Preserve scalar initializers literally. -/
partial def seedCode (α initial : Expr) : MetaM Expr := do
  let T ← whnf (← inferType initial)
  if (← arenaLabel? T).isNone then
    return ← mkAppM ``Engine.Stored.Seed.plain #[α, initial]
  if T.isAppOfArity ``Prod 2 then
    let left ← seedCode α (← mkAppM ``Prod.fst #[initial])
    let right ← seedCode α (← mkAppM ``Prod.snd #[initial])
    return ← mkAppM ``Engine.Stored.Seed.prod #[left, right]
  let seed ← if T.isAppOfArity ``List 1 then
      mkAppM ``Engine.Stored.Seed.nil #[← headCode α T.appArg!]
    else mkAppM ``Engine.Stored.Seed.empty #[α]
  unless ← isDefEq (← inferType seed).appArg! initial do
    throwError "expected an empty initial root for {initial}"
  return seed

end MachineKit.Control.Quote.Stored
