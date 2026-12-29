import MachineKit.QuoteAction
import Engine.Expansion

/-! Normalize reads before scheduling in-place writes. A read of a
modified array observes either the last valid write or the original
array. Lower fallback values separately, using the same expansion law. -/
namespace MachineKit.Control.Quote
open Lean Meta Engine

/-- The fallback matters only when a natural index is outside its list. -/
theorem getElemFallback {A : Type} (xs : List A) (i : Nat) (fallback base : A) :
    (xs[i]?).getD fallback = if i < xs.length then (xs[i]?).getD base else fallback := by
  by_cases hi : i < xs.length <;> simp [hi]

theorem getDFallback {A : Type} (xs : List A) (i : Nat) (fallback base : A) :
    xs.getD i fallback = if i < xs.length then xs.getD i base else fallback := by
  simpa only [List.getD_eq_getElem?_getD] using getElemFallback xs i fallback base

/-- An invalid write is a no-op even when the indices are equal. -/
theorem readSet {A : Type} (xs : List A) (i : Nat) (v : A) (j : Nat) (z : A) :
    ((xs.set i v)[j]?).getD z =
      if i = j ∧ i < xs.length then v else (xs[j]?).getD z := by
  by_cases h : i = j
  · subst j
    by_cases hi : i < xs.length <;> simp [hi]
  · simp [h, List.getElem?_set_ne h]

theorem getDSet {A : Type} (xs : List A) (i : Nat) (v : A) (j : Nat) (z : A) :
    (xs.set i v).getD j z =
      if i = j ∧ i < xs.length then v else xs.getD j z := by
  simpa only [List.getD_eq_getElem?_getD] using readSet xs i v j z

private theorem fallbackExpansion {A B : Type} (f g : A → B) (eq : ∀ a, f a = g a) :
    Kernel.Expansion (Kernel.act f) (Kernel.act g) 1 := by
  have he : f = g := funext eq
  subst g
  exact Kernel.Expansion.refl _

/-- Natural words and packed product rows use their canonical zero without
any instance search. For other types, use a bounded default-instance query. -/
private partial def canonicalDefault? (type : Expr) : MetaM (Option Expr) := do
  let t ← shape type
  if t.isConstOf ``Nat then return some (mkNatLit 0)
  if t.isAppOfArity ``Prod 2 then
    let some a ← canonicalDefault? t.appFn!.appArg! | return none
    let some b ← canonicalDefault? t.appArg! | return none
    return some (← mkAppM ``Prod.mk #[a, b])
  let goal ← mkAppM ``Inhabited #[t]
  let some inst ← (observing? (withOptions (fun o => synthInstance.maxHeartbeats.set o 200)
    (synthInstance goal)) : MetaM _) | return none
  return some (← mkAppOptM ``Inhabited.default #[some t, some inst])

private def readRule? (e : Expr) : MetaM (Option Expr) := do
  if let some h ← Sequence.observation? e then return some h
  if e.isAppOfArity ``List.length 2 && e.appArg!.isAppOfArity ``List.set 4 then
    let set := e.appArg!
    return some (← mkAppOptM ``List.length_set (set.getAppArgs.map some))
  let some (xs, i, fallback) := lookup? e | return none
  if xs.isAppOfArity ``List.set 4 then
    let rule := if e.isAppOfArity ``List.getD 4 then ``getDSet else ``readSet
    let proof ← mkAppM rule #[xs.appFn!.appFn!.appArg!,xs.appFn!.appArg!,xs.appArg!,i,fallback]
    if ← isDefEq e (← inferType proof).appFn!.appArg! then return some proof
  let t ← shape (← inferType xs)
  unless t.isAppOfArity ``List 1 do return none
  let some base ← canonicalDefault? t.appArg! | return none
  if ← withTransparency .instances (isDefEq fallback base) then return none
  let rule := if e.isAppOfArity ``List.getD 4 then ``getDFallback else ``getElemFallback
  let proof ← mkAppM rule #[xs, i, fallback, base]
  let eq ← inferType proof
  unless ← isDefEq e eq.appFn!.appArg! do return none
  return some proof

/-- Find an innermost value read. Do not recurse into proof arguments,
implicit type arguments, or instance dictionaries. -/
private partial def redex? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  if e.hasLooseBVars then return none
  if let .mdata _ value := e then return ← redex? value
  if let .proj _ _ value := e then return ← redex? value
  if e.isApp then
    let args := e.getAppArgs
    let info ← getFunInfoNArgs e.getAppFn args.size
    for i in [:args.size] do
      let p := info.paramInfo[i]!
      if p.isExplicit && !p.isInstance && !p.isProp && !p.isDecInst then
        if let some result ← redex? args[i]! then return some result
  if let some proof ← readRule? e then return some (e, proof)
  return none

private partial def rewriteReads (t : Expr) : MetaM (Expr × Expr × Bool) := do
  let some (e, h) ← redex? t | return (t, ← mkEqRefl t, false)
  let eq ← inferType h
  let body ← kabstract t e
  let ctx := Lean.mkLambda `value .default (← inferType e) body
  let next := body.instantiate1 eq.appArg!
  if next == t then throwError "read normalization did not change {e}"
  let (result, rest, _) ← rewriteReads next
  return (result, ← mkEqTrans (← mkCongrArg ctx h) rest, true)

/-- Each expansion preserves the value of the complete action. -/
def defaultReads? (f : Expr) : MetaM (Option Expr) := do
  let A := (← whnf (← inferType f)).bindingDomain!
  withLocalDeclD `input A fun x => do
    let body ← normalize (mkApp f x)
    if (body.find? (fun t => (lookup? t).isSome || t.isAppOf ``List.nil ||
        (t.isAppOfArity ``List.length 2 && t.appArg!.isAppOf ``List.set) ||
        Sequence.heads.any (t.isAppOf ·))).isNone then return none
    let (result, proof, changed) ← rewriteReads body
    unless changed do return none
    let g ← mkLambdaFVars #[x] result
    let eq ← mkLambdaFVars #[x] proof
    let h ← mkAppM ``fallbackExpansion #[f, g, eq]
    check h .default
    return some h

end MachineKit.Control.Quote
