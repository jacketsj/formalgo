import Engine.Expansion
import MachineKit.QuoteFallback

/-! A conditional producing an update to several fields can occur in a
larger expression. Move the decision outward before placing the fields.
Each branch performs the corresponding complete transformation. -/
namespace MachineKit.Control.Quote
open Lean Meta Engine

private theorem splitAction {A B C : Type} (test : A → Prop) (dec : DecidablePred test)
    (left right : A → C) (use : A → C → B) :
    Kernel.Expansion
      (Kernel.act (fun a => use a (@ite C (test a) (dec a) (left a) (right a))))
      (Kernel.branch test (Kernel.act (fun a => use a (left a)))
        (Kernel.act (fun a => use a (right a)))) 2 where
  run := by
    rintro a _ _ ⟨rfl,rfl⟩
    refine ⟨2, ?_, le_rfl⟩
    by_cases h : test a
    · exact Or.inl ⟨h,1,⟨by simp only [if_pos h],rfl⟩, rfl⟩
    · exact Or.inr ⟨h,1,⟨by simp only [if_neg h],rfl⟩, rfl⟩

private def bundle (t : Expr) : Bool :=
  t.isAppOfArity ``ite 5 && !t.hasLooseBVars &&
    !t.getAppArgs[0]!.isConstOf ``Nat && !t.getAppArgs[0]!.isSort

private def splitIn (f : Expr) (direct : Bool) : MetaM (Option Expr) := do
  let A := (← whnf (← inferType f)).bindingDomain!
  withLocalDeclD `input A fun x => do
    let body ← if direct then expose (mkApp f x) primitives else normalize (mkApp f x)
    let some e := body.find? bundle | return none
    let shapeType ← shape e.getAppArgs[0]!
    unless shapeType.isAppOf ``Prod || shapeType.isAppOf ``List do return none
    let args := e.getAppArgs
    let close := fun a => mkLambdaFVars #[x] a
    let use ← if direct then
        withLocalDeclD `chosen args[0]! fun c =>
          mkLambdaFVars #[x,c] (body.replace fun t => if t == e then some c else none)
      else close (Lean.mkLambda `chosen .default args[0]! (← kabstract body e))
    check use
    let h ← mkAppM ``splitAction #[← close args[1]!,← close args[2]!,
      ← close args[3]!,← close args[4]!,use]
    return some h

def splitAction? (f : Expr) : MetaM (Option Expr) :=
  splitIn f false

/-- An exposed choice can be split without first unfolding every scalar
in both arms. Shared computations remain shared inside each branch. -/
def splitVisible? (f : Expr) : MetaM (Option Expr) := do
  return (← observing? (splitIn f true)).join

/-- Normalize local observations before commuting a conditional with its
surrounding action. The expansion theorem certifies both transformations. -/
def expandAction? (f : Expr) : MetaM (Option Expr) := do
  if let some proof ← defaultReads? f then return some proof
  splitAction? f

end MachineKit.Control.Quote
