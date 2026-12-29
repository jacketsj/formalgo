import Engine.ExpansionControl
import MachineKit.QuoteAction

/-! Simplify a decision tree on one state. Repeated tests need only the
result already obtained along the path. All facts are local to that tree.
Even a single action between two guards ends the scope of the facts. -/
namespace MachineKit.Control.Quote.Branches
open Lean Meta Engine

variable {A B : Type} {p q l r : Kernel A B} {x : A}

private def Shorter (x : A) (p q : Kernel A B) : Prop :=
  ∀ y k, p.run x y k → ∃ j, q.run x y j ∧ j ≤ k

private theorem unchanged (x : A) (p : Kernel A B) : Shorter x p p :=
  fun _ k h => ⟨k,h,le_rfl⟩

private theorem visit (g : A → Prop) (a : g x → Shorter x p l)
    (b : ¬g x → Shorter x q r) :
    Shorter x (Kernel.branch g p q) (Kernel.branch g l r) := by
  rintro y _ (⟨h,k,run,rfl⟩ | ⟨h,k,run,rfl⟩)
  · obtain ⟨j,hj,le⟩ := a h _ _ run
    exact ⟨_, Or.inl ⟨h,j,hj,rfl⟩, Nat.add_le_add_left le 1⟩
  · obtain ⟨j,hj,le⟩ := b h _ _ run
    exact ⟨_, Or.inr ⟨h,j,hj,rfl⟩, Nat.add_le_add_left le 1⟩

private theorem yes (g : A → Prop) (q : Kernel A B) (h : g x) (a : Shorter x p l) :
    Shorter x (Kernel.branch g p q) l := by
  rintro y _ (⟨_,k,run,rfl⟩ | ⟨ne,_⟩)
  · obtain ⟨j,hj,le⟩ := a _ _ run
    exact ⟨j,hj,le.trans (Nat.le_add_left _ _)⟩
  · exact (ne h).elim

private theorem no (g : A → Prop) (p : Kernel A B) (h : ¬g x) (b : Shorter x q r) :
    Shorter x (Kernel.branch g p q) r := by
  rintro y _ (⟨eq,_⟩ | ⟨_,k,run,rfl⟩)
  · exact (h eq).elim
  · obtain ⟨j,hj,le⟩ := b _ _ run
    exact ⟨j,hj,le.trans (Nat.le_add_left _ _)⟩

private theorem close (h : ∀ x, Shorter x p q) : Kernel.Expansion p q 1 :=
  ⟨fun x y k hr => by simpa only [one_mul] using h x y k hr⟩

private theorem gap (a b : Nat) : a - b = 0 ↔ ¬ b < a := by omega
private theorem positive (a b : Nat) : 0 < a - b ↔ b < a := by omega
private theorem order (a b : Nat) : a ≤ b ↔ ¬ b < a := by omega

-- A proposition can be stated using zero tests on natural differences
-- or a direct comparison. Record the orientation of the equivalence.
private structure Test where
  key : Expr
  flipped : Bool := false
  iff? : Option Expr := none

private def describe (g x : Expr) : MetaM Test := do
  let p := mkApp g x
  let direct := Test.mk p false none
  let some t ← observing? (normalize p) | return direct
  let comparison := fun rule a b flipped => do
    let h ← mkAppM rule #[a,b]
    unless ← isDefEq t (← inferType h).appFn!.appArg! do return direct
    let key ← mkAppM ``LT.lt #[b,a]
    return Test.mk key flipped (some h)
  let sub := fun (e : Expr) => e.isAppOf ``HSub.hSub || e.isAppOf ``Nat.sub
  if t.isAppOfArity ``Eq 3 && t.getAppArgs[0]!.isConstOf ``Nat then
    let a := t.appFn!.appArg!
    if sub a && (← getNatValue? t.appArg!) == some 0 then
      return ← comparison ``gap a.appFn!.appArg! a.appArg! true
  if t.isAppOf ``LT.lt || t.isAppOf ``Nat.lt then
    let a := t.appFn!.appArg!
    let b := t.appArg!
    unless (← whnf (← inferType a)).isConstOf ``Nat do return direct
    if sub b && (← getNatValue? a) == some 0 then
      return ← comparison ``positive b.appFn!.appArg! b.appArg! false
    let key ← mkAppM ``LT.lt #[a,b]
    if ← isDefEq t key then return ⟨key,false,none⟩
  if t.isAppOf ``LE.le || t.isAppOf ``Nat.le then
    let a := t.appFn!.appArg!
    if (← whnf (← inferType a)).isConstOf ``Nat then
      return ← comparison ``order a t.appArg! true
  return direct

private def Test.learn (t : Test) (taken : Bool) (h : Expr) : MetaM Expr := do
  let some law := t.iff? | return h
  if taken then return ← mkAppM ``Iff.mp #[law,h]
  let result ← mkAppM ``mt #[← mkAppM ``Iff.mpr #[law],h]
  if t.flipped then return ← mkAppM ``Classical.byContradiction #[result]
  return result

private def Test.apply (t : Test) (taken : Bool) (h : Expr) : MetaM Expr := do
  let some law := t.iff? | return h
  if taken then return ← mkAppM ``Iff.mpr #[law,h]
  if t.flipped then
    let h ← mkAppM ``not_not_intro #[h]
    return ← mkAppM ``mt #[← mkAppM ``Iff.mp #[law],h]
  mkAppM ``mt #[← mkAppM ``Iff.mp #[law],h]

private abbrev Path := Std.HashMap Expr (Bool × Expr)

private partial def tree (x p : Expr) (path : Path) : MetaM (Bool × Expr) := do
  unless p.isAppOfArity ``Kernel.branch 5 do
    return (false,← mkAppM ``unchanged #[x,p])
  let g := p.appFn!.appFn!.appArg!
  let l := p.appFn!.appArg!
  let r := p.appArg!
  let test ← describe g x
  if let some (value,h) := path[test.key]? then
    let taken := value != test.flipped
    let (_,rest) ← tree x (if taken then l else r) path
    let op := if taken then ``yes else ``no
    let other := if taken then r else l
    return (true,← mkAppM op #[g,other,← test.apply taken h,rest])
  let arm := fun (taken : Bool) (part : Expr) => do
    let fact := mkApp g x
    withLocalDeclD `decision (if taken then fact else mkNot fact) fun h => do
      let next := (taken != test.flipped, ← test.learn taken h)
      let (changed,proof) ← tree x part (path.insert test.key next)
      return (changed,← mkLambdaFVars #[h] proof)
  let (a,left) ← arm true l
  let (b,right) ← arm false r
  return (a || b,← mkAppM ``visit #[g,left,right])

/-- Reduce a tree of adjacent tests. Each accepted change comes with
a proof that it computes the same result with no increase in cost. -/
def prune? (p : Expr) : MetaM (Option Expr) := do
  unless p.isAppOfArity ``Kernel.branch 5 do return none
  unless p.appFn!.appArg!.isAppOf ``Kernel.branch || p.appArg!.isAppOf ``Kernel.branch do
    return none
  withLocalDeclD `input p.getAppArgs[0]! fun x => do
    let (true,h) ← tree x p {} | return none
    return some (← mkAppM ``close #[← mkLambdaFVars #[x] h])

/-- Simplify the loop body before selecting its representation or
proving a bound for all iterations. No assumption crosses a back edge. -/
def reduce? (p : Expr) : MetaM (Option Expr) := do
  if p.isAppOfArity ``Kernel.loop 3 then
    let some h ← prune? p.appArg! | return none
    return some (← mkAppM ``Kernel.Expansion.loop #[h,p.appFn!.appArg!])
  prune? p

end MachineKit.Control.Quote.Branches
