import MachineKit.QuoteInvariantLoop
import MachineKit.SizeLaws
import MachineKit.MobileFirst
import MachineKit.MobileSecond

/-!
# Compose invariant-guided machine regions

A typed plan tree identifies only the control boundaries that need
an explicit bound. Ordinary components still use the existing
compiler; the other constructors compose their checked `Mobile`
implementations. An outer program can retain another field during
an inner loop by lifting its source plan and invariant together.
Cached code can be reused at a larger common machine layout limit,
without performing any additional public input or output.
-/

namespace MachineKit.Control
open Engine

namespace IterationBound
variable {A : Type} [Layout A] {p : Kernel A A}

def first (h : IterationBound p) (C : Type) [Layout C] : IterationBound (p.first C) where
  cap := h.cap
  inv m i z := h.inv m i z.1 ∧ SizeOK m z.2
  start hz := ⟨h.start (SizeOK.pair_iff.mp hz).1,(SizeOK.pair_iff.mp hz).2⟩
  step hz hr := ⟨h.step hz.1 hr.1,hr.2.symm ▸ hz.2⟩
  fits hm hz := SizeOK.pair_iff.mpr ⟨h.fits hm hz.1,hz.2.widen (h.cap.covers _ _)⟩

def second (h : IterationBound p) (C : Type) [Layout C] : IterationBound (p.second C) where
  cap := h.cap
  inv m i z := SizeOK m z.1 ∧ h.inv m i z.2
  start hz := ⟨(SizeOK.pair_iff.mp hz).1,h.start (SizeOK.pair_iff.mp hz).2⟩
  step hz hr := ⟨hr.2.symm ▸ hz.1,h.step hz.2 hr.1⟩
  fits hm hz := SizeOK.pair_iff.mpr ⟨hz.1.widen (h.cap.covers _ _),h.fits hm hz.2⟩

end IterationBound

/-- Compiled code checked at a smaller layout limit remains correct
at any larger common layout limit. Its numeric range is unchanged. -/
def Mobile.raiseLimit {A B : Type} [Layout A] [Layout B] {p : Kernel A B}
    {l L : Nat} (c : Mobile p l) (h : l ≤ L) : Mobile p L where
  stmt := c.stmt
  formed := c.formed
  factor := c.factor
  range := c.range
  sound := by
    intro W x y k st hp hr
    have hroom := hr.room
    have hr' : Resident l W x st :=
      ⟨by omega,hr.input,hr.output,hr.heap,hr.space,hr.bounded,hr.fits,hr.values⟩
    obtain ⟨out,steps,run,hs,ht⟩ := c.sound hp hr'
    have hw := c.range.covers W k
    exact ⟨out,steps,run,⟨hr.room.trans_le hw,hs.input,hs.output,hs.heap,hs.space,
      hs.bounded,hs.fits,hs.values⟩,ht⟩

/-- Plan constructors preserve the exact metered source kernel.
Invariants and expansions are proof arguments, never numerical
inputs. The `cached` constructor retains its source tree so it
can also be lifted into a larger retained frame when needed. -/
inductive InvariantProgram : {A B : Type} → Kernel A B → Type 1
  | infer {A B : Type} (p : Kernel A B) : InvariantProgram p
  | thenDo {A B C : Type} {p : Kernel A B} {q : Kernel B C}
      (first : InvariantProgram p) (last : InvariantProgram q) : InvariantProgram (p.thenDo q)
  | expand {A B : Type} {p q : Kernel A B} {factor : Nat}
      (expansion : Kernel.Expansion p q factor) (body : InvariantProgram q) : InvariantProgram p
  | loop {A : Type} [Layout A] {p : Kernel A A} (guard : A → Prop)
      (bound : IterationBound p) (body : InvariantProgram p) : InvariantProgram (Kernel.loop guard p)
  | branch {A B : Type} {p q : Kernel A B} (guard : A → Prop)
      (left : InvariantProgram p) (right : InvariantProgram q) : InvariantProgram (Kernel.branch guard p q)
  | cached {A B : Type} [Layout A] [Layout B] {p : Kernel A B} {limit : Nat}
      (code : Mobile p limit) (source : InvariantProgram p) : InvariantProgram p

namespace InvariantProgram

/-- Lift the actual source tree before storage placement. Each inner
loop retains the proof that bounds its original state, and the new
frame is covered by the same incoming cap. -/
def first {A B : Type} {p : Kernel A B} (tree : InvariantProgram p)
    (C : Type) [Layout C] : InvariantProgram (p.first C) :=
  match tree with
  | .infer p => .infer (p.first C)
  | @thenDo _ _ _ p q l r =>
    .expand (.ofEq (Kernel.first_thenDo p q C)) (.thenDo (l.first C) (r.first C))
  | .expand e body => .expand (e.first C) (body.first C)
  | @loop _ _ p g inv body =>
    .expand (.ofEq (Kernel.first_loop g p C)) (.loop (fun x => g x.1) (inv.first C) (body.first C))
  | @branch _ _ p q g l r =>
    .expand (.ofEq (Kernel.first_branch g p q C)) (.branch (fun x => g x.1) (l.first C) (r.first C))
  | @cached _ _ _ _ _ _ code source => .cached (code.first C) (source.first C)

def second {A B : Type} {p : Kernel A B} (tree : InvariantProgram p)
    (C : Type) [Layout C] : InvariantProgram (p.second C) :=
  match tree with
  | .infer p => .infer (p.second C)
  | @thenDo _ _ _ p q l r =>
    .expand (.ofEq (Kernel.second_thenDo p q C)) (.thenDo (l.second C) (r.second C))
  | .expand e body => .expand (e.second C) (body.second C)
  | @loop _ _ p g inv body =>
    .expand (.ofEq (Kernel.second_loop g p C)) (.loop (fun x => g x.2) (inv.second C) (body.second C))
  | @branch _ _ p q g l r =>
    .expand (.ofEq (Kernel.second_branch g p q C)) (.branch (fun x => g x.2) (l.second C) (r.second C))
  | @cached _ _ _ _ _ _ code source => .cached (code.second C) (source.second C)

end InvariantProgram

namespace Quote.InvariantProgram
open Lean Meta Elab Term

private def constructors :=
  [``Control.InvariantProgram.infer,``Control.InvariantProgram.thenDo,
    ``Control.InvariantProgram.expand,``Control.InvariantProgram.loop,
    ``Control.InvariantProgram.branch,``Control.InvariantProgram.cached]

private def stateType (plan : Expr) : MetaM Expr := do
  let ty ← whnf (← inferType plan)
  let k ← whnf (← inferType ty.appArg!)
  shape k.appFn!.appArg!

private def applyMobileExpandSource (c h : Expr) : MetaM Expr := do
  let ct ← inferType c
  let ht ← inferType h
  if ct.isAppOfArity ``Mobile 6 && ht.isAppOfArity ``Engine.Kernel.Expansion 5 then
    let ca := ct.getAppArgs
    let ha := ht.getAppArgs
    return mkAppN (mkConst ``Mobile.expandSource)
      #[ca[0]!, ca[1]!, ca[2]!, ca[3]!, ha[2]!, ha[3]!, ca[5]!, ha[4]!, c, h]
  mkAppM ``Mobile.expandSource #[c, h]

private partial def lower (registry : Rules) (limit tree : Expr) : M Expr := do
  let t ← expose tree constructors
  let args := t.getAppArgs
  if t.isAppOf ``Control.InvariantProgram.infer then
    return ← InvariantLoop.compileRegion registry limit t.appArg!
  if t.isAppOf ``Control.InvariantProgram.thenDo then
    return ← Relocation.applyMobileThenDo
      (← lower registry limit args[args.size-2]!)
      (← lower registry limit args.back!)
  if t.isAppOf ``Control.InvariantProgram.expand then
    return ← applyMobileExpandSource (← lower registry limit args.back!) args[args.size-2]!
  if t.isAppOf ``Control.InvariantProgram.cached then
    let code := args[args.size-2]!
    let old := (← inferType code).appArg!
    let some n ← getNatValue? (← reduce old) |
      throwError "cached component must have a known layout limit"
    let room ← requireAtLeast n (← mkAppM ``LE.le #[old,limit])
    return ← mkAppM ``Mobile.raiseLimit #[code,room]
  let A ← stateType t
  if t.isAppOf ``Control.InvariantProgram.loop then
    let code ← lower registry limit args.back!
    let test ← withLocalDeclD `state A fun x =>
      withLayoutSize (layoutNodes A)
        (InvariantLoop.compileProbe ⟨A,x,limit⟩ args[args.size-3]!)
    return ← Relocation.applyMobileLoop ``Mobile.loopBound test.proof code args[args.size-2]!
  if t.isAppOf ``Control.InvariantProgram.branch then
    let left ← lower registry limit args[args.size-2]!
    let right ← lower registry limit args.back!
    let test ← withLocalDeclD `state A fun x =>
      withLayoutSize (layoutNodes A)
        (InvariantLoop.compileProbe ⟨A,x,limit⟩ args[args.size-3]!)
    return ← Relocation.applyMobileBranch test.proof left right
  throwError "expected an invariant program constructor, got {t.getAppFn}"

/-- Compile a retained-state region without publishing any additional
input or output code. Such code can be cached and reused by a larger
program at a common layout limit. -/
def region (tree : Expr) : MetaM Expr := do
  let registry ← rules
  withLimit (fun limit => lower registry limit tree)

def certificate (proof tree : Expr) : MetaM Expr := do
  let ty ← inferType proof
  unless ty.isAppOf ``Kernel.Solves do throwError "expected a proof that the source kernel solves its specification"
  let code ← region tree
  let kernel := (← inferType code).appFn!.appArg!
  unless ← isDefEq kernel ty.appFn!.appFn!.appArg! do
    throwError "the program tree must implement the same kernel as the source proof"
  certify ``Mobile.certificate proof #[code,proof]

elab "compile_invariant_region" "(" tree:term ")" : term => do
  let tree ← Term.elabTerm tree none
  Term.synthesizeSyntheticMVarsNoPostponing
  withOptions (MachineKit.nativeDivision.set · true) do
    region (← instantiateMVars tree)

elab "compile_invariant_program" "(" h:term "," tree:term ")" : term => do
  let proof ← Term.elabTerm h none
  let tree ← Term.elabTerm tree none
  Term.synthesizeSyntheticMVarsNoPostponing
  withOptions (MachineKit.nativeDivision.set · true) do
    certificate (← instantiateMVars proof) (← instantiateMVars tree)

end Quote.InvariantProgram
end MachineKit.Control
