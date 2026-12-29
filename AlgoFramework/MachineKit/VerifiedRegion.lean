import MachineKit.MobileGrowth
import MachineKit.MobileFirst
import MachineKit.PackedInvariantRegion
import Engine.MeteredBranch

/-! Compose independently compiled deterministic regions by
ordinary typed functions. The actual path charge and polynomial
machine-size envelope are carried together, including across
abstract caller-supplied subcalls. No compiler quotation of an
unknown callback or new executable work is needed. -/
namespace MachineKit.Control
open Engine Formalgo Formalgo.Lib.IR

namespace Mobile.Probe
variable {A : Type} [Layout A] {g : A → Prop} {l L : ℕ}

/-- A guard can be reused at any larger common layout limit. -/
def raiseLimit (p : Probe g l) (h : l≤L) : Probe g L where
  stmt := p.stmt
  formed := p.formed
  expr := p.expr
  factor := p.factor
  range := p.range
  sound := by
    intro W x st hr
    have old : Resident l W x st :=
      ⟨by have hh := hr.room; omega,hr.input,hr.output,hr.heap,hr.space,hr.bounded,hr.fits,hr.values⟩
    obtain ⟨out,j,v,h₁,h₂,h₃,h₄,h₅⟩ := p.sound old
    exact ⟨out,j,v,h₁,⟨hr.room,h₂.input,h₂.output,h₂.heap,h₂.space,h₂.bounded,h₂.fits,h₂.values⟩,h₃,h₄,h₅⟩
end Mobile.Probe

/-- A concrete independently compiled guard with its selected
layout limit. This record is proof-time code, not an input. -/
structure CheckedProbe {A : Type} [Layout A] (g : A → Prop) where
  limit : ℕ
  code : Mobile.Probe g limit

namespace Quote
open Lean Meta Elab Term

/-- Compile an independent guard using the existing general
predicate lowering, preserving its exact source predicate. -/
elab "compile_checked_probe" "(" g:term ")" : term => do
  let g ← Term.elabTerm g none
  Term.synthesizeSyntheticMVarsNoPostponing
  let g ← instantiateMVars g
  let A := (← whnf (← inferType g)).bindingDomain!
  let result ← withOptions (MachineKit.nativeDivision.set · true) do
    withLimit fun limit => do
      let p ← withLocalDeclD `state A fun x =>
        withLayoutSize (layoutNodes A) (InvariantLoop.compileProbe ⟨A,x,limit⟩ g)
      mkAppM ``CheckedProbe.mk #[limit,p.proof]
  check result
  return result
end Quote

/-- A deterministic plan together with its actual mobile code and
polynomial growth evidence for its chosen source work. -/
structure VerifiedRegion {A B : Type} [Layout A] [Layout B] [Formalgo.Code A ℕ] (f : A → B) where
  plan : Algorithm f
  growth : Growth plan.cost
  limit : ℕ
  code : Mobile plan.kernel limit

namespace VerifiedRegion
variable {A B C : Type} [Layout A] [Layout B] [Layout C] [Formalgo.Code A ℕ] [Formalgo.Code B ℕ]
variable {f h : A → B} {g : B → C}

/-- Attach an explicitly bounded work function to existing code. -/
def ofBound (a : Algorithm f) {l : ℕ} (c : Mobile a.kernel l) (w : A → ℕ) [Growth w]
    (ha : ∀ x,a.cost x≤w x) : VerifiedRegion f :=
  ⟨a.bound w ha,(show Growth w from inferInstance),l,c⟩

def ofPlan (a : Algorithm f) {l : ℕ} (c : Mobile a.kernel l) [Growth a.cost] : VerifiedRegion f :=
  ⟨a,inferInstance,l,c⟩

/-- Sequential composition charges the second call at its actual
intermediate result. Its growth proof uses the first compiled code. -/
def thenDo [Loader A] [Layout.MetricBound B] (a : VerifiedRegion f) (b : VerifiedRegion g) : VerifiedRegion (fun x=>g (f x)) := by
  letI := a.growth
  letI := b.growth
  letI := a.code.nextGrowth a.plan.correct b.plan.cost
  exact ⟨a.plan.thenDo b.plan,Growth.add,max a.limit b.limit,
    (a.code.raiseLimit (le_max_left _ _)).thenDo (b.code.raiseLimit (le_max_right _ _))⟩

/-- Retain an independently owned suffix during a compiled call. -/
def first (a : VerifiedRegion f) (C : Type) [Layout C] [Formalgo.Code C ℕ] : VerifiedRegion (fun x : A × C => (f x.1,x.2)) :=
  letI := a.growth
  ⟨a.plan.first C,Growth.fst a.plan.cost,a.limit,a.code.first C⟩

/-- Source-equation change, with the same kernel and work. -/
def congr (a : VerifiedRegion f) (hEq : ∀ x,f x=h x) : VerifiedRegion h :=
  ⟨a.plan.congr hEq,a.growth,a.limit,a.code⟩

/-- Charge only the selected branch, using the independently
verified guard and both independently compiled branch bodies. -/
def branch (test : A → Prop) [DecidablePred test] (p : CheckedProbe test)
    (a : VerifiedRegion f) (b : VerifiedRegion h) : VerifiedRegion (fun x=>if test x then f x else h x) := by
  letI := a.growth
  letI := b.growth
  let cost (x : A) := a.plan.cost x+b.plan.cost x+1
  letI : Growth cost := by unfold cost; infer_instance
  let lim := max p.limit (max a.limit b.limit)
  refine ⟨Algorithm.branchMetered test a.plan b.plan,Growth.of_le (g:=cost) ?_,lim,?_⟩
  · intro x
    unfold cost Algorithm.branchMetered
    dsimp only
    split_ifs <;> omega
  · exact Mobile.branch (p.code.raiseLimit (le_max_left _ _))
      (a.code.raiseLimit ((le_max_left _ _).trans (le_max_right _ _)))
      (b.code.raiseLimit ((le_max_right _ _).trans (le_max_right _ _)))

end VerifiedRegion
end MachineKit.Control

namespace MachineKit.Control
open Engine

namespace VerifiedRegion
variable {A B : Type} [Layout A] [Layout B] [Formalgo.Code A ℕ]
/-- A compiled primitive action has its one-event source charge. -/
def action (f : A → B) {l : ℕ} (c : Mobile (Algorithm.act f).kernel l) : VerifiedRegion f :=
  ⟨Algorithm.act f,(show Growth (fun _ : A => 1) from inferInstance),l,c⟩
end VerifiedRegion

namespace Quote
open Lean Meta Elab Term
/-- Verify a concrete primitive function for use in typed region
composition. Unlike an abstract subcall, the action is checked
by the ordinary expression and ownership compiler. -/
elab "verified_action" "(" f:term ")" : term => do
  let f ← Term.elabTerm f none
  Term.synthesizeSyntheticMVarsNoPostponing
  let f ← instantiateMVars f
  let p ← mkAppM ``Algorithm.act #[f]
  let kernel ← mkAppM ``Algorithm.kernel #[p]
  let tree ← mkAppM ``InvariantProgram.infer #[kernel]
  let c ← withOptions (MachineKit.nativeDivision.set · true) do InvariantProgram.region tree
  let r ← mkAppM ``VerifiedRegion.action #[f,c]
  check r
  return r
end Quote
end MachineKit.Control

namespace MachineKit.Control.Quote
open Lean Meta Elab Term Engine

/-- Verify a concrete source region with its explicitly supplied
work bound, retaining the standard source endpoint layout. -/
elab "verified_bounded" "(" a:term "," w:term "," h:term ")" : term => do
  let a ← Term.elabTerm a none
  let w ← Term.elabTerm w none
  let h ← Term.elabTerm h none
  Term.synthesizeSyntheticMVarsNoPostponing
  let a ← instantiateMVars a
  let kernel ← mkAppM ``Algorithm.kernel #[a]
  let tree ← withOptions (MachineKit.nativeDivision.set · true) do
    if let some recode ← Packing.region? kernel then mkAppM ``packedTree #[recode]
    else mkAppM ``InvariantProgram.infer #[kernel]
  let c ← withOptions (MachineKit.nativeDivision.set · true) do InvariantProgram.region tree
  let r ← mkAppM ``VerifiedRegion.ofBound #[a,c,← instantiateMVars w,← instantiateMVars h]
  check r
  return r
end MachineKit.Control.Quote
