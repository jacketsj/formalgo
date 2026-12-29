import Engine.Observations
import Engine.Accounting
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.TypeTags.Basic

/-! A returning inner computation can be one step of an outer argument.
The outer argument sees only a legal move. Its accounting can charge a
different amount for every source and destination pair. -/
namespace Engine
universe u
variable {S O W : Type u}

namespace Dynamics

/-- Both a transition and a return can be arbitrary subcomputations. -/
def ofSets (next : S → SetM S) (finish : S → SetM O) : Dynamics S O where
  step s t := t ∈ (next s).run
  returns s o := o ∈ (finish s).run

theorem ofSets_refines {a : Dynamics S O} {next : S → SetM S} {finish : S → SetM O}
    (step : ∀ s, Guarantees (next s) (a.step s))
    (done : ∀ s, Guarantees (finish s) (a.returns s)) : (ofSets next finish).Refines a :=
  ⟨fun s t => step s t,fun s o => done s o⟩

end Dynamics

namespace Recording
variable [Monoid W] {next : S → Recording W S} {finish : S → Recording W O}

/-- A finite sequence of moves followed by a return. The final operation
also contributes to the observation, even for an immediate return. -/
inductive Run (next : S → Recording W S) (finish : S → Recording W O) :
    S → O → W → Prop where
  | done {s o w} : (o,w) ∈ (finish s).run.run → Run next finish s o w
  | step {s t o v w} : (t,v) ∈ (next s).run.run → Run next finish t o w →
      Run next finish s o (v * w)

def loop (next : S → Recording W S) (finish : S → Recording W O) (s : S) :
    Recording W O :=
  WriterT.mk (satisfying fun x => Run next finish s x.1 x.2)

omit [Monoid W] in
theorem mem_outputs {A : Type u} {p : Recording W A} {a : A} :
    a ∈ p.outputs.run ↔ ∃ w, (a,w) ∈ p.run.run := by
  change (∃ x ∈ p.run.run, x.1 = a) ↔ _
  constructor
  · rintro ⟨⟨_,w⟩,h,rfl⟩
    exact ⟨w,h⟩
  · rintro ⟨w,h⟩
    exact ⟨_,h,rfl⟩

/-- Forgetting all observations commutes with arbitrary nested loops. -/
@[simp] theorem outputs_loop (next : S → Recording W S) (finish : S → Recording W O) (s : S) :
    (loop next finish s).outputs =
      (Dynamics.ofSets (fun t => (next t).outputs) (fun t => (finish t).outputs)).results s := by
  let a := Dynamics.ofSets (fun t => (next t).outputs) (fun t => (finish t).outputs)
  apply Set.ext
  intro o
  change o ∈ (loop next finish s).outputs.run ↔ ∃ t, a.Reach s t ∧ a.returns t o
  rw [mem_outputs]
  change (∃ w, Run next finish s o w) ↔ _
  constructor
  · rintro ⟨w,h⟩
    induction h with
    | done h => exact ⟨_,.refl,mem_outputs.mpr ⟨_,h⟩⟩
    | step h _ ih =>
      obtain ⟨t,path,e⟩ := ih
      exact ⟨t,.head (mem_outputs.mpr ⟨_,h⟩) path,e⟩
  · rintro ⟨t,path,e⟩
    obtain ⟨v,hv⟩ := mem_outputs.mp e
    suffices go : ∀ w, Run next finish t o w → ∃ w, Run next finish s o w from go v (.done hv)
    clear hv e
    induction path with
    | refl => exact fun w h => ⟨w,h⟩
    | tail _ move ih =>
      obtain ⟨_,h⟩ := mem_outputs.mp move
      exact fun _ rest => ih _ (.step h rest)

/-- Charge each inner run to a logical transition. Any subadditive price
on the observations works, including a count of selected events. -/
theorem loop_bound {a : Dynamics S O} {fee : S → S → Nat} {cap : S → Nat}
    (bound : a.Bounded fee cap) (price : W → Nat)
    (append : ∀ x y, price (x * y) ≤ price x + price y)
    (step : ∀ s, Records (next s) (fun t w => a.step s t ∧ price w ≤ fee s t))
    {last : Nat} (done : ∀ s, Records (finish s) (fun _ w => price w ≤ last)) (s : S) :
    Records (loop next finish s) (fun _ w => price w ≤ cap s + last) := by
  rintro ⟨o,w⟩ (h : Run next finish s o w)
  suffices go : ∃ t n, a.Path fee s t n ∧ price w ≤ n + last by
    obtain ⟨_,_,p,le⟩ := go
    exact le.trans (Nat.add_le_add_right (bound p) _)
  induction h with
  | @done s o w h => exact ⟨s,0,.nil s,by simpa using done s (o,w) h⟩
  | @step s t _ v w h _ ih =>
    obtain ⟨u,n,p,le⟩ := ih
    obtain ⟨move,paid⟩ := step s (t,v) h
    refine ⟨u,_,.cons move p,?_⟩
    exact (append v w).trans ((Nat.add_le_add paid le).trans_eq (Nat.add_assoc _ _ _).symm)

end Recording

/-- An additive event count is a common choice of observation. -/
abbrev Counted (A : Type) := Recording (Multiplicative Nat) A

namespace Dynamics
variable {S O : Type} {a : Dynamics S O} {P : S → O → Prop}
    {fee : S → S → Nat} {cap : S → Nat}

def counted (a : Dynamics S O) (fee : S → S → Nat) (s : S) : Counted O :=
  WriterT.mk (satisfying fun x => ∃ t, a.Path fee s t x.2.toAdd ∧ a.returns t x.1)

@[simp] theorem outputs_counted (a : Dynamics S O) (fee : S → S → Nat) (s : S) :
    (a.counted fee s).outputs = a.results s := by
  apply Set.ext
  intro o
  change o ∈ (a.counted fee s).outputs.run ↔ ∃ t, a.Reach s t ∧ a.returns t o
  rw [Recording.mem_outputs]
  constructor
  · rintro ⟨_,t,p,e⟩
    exact ⟨t,p.reach,e⟩
  · rintro ⟨t,p,e⟩
    suffices go : ∃ n, a.Path fee s t n by
      obtain ⟨n,path⟩ := go
      exact ⟨Multiplicative.ofAdd n,t,path,e⟩
    clear e
    induction p with
    | refl => exact ⟨_,.nil _⟩
    | tail _ move ih =>
      obtain ⟨_,path⟩ := ih
      exact ⟨_,path.append (.cons move (.nil _))⟩

theorem Correct.counted (h : a.Correct P) (cost : a.Bounded fee cap) (s : S) :
    Records (a.counted fee s) (fun o w => P s o ∧ w.toAdd ≤ cap s) := by
  rintro ⟨_,_⟩ ⟨_,p,e⟩
  exact ⟨h p.reach e,cost p⟩

/-- Use an already analyzed loop as a subroutine, with any implementation of
its body and exit. Only their local guarantees enter the parent proof. -/
theorem Correct.nest (h : a.Correct P) (bound : a.Bounded fee cap)
    {next : S → Counted S} {finish : S → Counted O} {last : Nat}
    (step : ∀ s, Records (next s) (fun t w => a.step s t ∧ w.toAdd ≤ fee s t))
    (done : ∀ s, Records (finish s) (fun o w => a.returns s o ∧ w.toAdd ≤ last)) (s : S) :
    Records (Recording.loop next finish s) (fun o w => P s o ∧ w.toAdd ≤ cap s + last) := by
  have sub := ofSets_refines (a := a) (next := fun t => (next t).outputs)
    (finish := fun t => (finish t).outputs)
    (fun t => guarantees_outputs.mpr ((step t).weaken fun _ _ g => g.1))
    (fun t => guarantees_outputs.mpr ((done t).weaken fun _ _ g => g.1))
  have valid : Guarantees (Recording.loop next finish s).outputs (P s) :=
    by rw [Recording.outputs_loop]; exact (h.refine sub).results s
  have cost := Recording.loop_bound (finish := finish) (last := last) bound
    Multiplicative.toAdd (fun _ _ => le_rfl) step
    (fun t => (done t).weaken fun _ _ g => g.2) s
  exact fun x hx => ⟨guarantees_outputs.mp valid x hx,cost x hx⟩

end Dynamics
end Engine
