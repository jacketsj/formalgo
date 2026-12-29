import Mathlib.Logic.Relation

/-! The mathematical boundary of an iterative argument. There is no choice of
implementation or clock here. In particular, a step need not be a function. -/
namespace Engine

structure Dynamics (S O : Type*) where
  step : S → S → Prop
  returns : S → O → Prop

namespace Dynamics
open Relation
variable {S T U O : Type*} {a : Dynamics S O} {b : Dynamics T O} {c : Dynamics U O}
    {P : S → O → Prop}

abbrev Reach (a : Dynamics S O) := ReflTransGen a.step

/-- Partial correctness. Neither termination nor the existence of a strategy
is implicit in this statement. -/
def Correct (a : Dynamics S O) (P : S → O → Prop) : Prop :=
  ∀ ⦃s t⦄, a.Reach s t → ∀ ⦃o⦄, a.returns t o → P s o

/-- Carry facts about the original input through the argument. -/
theorem byInvariant (a : Dynamics S O) (P : S → O → Prop) (inv : S → S → Prop)
    (start : ∀ s, inv s s)
    (step : ∀ i s t, inv i s → a.step s t → inv i t)
    (finish : ∀ i t o, inv i t → a.returns t o → P i o) : a.Correct P := by
  intro i t path o done
  apply finish i t o _ done
  clear done
  induction path with
  | refl => exact start i
  | tail _ h ih => exact step i _ _ ih h

/-- Backward reasoning when the desired conclusion itself is preserved. -/
theorem byPreservation (a : Dynamics S O) (P : S → O → Prop)
    (finish : ∀ s o, a.returns s o → P s o)
    (step : ∀ s t, a.step s t → ∀ o, P t o → P s o) : a.Correct P := by
  intro i t path o done
  suffices P t o → P i o from this (finish t o done)
  clear done
  induction path with
  | refl => exact id
  | tail _ h ih => exact fun ht => ih (step _ _ h _ ht)

theorem Correct.weaken {P' : S → O → Prop} (h : a.Correct P)
    (imp : ∀ i o, P i o → P' i o) : a.Correct P' :=
  fun _ _ path _ done => imp _ _ (h path done)

/-- A concrete step may stutter, take one abstract step, or combine several.
A relation permits several representations for the same abstract state. -/
structure Simulates (b : Dynamics T O) (a : Dynamics S O) (rep : T → S → Prop) : Prop where
  step : ∀ t u s, rep t s → b.step t u → ∃ s', a.Reach s s' ∧ rep u s'
  returns : ∀ t s o, rep t s → b.returns t o → a.returns s o

namespace Simulates
variable {rep : T → S → Prop}

theorem path (h : b.Simulates a rep) {t u : T} {s : S}
    (init : rep t s) (p : b.Reach t u) : ∃ v, a.Reach s v ∧ rep u v := by
  induction p with
  | refl => exact ⟨s,.refl,init⟩
  | tail _ move ih =>
    obtain ⟨v,prior,ok⟩ := ih
    obtain ⟨w,post,next⟩ := h.step _ _ _ ok move
    exact ⟨w,prior.trans post,next⟩

theorem trans {link : U → T → Prop} (left : c.Simulates b link) (right : b.Simulates a rep) :
    c.Simulates a (fun u s => ∃ t, link u t ∧ rep t s) where
  step := by
    rintro u v s ⟨t,ht,hs⟩ move
    obtain ⟨w,path,hw⟩ := left.step _ _ _ ht move
    obtain ⟨x,p,hx⟩ := right.path hs path
    exact ⟨x,p,w,hw,hx⟩
  returns := by
    rintro u s o ⟨t,ht,hs⟩ done
    exact right.returns _ _ _ hs (left.returns _ _ _ ht done)

theorem correct (h : b.Simulates a rep) (proof : a.Correct P) :
    b.Correct (fun t o => ∀ s, rep t s → P s o) := by
  intro t u p o done s hs
  obtain ⟨v,path,hv⟩ := h.path hs p
  exact proof path (h.returns u v o hv done)

end Simulates

/-- Restrict legal moves, for example by resolving a choice or implementing
a stronger accuracy guarantee. -/
structure Refines (impl spec : Dynamics S O) : Prop where
  step : ∀ ⦃s t⦄, impl.step s t → spec.step s t
  returns : ∀ ⦃s o⦄, impl.returns s o → spec.returns s o

theorem Refines.simulates {impl : Dynamics S O} (h : impl.Refines a) :
    impl.Simulates a Eq where
  step := by
    rintro s t _ rfl ht
    exact ⟨t,.single (h.step ht),rfl⟩
  returns := by rintro _ s _ rfl ho; exact h.returns ho

theorem Correct.refine {impl : Dynamics S O} (h : a.Correct P) (sub : impl.Refines a) :
    impl.Correct P :=
  fun s _ p _ done => sub.simulates.correct h p done s rfl

end Dynamics
end Engine
