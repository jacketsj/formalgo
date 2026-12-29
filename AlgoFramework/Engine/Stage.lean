import Engine.Stream

/-! Stateful source stages and their compositional implementation contracts. -/
namespace Engine

namespace Transition

/-- Feed the left answer to the right transition while preserving the request key. -/
def pipe {A B : Type} (left : Transition A) (right : Transition B) :
    Transition (A × B) := fun i x state =>
  let (y, a) := left i x state.1
  let (z, b) := right i y state.2
  (z, (a, b))

/-- Give both transitions the same request and combine their answers. -/
def fork {A B : Type} (left : Transition A) (right : Transition B)
    (combine : ℕ → ℕ → ℕ) : Transition (A × B) := fun i x state =>
  let (y, a) := left i x state.1
  let (z, b) := right i x state.2
  (combine y z, (a, b))

end Transition

/-- A deterministic source transducer with an arbitrary state type. -/
structure Stage (S : Type) where
  initial : S
  step : Transition S

namespace Stage

def pipe {A B : Type} (left : Stage A) (right : Stage B) : Stage (A × B) where
  initial := (left.initial, right.initial)
  step := left.step.pipe right.step

def fork {A B : Type} (left : Stage A) (right : Stage B)
    (combine : ℕ → ℕ → ℕ) : Stage (A × B) where
  initial := (left.initial, right.initial)
  step := left.step.fork right.step combine

/-- Below the required capacity, every request returns zero and leaves the state unchanged. -/
def spec {S : Type} (s : Stage S) (required : ℕ) :
    Formalgo.IOSpec MachineKit.Input (List ℕ) :=
  Access.model (fun _ => s.initial) fun n i x state =>
    if n < required then (0, state) else s.step i x state

variable {I S J T : Type} [Fields I] [Fields J]

/-- A fixed-width implementation simulates a source stage from its zero state. -/
def Implements (f : Transition I) (s : Stage S) : Prop :=
  ∃ rep : I → S → Prop, rep Fields.zero s.initial ∧
    ∀ i x a b, rep a b →
      (f i x a).1 = (s.step i x b).1 ∧ rep (f i x a).2 (s.step i x b).2

theorem Implements.of_abstraction {f : Transition I} {s : Stage S}
    (abstract : I → S) (init : abstract Fields.zero = s.initial)
    (localStep : ∀ i x a, ((f i x a).1, abstract (f i x a).2) = s.step i x (abstract a)) :
    Implements f s := by
  refine ⟨fun a b => abstract a = b, init, ?_⟩
  intro i x a b h
  change abstract a = b at h
  subst b
  exact ⟨congrArg Prod.fst (localStep i x a), congrArg Prod.snd (localStep i x a)⟩

theorem Implements.pipe {f : Transition I} {g : Transition J} {s : Stage S} {t : Stage T}
    (left : Implements f s) (right : Implements g t) :
    Implements (f.pipe g) (s.pipe t) := by
  obtain ⟨R, initR, stepR⟩ := left
  obtain ⟨Q, initQ, stepQ⟩ := right
  refine ⟨fun a b => R a.1 b.1 ∧ Q a.2 b.2, ⟨initR, initQ⟩, ?_⟩
  intro i x a b h
  obtain ⟨outL, nextL⟩ := stepR i x a.1 b.1 h.1
  obtain ⟨outR, nextR⟩ := stepQ i (s.step i x b.1).1 a.2 b.2 h.2
  simp only [Stage.pipe, Transition.pipe, outL]
  exact ⟨outR, nextL, nextR⟩

theorem Implements.fork {f : Transition I} {g : Transition J} {s : Stage S} {t : Stage T}
    (left : Implements f s) (right : Implements g t) (combine : ℕ → ℕ → ℕ) :
    Implements (f.fork g combine) (s.fork t combine) := by
  obtain ⟨R, initR, stepR⟩ := left
  obtain ⟨Q, initQ, stepQ⟩ := right
  refine ⟨fun a b => R a.1 b.1 ∧ Q a.2 b.2, ⟨initR, initQ⟩, ?_⟩
  intro i x a b h
  obtain ⟨outL, nextL⟩ := stepR i x a.1 b.1 h.1
  obtain ⟨outR, nextR⟩ := stepQ i x a.2 b.2 h.2
  exact ⟨congrArg₂ combine outL outR, nextL, nextR⟩

theorem Implements.refines {f : Transition I} {s : Stage S} (h : Implements f s) :
    MachineKit.Refines (stream f) (s.spec (Fields.width (S := I))) := by
  obtain ⟨rep, init, localStep⟩ := h
  have trace (n : ℕ) (requests : MachineKit.Requests) (a : I) (b : S) (related : rep a b) :
      Access.outputs (fun _ => streamStep f) n (n, a) requests =
        Access.outputs (fun n i x state =>
          if n < Fields.width (S := I) then (0, state) else s.step i x state) n b requests := by
    induction requests generalizing a b with
    | nil => rfl
    | cons request requests ih =>
      obtain ⟨i, x⟩ := request
      by_cases fits : n < Fields.width (S := I)
      · simpa only [Access.outputs, streamStep, Prod.fst, if_pos fits] using
          congrArg (List.cons 0) (ih a b related)
      · obtain ⟨out, next⟩ := localStep i x a b related
        simpa only [Access.outputs, streamStep, Prod.fst, if_neg fits] using
          congrArg₂ List.cons out (ih _ _ next)
  intro p ys hy
  exact Eq.trans (show ys = Access.outputs (fun _ => streamStep f) p.1
    (p.1, Fields.zero) p.2 from hy) (trace p.1 p.2 _ _ init)

end Stage
end Engine

namespace Engine.Stage
variable {I S : Type} [Fields I] {f : Transition I} {s : Stage S}

/-- One update equation suffices when a small summary represents a large source. -/
theorem Implements.of_summary (summary : S → I) (init : summary s.initial = Fields.zero)
    (update : ∀ i x a, f i x (summary a) = ((s.step i x a).1, summary (s.step i x a).2)) :
    Implements f s := by
  refine ⟨fun a b => a = summary b, init.symm, ?_⟩
  rintro i x a b rfl
  rw [update]
  exact ⟨rfl,rfl⟩

/-- Use a transition itself as its specification, starting at zero. -/
def scan (f : Transition I) : Stage I := ⟨Fields.zero, f⟩

theorem direct (f : Transition I) : Implements f (scan f) :=
  .of_summary id rfl (by intros; rfl)

/-- The observable is a mathematical function of the full prefix, newest first. -/
def history (answer : List (ℕ × ℕ) → ℕ) : Stage (List (ℕ × ℕ)) :=
  ⟨[], fun i x xs => (answer ((i,x)::xs), (i,x)::xs)⟩

theorem summarizes {answer : List (ℕ × ℕ) → ℕ} (summary : List (ℕ × ℕ) → I)
    (init : summary [] = Fields.zero)
    (update : ∀ i x xs, f i x (summary xs) =
      (answer ((i,x)::xs), summary ((i,x)::xs))) :
    Implements f (history answer) :=
  .of_summary summary init update

/-- A fold computes the observable summary after the current request. -/
theorem fold (update : ℕ → ℕ → I → I) (observe : I → ℕ) :
    Implements (fun i x old => let next := update i x old; (observe next,next))
      (history fun xs => observe (xs.foldr (fun p => update p.1 p.2) Fields.zero)) :=
  summarizes (List.foldr (fun p => update p.1 p.2) Fields.zero) rfl (by intros; rfl)

end Engine.Stage
