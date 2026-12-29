import Engine.Rules

/-! Source contracts for sweeps and stateful request handlers. -/
namespace Engine

/-- Every cell in the final sweep state satisfies the pointwise postcondition. -/
def Sweep.Ensures (f : Sweep) (P : ℕ → Cells → ℕ → ℕ → Prop) : Prop :=
  ∀ i s j, P i s j ((Sweep.result f i s) j)

/-- Lift a pointwise sweep postcondition to the requested output stream. -/
theorem Sweep.Ensures.refines {f : Sweep} {P : ℕ → Cells → ℕ → ℕ → Prop}
    (h : Sweep.Ensures f P) :
    MachineKit.Refines (Sweep.spec f)
      (Sweep.task (fun i s keys ys => List.Forall₂ (P i s) keys ys)) := by
  have readout (i : ℕ) (s : Cells) (keys : List ℕ) :
      List.Forall₂ (P i s) keys (keys.map (Sweep.result f i s).get) := by
    induction keys with
    | nil => exact .nil
    | cons j keys ih => exact .cons (h i s j) ih
  intro q ys hy d hd
  rw [show d.decode ys = d.output.map (Sweep.result f d.cursor (Cells.ofArray d.initial)).get
    from hy d hd]
  exact readout _ _ _

/-- Starting from empty cells, the rule gives the same answers as the abstract
state machine on every request list. The abstract step receives the two request fields. -/
def Rule.Implements {S : Type} (f : Rule) (start : ℕ → S)
    (step : ℕ → ℕ → S → ℕ × S) : Prop :=
  ∀ n requests,
    Access.outputs (fun _ => f) n (Cells.empty n) requests =
      Access.outputs (fun _ => step) n (start n) requests

/-- Lift stream agreement to refinement of the abstract state-machine specification. -/
theorem Rule.Implements.refines {S : Type} {f : Rule} {start : ℕ → S}
    {step : ℕ → ℕ → S → ℕ × S} (h : Rule.Implements f start step) :
    MachineKit.Refines (Rule.spec f) (Access.model start (fun _ => step)) := by
  intro q ys hy
  exact Eq.trans (show ys = Access.outputs (fun _ => f) q.1 (Cells.empty q.1) q.2 from hy)
    (h q.1 q.2)

/-- A representation relation gives stream agreement when initialization establishes
it and each request preserves it while giving the same answer. -/
theorem Rule.Implements.of_relation {S : Type} {f : Rule} {start : ℕ → S}
    {step : ℕ → ℕ → S → ℕ × S}
    (rep : ℕ → Cells → S → Prop)
    (init : ∀ n, rep n (Cells.empty n) (start n))
    (localStep : ∀ n i x c s, rep n c s →
      (f i x c).1 = (step i x s).1 ∧ rep n (f i x c).2 (step i x s).2) :
    Rule.Implements f start step := by
  have go (n : ℕ) (requests : MachineKit.Requests) (c : Cells) (s : S)
      (h : rep n c s) :
      Access.outputs (fun _ => f) n c requests = Access.outputs (fun _ => step) n s requests := by
    induction requests generalizing c s with
    | nil => rfl
    | cons p requests ih =>
      obtain ⟨i, x⟩ := p
      obtain ⟨out, next⟩ := localStep n i x c s h
      exact congrArg₂ List.cons out (ih _ _ next)
  intro n requests
  exact go n requests _ _ (init n)

/-- An abstraction function gives stream agreement by commuting with initialization
and each step, including its answer. -/
theorem Rule.Implements.of_abstraction {S : Type} {f : Rule} {start : ℕ → S}
    {step : ℕ → ℕ → S → ℕ × S}
    (abstract : Cells → S)
    (init : ∀ n, abstract (Cells.empty n) = start n)
    (localStep : ∀ i x c, ((f i x c).1, abstract (f i x c).2) = step i x (abstract c)) :
    Rule.Implements f start step := by
  apply Rule.Implements.of_relation (fun _ c s => abstract c = s) init
  intro n i x c s h
  change abstract c = s at h
  subst s
  exact ⟨congrArg Prod.fst (localStep i x c), congrArg Prod.snd (localStep i x c)⟩

end Engine
