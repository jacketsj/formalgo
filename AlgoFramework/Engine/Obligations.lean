import Engine.Trajectory

/-! Local reasoning principles for obligations and mutually dependent facts
along arbitrary trajectories. -/
namespace Engine.Dynamics.Tracks

variable {I S B K : Type*} {d : Dynamics S B} {start : I → S}
    {P : I → Nat → S → Prop} {tracked : S → S → Nat}

/-- Every required obligation is either already discharged or still pending.
New requirements establish coverage, discharged requirements stay discharged,
and pending requirements may be processed or kept pending. -/
theorem obligations (h : d.Tracks start P tracked)
    (required discharged pending : I → S → K → Prop)
    (cover : ∀ i k, required i (start i) k → discharged i (start i) k ∨ pending i (start i) k)
    (introduce : ∀ i n s t, P i n s → d.step s t → ∀ k,
      ¬ required i s k → required i t k → discharged i t k ∨ pending i t k)
    (persist : ∀ i n s t, P i n s → d.step s t → ∀ k,
      required i s k → required i t k → discharged i s k → discharged i t k)
    (process : ∀ i n s t, P i n s → d.step s t → ∀ k,
      required i s k → required i t k → pending i s k → discharged i t k ∨ pending i t k) :
    d.Tracks start (fun i _ s => ∀ k, required i s k → discharged i s k ∨ pending i s k)
      tracked := by
  classical
  refine h.derive (fun i _ s => ∀ k, required i s k → discharged i s k ∨ pending i s k) cover ?_
  intro i n s t hs covered move k needed
  by_cases old : required i s k
  · rcases covered k old with done | waiting
    · exact Or.inl (persist i n s t hs move k old needed done)
    · exact process i n s t hs move k old needed waiting
  · exact introduce i n s t hs move k old needed

/-- A reached state with nothing pending discharges every requirement. -/
theorem discharged {required discharged pending : I → S → K → Prop}
    (h : d.Tracks start (fun i _ s => ∀ k, required i s k → discharged i s k ∨ pending i s k)
      tracked) {i : I} {s : S} (path : d.Reach (start i) s)
    (noPending : ∀ k, ¬ pending i s k) : ∀ k, required i s k → discharged i s k := by
  obtain ⟨_, covered⟩ := h.reached path
  intro k needed
  exact (covered k needed).resolve_right (noPending k)

/-- Every asserted fact has its mathematical meaning. Establish soundness
only for newly asserted facts, using all previously asserted facts at once.
Facts may be discarded freely. -/
theorem allFacts (h : d.Tracks start P tracked) (asserted : I → S → K → Prop)
    (valid : I → K → Prop)
    (initial : ∀ i k, asserted i (start i) k → valid i k)
    (introduced : ∀ i n s t, P i n s → d.step s t →
      (∀ k, asserted i s k → valid i k) → ∀ k,
      ¬ asserted i s k → asserted i t k → valid i k) :
    d.Tracks start (fun i _ s => ∀ k, asserted i s k → valid i k) tracked := by
  classical
  refine h.derive (fun i _ s => ∀ k, asserted i s k → valid i k) initial ?_
  intro i n s t hs sound move k claim
  by_cases old : asserted i s k
  · exact sound k old
  · exact introduced i n s t hs move sound k old claim

end Engine.Dynamics.Tracks
