import Engine.ProjectionControl
import Engine.Domain

/-! Public expansions compose through control flow and preserve bounded
specifications on encoded domains. Identity projections share the existing
control transport proofs. -/
namespace Engine.Kernel.Expansion

variable {A B C X S I O : Type} {p q : Kernel A B} {c d : Nat}

/-- An identity input and output projection is a kernel expansion. -/
theorem ofProjection (h : Projection id id p q c) : Expansion p q c where
  run := by
    intro x y k hp
    obtain ⟨z, j, hq, hz, hj⟩ := h.run (x := x) hp
    change z = y at hz
    subst z
    exact ⟨j, hq, hj⟩

/-- Sequence needs only the larger of the two component expansion factors. -/
theorem thenDo {r s : Kernel B C} (h : Expansion p q c) (next : Expansion r s d) :
    Expansion (p.thenDo r) (q.thenDo s) (max c d) :=
  ofProjection ((Projection.ofExpansion h).thenDo (Projection.ofExpansion next))

/-- The branch guard costs one in addition to the selected expanded run. -/
theorem branch {r s : Kernel A B} (h : Expansion p q c) (next : Expansion r s d) (g : A → Prop) :
    Expansion (Kernel.branch g p r) (Kernel.branch g q s) (max 1 (max c d)) :=
  ofProjection ((Projection.ofExpansion h).branch (Projection.ofExpansion next) g)

/-- Each iteration expands its body while keeping the original guard. -/
theorem loop {p q : Kernel A A} (h : Expansion p q c) (g : A → Prop) :
    Expansion (Kernel.loop g p) (Kernel.loop g q) (max 1 c) :=
  ofProjection ((Projection.ofExpansion h).loop g)

/-- A scoped array's allocation is unchanged by the expansion of its body. -/
theorem localArray (len init : A → Nat)
    {body target : Kernel (A × List Nat) (B × List Nat)} (h : Expansion body target c) :
    Expansion (Kernel.localArray len init body) (Kernel.localArray len init target) (max 1 c) :=
  ofProjection (Projection.localArray (read := id) (out := id) len init (Projection.ofExpansion h))

/-- Every request in a conversation can be expanded independently, keeping
its replies, successor state, and the control charge for that request. -/
theorem batch {p q : Kernel (S × I) (S × O)} (h : Expansion p q c) :
    Expansion p.batch q.batch (max 1 c) where
  run := by
    rintro ⟨xs, s⟩ ⟨ys, t⟩ k hr
    change Conversation p s xs t ys k at hr
    change ∃ j, Conversation q s xs t ys j ∧ j ≤ max 1 c * k
    have hguard : 1 ≤ max 1 c := Nat.le_max_left _ _
    have hc : c ≤ max 1 c := Nat.le_max_right _ _
    induction hr with
    | nil s => exact ⟨1, .nil s, by simpa only [Nat.mul_one] using hguard⟩
    | @cons s t u i o xs ys k j move _ ih =>
      obtain ⟨k', hmove, hk'⟩ := h.run _ _ k move
      obtain ⟨j', htail, hj'⟩ := ih
      have hp := Nat.le_trans hk' (Nat.mul_le_mul_right k hc)
      refine ⟨1 + k' + j', .cons hmove htail, ?_⟩
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega

/-- The expansion also preserves specifications restricted to the image of
an encoded mathematical input domain. -/
theorem solvesOn {p q : Kernel X B} (h : Expansion p q c) {domain : Domain A X}
    {goal : A → B → Prop} {time : X → Nat} (source : p.SolvesOn domain goal time) :
    q.SolvesOn domain goal (fun x => c * time x) :=
  fun x => h.meets (source x)

end Engine.Kernel.Expansion
