import Engine.KernelLaws

/-! Temporary arrays belong to the scope of their body. Their initialization
is charged once, even if the body reuses the array many times. -/
namespace Engine.Kernel
variable {A B : Type}

/-- Initialize an array, run the body with it, and forget its final contents. -/
def localArray (len init : A → Nat) (body : Kernel (A × List Nat) (B × List Nat)) : Kernel A B where
  run x y total := ∃ ys k,
    body.run (x, List.replicate (len x) (init x)) (y, ys) k ∧ total = len x + 1 + k

theorem Meets.localArray {len init : A → Nat} {body : Kernel (A × List Nat) (B × List Nat)}
    {x : A} {P : B → Prop} {budget : Nat}
    (h : body.Meets (x, List.replicate (len x) (init x)) (fun z => P z.1) budget) :
    (localArray len init body).Meets x P (len x + 1 + budget) := by
  obtain ⟨⟨y, ys⟩, k, hr, hy, hk⟩ := h
  exact ⟨y, len x + 1 + k, ⟨ys, k, hr, rfl⟩, hy, Nat.add_le_add_left hk _⟩

theorem Solves.localArray {body : Kernel (A × List Nat) (B × List Nat)}
    {goal : A × List Nat → B × List Nat → Prop} {budget : A × List Nat → Nat}
    (h : body.Solves goal budget) (len init : A → Nat) :
    (localArray len init body).Solves
      (fun x y => ∃ ys, goal (x, List.replicate (len x) (init x)) (y, ys))
      (fun x => len x + 1 + budget (x, List.replicate (len x) (init x))) := by
  intro x
  apply Meets.localArray
  exact (h (x, List.replicate (len x) (init x))).weaken (fun z hz => ⟨z.2, hz⟩) (Nat.le_refl _)

end Engine.Kernel
