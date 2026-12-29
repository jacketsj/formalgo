import Engine.Projection
import Engine.Collect

/-! Allocations and local storage respect projected input views. A public
expansion or an intermediate projected implementation can be placed in front
of an existing projection certificate. -/
namespace Engine.Kernel.Projection

variable {A B C X Y : Type} {read : X → A} {out : Y → B} {c d : Nat}

/-- Allocate a fresh word array using the public input, preserving the
original concrete state in the first component. -/
theorem allocate (read : X → A) (len init : A → Nat) :
    Projection read (fun y : X × List Nat => (read y.1, y.2))
      (Kernel.allocate len init)
      (Kernel.allocate (fun x => len (read x)) (fun x => init (read x))) 1 where
  run := by
    intro x y k h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨(x, List.replicate (len (read x)) (init (read x))), _, ⟨rfl, rfl⟩, rfl, by simp⟩

/-- Allocation of default-valued rows preserves their contents and length
under the same public input projection. -/
theorem allocateRows (read : X → A) (O : Type) [Inhabited O] (len : A → Nat) :
    Projection read (fun y : X × List O => (read y.1, y.2))
      (Kernel.allocateRows O len) (Kernel.allocateRows O (fun x => len (read x))) 1 where
  run := by
    intro x y k h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨(x, List.replicate (len (read x)) default), _, ⟨rfl, rfl⟩, rfl, by simp⟩

/-- Carry the public projections through the scope of a local array. Its
initialization cost is preserved and the body's concrete cost factor is kept. -/
theorem localArray (len init : A → Nat)
    {body : Kernel (A × List Nat) (B × List Nat)} {target : Kernel (X × List Nat) (Y × List Nat)}
    (h : Projection (fun x => (read x.1, x.2)) (fun y => (out y.1, y.2)) body target c) :
    Projection read out (Kernel.localArray len init body)
      (Kernel.localArray (fun x => len (read x)) (fun x => init (read x)) target) (max 1 c) where
  run := by
    intro x y k hr
    obtain ⟨ys, i, hb, rfl⟩ := hr
    obtain ⟨⟨z, zs⟩, j, hq, hz, hj⟩ :=
      h.run (x := (x, List.replicate (len (read x)) (init (read x)))) hb
    refine ⟨z, len (read x) + 1 + j, ⟨zs, j, hq, rfl⟩, congrArg Prod.fst hz, ?_⟩
    rw [Nat.mul_add]
    exact Nat.add_le_add
      (by simpa only [Nat.one_mul] using
        Nat.mul_le_mul_right (len (read x) + 1) (Nat.le_max_left 1 c))
      (Nat.le_trans hj (Nat.mul_le_mul_right i (Nat.le_max_right 1 c)))

/-- Expand the public kernel before applying the concrete implementation
certificate. Both overhead factors apply. -/
theorem afterExpansion {p p' : Kernel A B} {q : Kernel X Y}
    (first : Expansion p p' c) (next : Projection read out p' q d) :
    Projection read out p q (c * d) :=
  (ofExpansion first).trans next

/-- If the first transformation retains private output state, compose its
public output observer with the observer supplied by the subsequent projection. -/
theorem afterProjection {p : Kernel A B} {p' : Kernel A C} {q : Kernel X Y}
    {observer : C → B} {out : Y → C}
    (first : Projection id observer p p' c) (next : Projection read out p' q d) :
    Projection read (observer ∘ out) p q (c * d) :=
  first.trans next

end Engine.Kernel.Projection
