import Engine.Workspace
import Engine.KernelMap
import Engine.Computes

/-! Priced allocation whose initialized storage belongs to the result
and can outlive the allocating kernel. -/

namespace Engine.Kernel
variable {A B : Type}

/-- Append an initialized list to the current value, charging once for
each newly allocated cell and the allocation itself. -/
def allocate (len init : A → Nat) : Kernel A (A × List Nat) where
  run x y k := y = (x, List.replicate (len x) (init x)) ∧ k = len x + 1

theorem allocate_correct (len init : A → Nat) (x : A) :
    (allocate len init).run x (x, List.replicate (len x) (init x)) (len x + 1) :=
  ⟨rfl, rfl⟩

theorem allocate_computes (len init : A → Nat) :
    (allocate len init).Computes (fun x => (x, List.replicate (len x) (init x))) :=
  ⟨fun h => h.1⟩

theorem meets_allocate (len init : A → Nat) {x : A} {P : A × List Nat → Prop}
    (h : P (x, List.replicate (len x) (init x))) :
    (allocate len init).Meets x P (len x + 1) :=
  ⟨_, _, allocate_correct len init x, h, Nat.le_refl _⟩

theorem solves_allocate (len init : A → Nat) {P : A → A × List Nat → Prop}
    (h : ∀ x, P x (x, List.replicate (len x) (init x))) :
    (allocate len init).Solves P (fun x => len x + 1) :=
  fun x => meets_allocate len init (h x)

theorem Meets.allocateThen {len init : A → Nat} {body : Kernel (A × List Nat) B}
    {x : A} {P : B → Prop} {budget : Nat}
    (h : body.Meets (x, List.replicate (len x) (init x)) P budget) :
    ((allocate len init).thenDo body).Meets x P (len x + 1 + budget) :=
  (meets_allocate len init (x := x) (P := (· = (x, List.replicate (len x) (init x)))) rfl).thenDo
    (by rintro _ rfl; exact h)

theorem Solves.allocateThen {body : Kernel (A × List Nat) B}
    {goal : A × List Nat → B → Prop} {budget : A × List Nat → Nat}
    (h : body.Solves goal budget) (len init : A → Nat) :
    ((allocate len init).thenDo body).Solves
      (fun x y => goal (x, List.replicate (len x) (init x)) y)
      (fun x => len x + 1 + budget (x, List.replicate (len x) (init x))) :=
  fun x => (h (x, List.replicate (len x) (init x))).allocateThen

/-- Explicit allocation followed by the body and projection of the
scratch array has the same runs, with one extra projection step. -/
theorem localArray_run_iff (len init : A → Nat)
    (body : Kernel (A × List Nat) (B × List Nat)) {x : A} {y : B} {k : Nat} :
    (localArray len init body).run x y k ↔
      (((allocate len init).thenDo body).map Prod.fst).run x y (k + 1) := by
  constructor
  · rintro ⟨ys, j, hb, rfl⟩
    exact ⟨(y, ys), len x + 1 + j, 1,
      ⟨(x, List.replicate (len x) (init x)), len x + 1, j,
        allocate_correct len init x, hb, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
  · rintro ⟨⟨z, ys⟩, i, j, ⟨a, l, t, ha, hb, rfl⟩, hp, heq⟩
    obtain ⟨rfl, rfl⟩ := ha
    obtain ⟨rfl, rfl⟩ := hp
    exact ⟨ys, t, hb, by omega⟩

theorem localArray_expand (len init : A → Nat)
    (body : Kernel (A × List Nat) (B × List Nat)) :
    Expansion (localArray len init body) (((allocate len init).thenDo body).map Prod.fst) 2 where
  run := by
    intro x y k h
    have hk : 1 ≤ k := by
      obtain ⟨_, j, _, rfl⟩ := h
      omega
    exact ⟨k + 1, (localArray_run_iff len init body).mp h, by omega⟩

/-- Allocating on one component preserves the other. One final regrouping
keeps allocation independent of how a caller pairs its inputs. -/
theorem first_allocate (len init : A → Nat) (C : Type) :
    Expansion ((allocate len init).first C)
      ((allocate (fun x : A × C => len x.1) (fun x => init x.1)).map
        (fun y => ((y.1.1, y.2), y.1.2))) 2 where
  run := by
    rintro x y k ⟨⟨hs,hk⟩,hc⟩
    refine ⟨k + 1, ⟨(x, List.replicate (len x.1) (init x.1)), k, 1, ⟨rfl,hk⟩,
      ⟨Prod.ext hs hc,rfl⟩,rfl⟩, by omega⟩

theorem second_allocate (len init : A → Nat) (C : Type) :
    Expansion ((allocate len init).second C)
      ((allocate (fun x : C × A => len x.2) (fun x => init x.2)).map
        (fun y => (y.1.1, y.1.2, y.2))) 2 where
  run := by
    rintro x y k ⟨⟨hs,hk⟩,hc⟩
    refine ⟨k + 1, ⟨(x, List.replicate (len x.2) (init x.2)), k, 1, ⟨rfl,hk⟩,
      ⟨Prod.ext hc hs,rfl⟩,rfl⟩, by omega⟩

end Engine.Kernel
