import Engine.Algorithm
import Engine.BatchKernel

/-! A traversal can invoke an arbitrary certified algorithm on each item.
The accumulated price counts the actual supplied work at every item. -/
namespace Engine.Algorithm
variable {A B X : Type}

/-- Traverse a list with an immutable parameter, preserving it for each
successive call. -/
private def mapWith (op : X → A → B)
    (body : Algorithm (fun z : X × A => (z.1, op z.1 z.2))) :
    Algorithm (fun z : List A × X => (z.1.map (op z.2), z.2)) where
  kernel := body.kernel.batch
  cost z := (z.1.map (fun a => body.cost (z.2, a) + 1)).sum + 1
  correct := by
    rintro ⟨xs, x⟩
    induction xs with
    | nil => exact ⟨([], x), 1, .nil x, rfl, by simp⟩
    | cons a xs ih =>
      obtain ⟨_, k, h, rfl, hk⟩ := body.correct (x, a)
      obtain ⟨_, j, ht, rfl, hj⟩ := ih
      refine ⟨(op x a :: xs.map (op x), x), 1 + k + j, .cons h ht, rfl, ?_⟩
      simp only [List.map_cons, List.sum_cons] at hj ⊢
      omega

/-- Traverse a supplied list while capturing a separate immutable parameter.
Each request includes two framing actions and the batch transition. -/
def mapCaptured (op : X → A → B)
    (inner : Algorithm (fun z : X × A => op z.1 z.2)) :
    Algorithm (fun input : List A × X => input.1.map (op input.2)) := by
  let body := ((inner.first X).prepare (fun z : X × A => (z, z.1))).map Prod.swap
  let traversal := (mapWith op body).map Prod.fst
  exact traversal.bound (fun x => (x.1.map (fun a => inner.cost (x.2, a) + 3)).sum + 2)
    (fun x => by
      change (x.1.map (fun a => 1 + inner.cost (x.2, a) + 1 + 1)).sum + 1 + 1 ≤ _
      have eq : (fun a => 1 + inner.cost (x.2, a) + 1 + 1) =
          (fun a => inner.cost (x.2, a) + 3) := by
        funext a
        omega
      rw [eq])

/-- Extract the list from the captured input before starting the traversal. -/
def mapCalls (values : X → List A) (op : X → A → B)
    (inner : Algorithm (fun z : X × A => op z.1 z.2)) :
    Algorithm (fun x => (values x).map (op x)) :=
  ((mapCaptured op inner).prepare (fun x => (values x, x))).bound
    (fun x => ((values x).map (fun a => inner.cost (x, a) + 3)).sum + 3) (by
      intro x
      change 1 + (((values x).map (fun a => inner.cost (x, a) + 3)).sum + 2) ≤ _
      omega)

/-- A stateless map uses a constant marker instead of retaining the input
list. Calls keep their own cost, with just the batch transition per item. -/
def mapItems (op : A → B) (inner : Algorithm op) : Algorithm (List.map op) :=
  let traversal := mapWith (fun (_ : Nat) a => op a) (inner.second Nat)
  ((traversal.prepare (fun xs => (xs, 0))).map Prod.fst).bound
    (fun xs => (xs.map (fun a => inner.cost a + 1)).sum + 3) (by
      intro xs
      change 1 + ((xs.map (fun a => inner.cost a + 1)).sum + 1) + 1 ≤ _
      omega)

end Engine.Algorithm
