import Engine.WorkEstimate

/-! Aggregate work estimates over an arbitrary list of tasks. -/
namespace Engine.ListWork

universe u
variable {A : Type u}

/-- A bound on the cost of using any member of a collection. Repeating
an existing member does not change this bound. -/
def peak (size : A → Nat) : List A → Nat
  | [] => 0
  | x :: xs => max (size x) (peak size xs)

@[simp] theorem peak_nil (size : A → Nat) : peak size [] = 0 := rfl

@[simp] theorem peak_cons (size : A → Nat) (a : A) (xs : List A) :
    peak size (a :: xs) = max (size a) (peak size xs) := rfl

theorem peak_le {size : A → Nat} {xs : List A} {n : Nat} :
    peak size xs ≤ n ↔ ∀ x ∈ xs, size x ≤ n := by
  induction xs <;> simp [Nat.max_le, *]

theorem le_peak (size : A → Nat) {a : A} {xs : List A} (h : a ∈ xs) :
    size a ≤ peak size xs :=
  peak_le.mp le_rfl _ h

theorem add (xs : List A) (f g : A → Nat) :
    (xs.map (fun a => f a + g a)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih => simp [ih, Nat.add_assoc, Nat.add_left_comm]

theorem scale (xs : List A) (c : Nat) (f : A → Nat) :
    (xs.map (fun a => c * f a)).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih => simp [ih, Nat.mul_add]

theorem scaleRight (xs : List A) (c : Nat) (f : A → Nat) :
    (xs.map (fun a => f a * c)).sum = (xs.map f).sum * c := by
  simpa only [Nat.mul_comm] using scale xs c f

theorem constant (xs : List A) (c : Nat) :
    (xs.map (fun _ => c)).sum = c * xs.length := by
  rw [List.map_const', List.sum_replicate_nat, Nat.mul_comm]

theorem flatten (xs : List (List A)) : (xs.map List.length).sum = xs.flatten.length :=
  List.length_flatten.symm

/-- Valid indices enumerate the original items in order, regardless of the
fallback used for out-of-range reads. -/
theorem indices (xs : List A) (z : A) (f : A → Nat) :
    ((List.range xs.length).map (fun i => f ((xs[i]?).getD z))).sum = (xs.map f).sum := by
  congr 1
  apply List.ext_getElem
  · simp
  · intro i _ hi
    have hlt : i < xs.length := by simpa using hi
    simp only [List.getElem_map, List.getElem_range, List.getElem?_eq_getElem hlt,
      Option.getD_some]

private theorem sum_le (xs : List A) (f g : A → Nat)
    (h : ∀ a ∈ xs, f a ≤ g a) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    exact Nat.add_le_add (h a List.mem_cons_self) (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

end Engine.ListWork

namespace Engine.Dominated

variable {X A : Type}

/-- A uniform local comparison, possibly depending on the entire input,
bounds aggregate work. Each item may incur one unit of additive overhead. -/
theorem sumWith {f g : X → A → Nat}
    (h : Dominated (fun z : X × A => f z.1 z.2) (fun z => g z.1 z.2))
    (items : X → List A) :
    Dominated (fun x => ((items x).map (f x)).sum)
      (fun x => ((items x).map (g x)).sum + (items x).length) := by
  obtain ⟨C, hc⟩ := h
  refine ⟨C, fun x => ?_⟩
  calc
    ((items x).map (f x)).sum ≤ ((items x).map (fun a => C * (g x a + 1))).sum :=
      ListWork.sum_le (items x) _ _ (fun a _ => hc (x, a))
    _ = C * (((items x).map (g x)).sum + (items x).length) := by
      rw [ListWork.scale, ListWork.add, ListWork.constant, Nat.one_mul]
    _ ≤ C * (((items x).map (g x)).sum + (items x).length + 1) :=
      Nat.mul_le_mul_left C (Nat.le_succ _)

/-- Aggregate a comparison that depends on the current item alone. -/
theorem sum {f g : A → Nat} (h : Dominated f g) (items : X → List A) :
    Dominated (fun x => ((items x).map f).sum)
      (fun x => ((items x).map g).sum + (items x).length) :=
  sumWith (f := fun _ a => f a) (g := fun _ a => g a) (h.comp Prod.snd) items

end Engine.Dominated
