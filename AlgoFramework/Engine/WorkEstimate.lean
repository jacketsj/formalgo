import Engine.Order
import Engine.Algorithm

/-! Compositional comparisons of mathematical work estimates. A uniform
coefficient pays for constant work even when the estimated quantity is zero. -/
namespace Engine

/-- A uniform constant-factor bound, including a constant additive unit. -/
def Dominated {A : Type} (f g : A → Nat) : Prop :=
  ∃ C : Nat, ∀ x, f x ≤ C * (g x + 1)

namespace Dominated
variable {A B : Type} {f g h k : A → Nat}

theorem refl (f : A → Nat) : Dominated f f :=
  ⟨1, fun x => by simpa only [Nat.one_mul] using Nat.le_succ (f x)⟩

theorem of_le (le : ∀ x, f x ≤ g x) : Dominated f g :=
  ⟨1, fun x => by simpa only [Nat.one_mul] using Nat.le_trans (le x) (Nat.le_succ (g x))⟩

theorem const (n : Nat) (g : A → Nat) : Dominated (fun _ => n) g := by
  refine ⟨n, fun x => ?_⟩
  rw [Nat.mul_add, Nat.mul_one]
  exact Nat.le_add_left _ _

theorem trans (left : Dominated f g) (right : Dominated g h) : Dominated f h := by
  obtain ⟨C, hc⟩ := left
  obtain ⟨D, hd⟩ := right
  refine ⟨C * (D + 1), fun x => Nat.le_trans (hc x) ?_⟩
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [Nat.add_mul, Nat.one_mul]
  have hx := hd x
  omega

/-- Enlarge an estimate pointwise while retaining its existing coefficient. -/
theorem weaken (bound : Dominated f g) (le : ∀ x, g x ≤ h x) : Dominated f h := by
  obtain ⟨C, hc⟩ := bound
  exact ⟨C, fun x => Nat.le_trans (hc x) (Nat.mul_le_mul_left C (Nat.add_le_add_right (le x) 1))⟩

theorem add (left : Dominated f h) (right : Dominated g h) : Dominated (fun x => f x + g x) h := by
  obtain ⟨C, hc⟩ := left
  obtain ⟨D, hd⟩ := right
  refine ⟨C + D, fun x => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add (hc x) (hd x)

theorem max (left : Dominated f h) (right : Dominated g h) :
    Dominated (fun x => max (f x) (g x)) h := by
  obtain ⟨C, hc⟩ := left
  obtain ⟨D, hd⟩ := right
  exact ⟨Nat.max C D, fun x => Nat.max_le.mpr
    ⟨Nat.le_trans (hc x) (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)),
     Nat.le_trans (hd x) (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))⟩⟩

theorem scale (bound : Dominated f g) (n : Nat) : Dominated (fun x => n * f x) g := by
  obtain ⟨C, hc⟩ := bound
  refine ⟨n * C, fun x => ?_⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left n (hc x)

theorem left (bound : Dominated f g) (r : A → Nat) : Dominated f (fun x => g x + r x) :=
  bound.weaken (fun _ => Nat.le_add_right _ _)

theorem right (bound : Dominated f g) (r : A → Nat) : Dominated f (fun x => r x + g x) :=
  bound.weaken (fun _ => Nat.le_add_left _ _)

theorem maxLeft (bound : Dominated f g) (r : A → Nat) :
    Dominated f (fun x => Nat.max (g x) (r x)) :=
  bound.weaken (fun _ => Nat.le_max_left _ _)

theorem maxRight (bound : Dominated f g) (r : A → Nat) :
    Dominated f (fun x => Nat.max (r x) (g x)) :=
  bound.weaken (fun _ => Nat.le_max_right _ _)

/-- Multiplication accounts for the constant terms in both factors. -/
theorem product (left : Dominated f g) (right : Dominated h k) :
    Dominated (fun x => f x * h x) (fun x => (g x + 1) * (k x + 1)) := by
  obtain ⟨C, hc⟩ := left
  obtain ⟨D, hd⟩ := right
  refine ⟨C * D, fun x => ?_⟩
  calc
    f x * h x ≤ (C * (g x + 1)) * (D * (k x + 1)) := Nat.mul_le_mul (hc x) (hd x)
    _ = (C * D) * ((g x + 1) * (k x + 1)) := by simp only [Nat.mul_assoc, Nat.mul_left_comm]
    _ ≤ (C * D) * ((g x + 1) * (k x + 1) + 1) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

/-- Every comparison holds after preparing its input through a function. -/
theorem comp (bound : Dominated f g) (view : B → A) :
    Dominated (fun x => f (view x)) (fun x => g (view x)) := by
  obtain ⟨C, hc⟩ := bound
  exact ⟨C, fun x => hc (view x)⟩

end Dominated

namespace Kernel
variable {A B : Type} {p : Kernel A B} {goal : A → B → Prop} {cost time : A → Nat}

/-- Turn an exact work proof into an asymptotic work specification. -/
theorem Solves.within (h : p.Solves goal cost) (estimate : Dominated cost time) :
    p.RunsIn goal time := by
  obtain ⟨C, hc⟩ := estimate
  exact ⟨C, h.bound hc⟩

theorem RunsIn.within (h : p.RunsIn goal cost) (estimate : Dominated cost time) :
    p.RunsIn goal time := by
  obtain ⟨C, hc⟩ := estimate
  exact h.bound C hc

end Kernel

namespace Algorithm
variable {A B : Type} {f : A → B} {goal : A → B → Prop} {time : A → Nat}

/-- Retain the result of a mathematical plan while coarsening its cost. -/
theorem within (a : Algorithm f) (estimate : Dominated a.cost time) :
    a.kernel.RunsIn (fun x y => y = f x) time :=
  a.correct.within estimate

theorem solvesWithin (a : Algorithm f) (valid : ∀ x, goal x (f x))
    (estimate : Dominated a.cost time) :
    a.kernel.RunsIn goal time :=
  (a.solves valid).within estimate

end Algorithm
end Engine
