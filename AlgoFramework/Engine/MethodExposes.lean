import Engine.Method

/-!
# Changing the storage of a method result

An observation of the concrete answer recovers the whole reference
method. The statement is intensional at the service interface, so
it preserves even the order of requests and behavior on arbitrary
replies. A proof can observe efficient intermediate buffers without
allocating their logical images during execution.
-/

namespace Engine.Method

variable {Q : Type} {R : Q → Type} {A B C D : Type}

/-- Project the concrete response, retaining every service request. -/
def Exposes (read : A → B) (p : Method R A) (q : Method R B) : Prop :=
  (p >>= fun a => pure (read a)) = q

namespace Exposes

variable {read : A → B} {view : C → D} {p : Method R A} {q : Method R B}

-- Sketch: Pure answers need just a pointwise observation equation.
theorem ret {a : A} {b : B} (h : read a = b) :
    Exposes read (pure a : Method R A) (pure b) := by
  simp only [Exposes, pure_bind, h]

-- Sketch: Project the second result after moving the first observation
-- through its continuation by associativity.
theorem bind (h : Exposes read p q) {f : A → Method R C} {g : B → Method R D}
    (k : ∀ a, Exposes view (f a) (g (read a))) :
    Exposes view (p >>= f) (q >>= g) := by
  unfold Exposes at *
  rw [← h, bind_assoc, bind_assoc]
  exact congrArg (fun i => p >>= i) (funext fun a => by rw [pure_bind]; exact k a)

-- Sketch: A shared prefix needs no change of representation.
theorem same {f : A → Method R C} {g : A → Method R D}
    (k : ∀ a, Exposes view (f a) (g a)) :
    Exposes view (p >>= f) (p >>= g) := by
  unfold Exposes at *
  rw [bind_assoc]
  exact congrArg (fun i => p >>= i) (funext k)

-- Sketch: If the final observation is the identity then the methods
-- themselves are equal.
theorem eq {q : Method R A} (h : Exposes id p q) : p = q := by
  unfold Exposes at h
  simpa only [id_eq, bind_pure] using h

-- Sketch: Substitute the reference method and fuse the observation
-- into its continuation without constructing an intermediate value.
theorem finish (h : Exposes read p q) {f : A → Method R C} {g : B → Method R C}
    (k : ∀ a, f a = g (read a)) : (p >>= f) = (q >>= g) := by
  unfold Exposes at h
  rw [← h, bind_assoc]
  exact congrArg (fun i => p >>= i) (funext fun a => by rw [pure_bind]; exact k a)

end Exposes
end Engine.Method
