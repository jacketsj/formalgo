import Engine.Randomized
import Engine.RecursiveContract

/-!
# Probability laws for bounded binary recursion

A draw selects two subproblems. Either child may already have an
answer. For a given depth, the recursive value is the family of
laws at that depth. The successor equation uses the previous law
twice with fresh draws. This is a mathematical specification.
The rank counts depth. Work and failure bounds count both calls.
-/

namespace Engine

/-- A binary random procedure with an explicit depth limit. -/
structure BinaryLaw (S E B : Type) where
  stop : S → Bool
  finish : S → B
  draw : S → PMF E
  left : S → E → S ⊕ B
  right : S → E → S ⊕ B
  merge : S → E → B → B → B

namespace BinaryLaw

variable {S E B : Type}

/-- A child is either recursive or already solved. -/
noncomputable def child (f : S → PMF B) : S ⊕ B → PMF B :=
  Sum.elim f PMF.pure

/-- Evaluate both children conditionally on the parent's draw. -/
noncomputable def step (a : BinaryLaw S E B) (f : S → PMF B) (x : S) : PMF B :=
  if a.stop x then PMF.pure (a.finish x)
  else (a.draw x).bind fun e =>
    (child f (a.left x e)).bind fun l =>
      (child f (a.right x e)).map (a.merge x e l)

/-- A single recursive equation for the family of conditional laws. -/
noncomputable def model (a : BinaryLaw S E B) : Recursive ℕ (S → PMF B) where
  rank := id
  step
    | 0 => .done fun x => PMF.pure (a.finish x)
    | k + 1 => .recur k a.step
  decrease := by rintro (_ | k) <;> simp

/-- Conditional output distribution with k remaining levels. -/
noncomputable def run (a : BinaryLaw S E B) (k : ℕ) (x : S) : PMF B :=
  letI : Inhabited (S → PMF B) := ⟨fun s => PMF.pure (a.finish s)⟩
  a.model.eval k x

-- Sketch: These are the base and successor equations of the framework model.
theorem run_zero (a : BinaryLaw S E B) (x : S) :
    a.run 0 x = PMF.pure (a.finish x) := by
  letI : Inhabited (S → PMF B) := ⟨fun s => PMF.pure (a.finish s)⟩
  unfold run
  rw [a.model.unfold_eval]
  rfl

theorem run_succ (a : BinaryLaw S E B) (k : ℕ) (x : S) :
    a.run (k + 1) x = a.step (a.run k) x := by
  letI : Inhabited (S → PMF B) := ⟨fun s => PMF.pure (a.finish s)⟩
  unfold run
  rw [a.model.unfold_eval]
  rfl

/-- A finished child consumes no more of the recursive work budget. -/
def weight (w : S → ℕ) : S ⊕ B → ℕ := Sum.elim w (fun _ => 0)

/-- Validity of the remaining subproblem. -/
def ready (pre : S → Prop) : S ⊕ B → Prop := Sum.elim pre (fun _ => True)

/-- A completed child's result is the supplied answer. -/
def answer (post : S → B → Prop) : S ⊕ B → B → Prop :=
  Sum.elim post (fun b y => y = b)

/-- Structural assumptions for accounting. The mass may count vertices
for error analysis and weighted incidences for work. -/
structure Splits (a : BinaryLaw S E B) (w : S → ℕ) : Prop where
  positive : ∀ x, a.stop x = false → 0 < w x
  children : ∀ x e, a.stop x = false → e ∈ (a.draw x).support →
    weight w (a.left x e) + weight w (a.right x e) ≤ w x

end BinaryLaw
end Engine
