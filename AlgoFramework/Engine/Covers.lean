import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Replacing proof-filtered samples in adaptive randomized programs

A partial reference sampler may reject samples that the implementation
continues to use. Compare failure probabilities after arbitrary continuations.
A rejected reference sample already costs one, so it imposes no condition
on the corresponding implementation branch.
-/
namespace Engine

variable {A B C D : Type}

/-- The implementation q covers every successful reference branch of p
after projecting its witness with f. -/
def Covers (f : A → B) (p : PMF (Option A)) (q : PMF (Option B)) : Prop :=
  ∀ {T : Type} (u : Option A → PMF (Option T)) (v : Option B → PMF (Option T)),
    u none none = 1 → (∀ a, v (some (f a)) none ≤ u (some a) none) →
    q.bind v none ≤ p.bind u none

namespace Covers

variable {f : A → B} {p : PMF (Option A)} {q : PMF (Option B)}

theorem pure (f : A → B) (x : A) :
    Covers f (PMF.pure (some x)) (PMF.pure (some (f x))) := by
  intro T u v _ h
  simpa only [PMF.pure_bind] using h x

-- Sketch: It suffices to compare continuations at each shared draw.
theorem mixture {X : Type} (d : PMF X) {l : X → PMF (Option A)} {r : X → PMF (Option B)}
    (h : ∀ x, Covers f (l x) (r x)) : Covers f (d.bind l) (d.bind r) := by
  intro T u v hu hv
  rw [PMF.bind_bind, PMF.bind_bind, PMF.bind_apply, PMF.bind_apply]
  exact ENNReal.tsum_le_tsum fun x => mul_le_mul_right (h x u v hu hv) _

theorem reject (f : A → B) (q : PMF (Option B)) :
    Covers f (PMF.pure none) q := by
  intro T u v hu _
  rw [PMF.pure_bind, hu]
  exact PMF.coe_le_one _ _

theorem self (p : PMF (Option A)) : Covers id p p := by
  intro T u v hu hv
  rw [PMF.bind_apply, PMF.bind_apply]
  apply ENNReal.tsum_le_tsum
  intro x
  apply mul_le_mul_right
  cases x with
  | none => rw [hu]; exact PMF.coe_le_one _ _
  | some a => exact hv a

-- Sketch: Push the observations into the continuations.
theorem map (h : Covers f p q) {g : C → D} (l : A → C) (r : B → D)
    (he : ∀ x, r (f x) = g (l x)) :
    Covers g (p.map (Option.map l)) (q.map (Option.map r)) := by
  intro T u v hu hv
  rw [PMF.bind_map, PMF.bind_map]
  apply h _ _ hu
  intro a
  simpa only [Function.comp_apply, Option.map_some, he] using hv (l a)

noncomputable def resume (k : A → PMF (Option C)) : Option A → PMF (Option C)
  | none => PMF.pure none
  | some a => k a

-- Sketch: Propagate the comparison through both calls. Failing
-- before the second draw is absorbing in the reference program.
theorem bind (h : Covers f p q) {g : C → D} {l : A → PMF (Option C)}
    {r : B → PMF (Option D)} (hn : ∀ x, Covers g (l x) (r (f x))) :
    Covers g (p.bind (resume l)) (q.bind (resume r)) := by
  intro T u v hu hv
  rw [PMF.bind_bind, PMF.bind_bind]
  apply h
  · simpa only [resume, PMF.pure_bind] using hu
  · exact fun a => hn a u v hu hv

end Covers
end Engine
