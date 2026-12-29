import Engine.Probability
import Engine.Algorithm
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! Random seeds are ordinary kernel inputs. The execution contract is
pathwise, while a separate probability certificate bounds the mass of
seeds on which a mathematically permitted response could be incorrect. -/

namespace Engine
open scoped ENNReal

namespace Almost
variable {S T : Type} {draw : PMF S} {P Q : S → Prop} {δ : ℝ≥0∞}

/-- Transfer a high-probability predicate using an implication that
needs to hold only on the support of the distribution. -/
theorem monoOn (h : Almost draw P δ) (imp : ∀ s ∈ draw.support, P s → Q s) :
    Almost draw Q δ := by
  apply le_trans (PMF.toOuterMeasure_mono draw ?_) h
  intro s hs
  exact fun hp => hs.1 (imp s hs.2 hp)

/-- A deterministic observation of a random draw inherits its law. -/
theorem map {Q : T → Prop} (f : S → T) (h : Almost draw (fun s => Q (f s)) δ) :
    Almost (draw.map f) Q δ := by
  unfold Almost at *
  rw [PMF.toOuterMeasure_map_apply]
  exact h

end Almost

namespace Kernel
variable {A B C S T : Type}

/-- A kernel solves its mathematical postcondition on every input and
seed. On good seeds, every response satisfying that postcondition meets
the probabilistic goal. -/
structure Randomized (p : Kernel (A × S) B) (post : A × S → B → Prop)
    (budget : A × S → Nat) (draw : A → PMF S) (goal : A → B → Prop)
    (δ : ℝ≥0∞) : Prop where
  pathwise : p.Solves post budget
  almost : ∀ a, Almost (draw a) (fun s => ∀ y, post (a, s) y → goal a y) δ

/-- A deterministic choice of permitted response, on the support of the
seed law, satisfies the same probability bound. -/
theorem Randomized.law {p : Kernel (A × S) B} {P : A × S → B → Prop}
    {budget : A × S → Nat} {draw : A → PMF S} {G : A → B → Prop} {δ : ℝ≥0∞}
    (h : p.Randomized P budget draw G δ) (f : A × S → B)
    (fits : ∀ a s, s ∈ (draw a).support → P (a, s) (f (a, s))) :
    ∀ a, Almost ((draw a).map (fun s => f (a, s))) (G a) δ :=
  fun a => Almost.map _ ((h.almost a).monoOn (fun s hs good => good _ (fits a s hs)))

/-- Run two stages with two supplied seeds. The second seed is carried
unchanged through the first stage; no sampling operation is implicit. -/
def seedThen (p : Kernel (A × S) B) (q : Kernel (B × T) C) : Kernel (A × S × T) C :=
  ((p.first T).thenDo q).prepare (fun x => ((x.1, x.2.1), x.2.2))

theorem Solves.seedThen {p : Kernel (A × S) B} {q : Kernel (B × T) C}
    {P : A × S → B → Prop} {Q : B × T → C → Prop}
    {budget : A × S → Nat} {later : B × T → Nat}
    (h : p.Solves P budget) (next : q.Solves Q later) (estimate : A × S × T → Nat)
    (fits : ∀ x y, P (x.1, x.2.1) y → later (y, x.2.2) ≤ estimate x) :
    (seedThen p q).Solves
      (fun x z => ∃ y, P (x.1, x.2.1) y ∧ Q (y, x.2.2) z)
      (fun x => 1 + (budget (x.1, x.2.1) + estimate x)) := by
  intro x
  obtain ⟨y, i, hp, hy, hi⟩ := h (x.1, x.2.1)
  obtain ⟨z, j, hq, hz, hj⟩ := next (y, x.2.2)
  refine ⟨z, 1 + (i + j), ?_, ⟨y, hy, hz⟩,
    Nat.add_le_add_left (Nat.add_le_add hi (hj.trans (fits x y hy))) 1⟩
  exact ⟨((x.1, x.2.1), x.2.2), 1, i + j, ⟨rfl, rfl⟩,
    ⟨(y, x.2.2), i, j, ⟨hp, rfl⟩, hq, rfl⟩, rfl⟩

namespace Randomized

variable {p : Kernel (A × S) B} {q : Kernel (B × T) C}
  {P : A × S → B → Prop} {Q : B × T → C → Prop}
  {budget : A × S → Nat} {later : B × T → Nat}
  {draw : A → PMF S} {G : A → B → Prop} {H : A → C → Prop}
  {δ ε : ℝ≥0∞}

/-- Compose stages using a conditional law for the second seed. For a
relational first postcondition the conditional good-seed predicate must
cover all its permitted intermediate responses simultaneously. -/
theorem thenDo (h : p.Randomized P budget draw G δ)
    (pathwise : q.Solves Q later) (estimate : A × S × T → Nat)
    (fits : ∀ x y, P (x.1, x.2.1) y → later (y, x.2.2) ≤ estimate x)
    (next : A → S → PMF T)
    (conditional : ∀ a s, s ∈ (draw a).support →
      (∀ y, P (a, s) y → G a y) →
      Almost (next a s) (fun t => ∀ y z, P (a, s) y → Q (y, t) z → H a z) ε) :
    (seedThen p q).Randomized
      (fun x z => ∃ y, P (x.1, x.2.1) y ∧ Q (y, x.2.2) z)
      (fun x => 1 + (budget (x.1, x.2.1) + estimate x))
      (fun a => (draw a).bind fun s => (next a s).map fun t => (s, t)) H (δ + ε) where
  pathwise := h.pathwise.seedThen pathwise estimate fits
  almost := by
    intro a
    apply (h.almost a).bind
    intro s hs good
    apply Almost.map
    apply (conditional a s hs good).monoOn
    intro t _ valid z hz
    obtain ⟨y, hy, hq⟩ := hz
    exact valid y z hy hq

/-- With a graph postcondition for the first stage, the conditional seed
law can be the second stage's own law at the determined response. -/
theorem thenDoGraph {f : A × S → B} {draw' : B → PMF T} {G' : B → C → Prop}
    (h : p.Randomized (fun x y => y = f x) budget draw G δ)
    (next : q.Randomized Q later draw' G' ε)
    (post : ∀ a y z, G a y → G' y z → H a z) :
    (seedThen p q).Randomized
      (fun x z => Q (f (x.1, x.2.1), x.2.2) z)
      (fun x => 1 + (budget (x.1, x.2.1) + later (f (x.1, x.2.1), x.2.2)))
      (fun a => (draw a).bind fun s => (draw' (f (a, s))).map fun t => (s, t))
      H (δ + ε) := by
  have cert := h.thenDo next.pathwise (fun x => later (f (x.1, x.2.1), x.2.2))
    (by rintro x y rfl; exact le_rfl) (fun a s => draw' (f (a, s))) (H := H)
    (by
      intro a s hs good
      apply (next.almost (f (a, s))).monoOn
      intro t ht valid y z hy hz
      subst y
      exact post a _ z (good _ rfl) (valid z hz))
  refine ⟨cert.pathwise.refine ?_, fun a => (cert.almost a).monoOn ?_⟩
  · rintro x z ⟨y, rfl, hz⟩
    exact hz
  · intro s hs good z hz
    exact good z ⟨f (a, s.1), rfl, hz⟩

end Randomized
end Kernel

namespace Algorithm
variable {A B S : Type} {f : A × S → B}

/-- A deterministic algorithm plan already supplies the full pathwise
graph specification; only the mathematical seed law remains to prove. -/
theorem randomized (plan : Algorithm f) (draw : A → PMF S) (goal : A → B → Prop)
    {δ : ℝ≥0∞} (h : ∀ a, Almost (draw a) (fun s => goal a (f (a, s))) δ) :
    plan.kernel.Randomized (fun x y => y = f x) plan.cost draw goal δ where
  pathwise := plan.correct
  almost := fun a => (h a).monoOn (fun _ _ good _ hy => hy.symm ▸ good)

end Algorithm
end Engine
