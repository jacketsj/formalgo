import Engine.Triple
import Engine.Domain

/-! A running time guarantee on the represented inputs. The result is
stated on the public domain. The implementation's resource estimate can
be inspected and replaced before a model is selected. -/
namespace Engine.Kernel
variable {A B X : Type} {p : Kernel A B} {d : Domain X A} {P : X → A → Prop}
    {Q : X → B → Prop} {cost : X → Nat} {time : A → Nat}

/-- The constant-factor version of `SolvesOn`. -/
def RunsOn (p : Kernel A B) (d : Domain X A) (goal : X → B → Prop) (time : A → Nat) :=
  ∃ K : Nat, p.SolvesOn d goal (fun a => K * (time a + 1))

theorem SolvesOn.runsOn (h : p.SolvesOn d Q time) : p.RunsOn d Q time :=
  ⟨1, h.bound (fun _ => by simp)⟩

/-- The initial representation may use any assertion that holds on the
chosen domain. No intermediate state or logical witnesses are encoded. -/
theorem Triple.on (h : p.Triple P Q cost) (domain : Domain X A)
    (ready : ∀ x, P x (domain.encode x))
    (budget : A → Nat) (price : ∀ x, cost x ≤ budget (domain.encode x)) :
    p.RunsOn domain Q budget := by
  obtain ⟨K, hk⟩ := h
  refine ⟨K, fun x => (hk x _ (ready x)).weaken (fun _ hy => hy) ?_⟩
  exact Nat.mul_le_mul_left K (Nat.add_le_add_right (price x) 1)

/-- A proof under an input hypothesis gives a theorem on its subtype. -/
theorem Triple.restrict {valid : A → Prop} {goal : A → B → Prop}
    (h : p.Triple (fun x a => x = a ∧ valid x) goal time)
    (sample : Subtype valid) :
    p.RunsOn (Domain.subtype valid sample) (fun x => goal x.val) time := by
  obtain ⟨K, hk⟩ := h
  exact ⟨K, fun x => hk x.val x.val ⟨rfl, x.property⟩⟩

/-- Use a deterministic plan at a cut described by a relation. -/
theorem _root_.Engine.Algorithm.triple {f : A → B} (a : Algorithm f)
    (post : ∀ x s, P x s → Q x (f s)) (bound : ∀ x s, P x s → a.cost s ≤ cost x) :
    a.kernel.Triple P Q cost := by
  apply Triple.of_meets
  intro x s hp
  exact (a.correct s).weaken (by rintro _ rfl; exact post x s hp) (bound x s hp)

end Engine.Kernel
