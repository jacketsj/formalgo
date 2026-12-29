import Engine.Pays
import Engine.Completion

/-! A weighted bound on mathematical execution prefixes pays for repeated
concrete work, including when private credit passes between steps. -/
namespace Engine.Kernel.Pays

variable {S O A X : Type} {body : Kernel A A} {rep : S → A → Nat → Prop} {time : X → Nat}

/-- Simulate a weighted trajectory, conserving both the concrete credit
and the remaining mathematical work allowance. -/
theorem paths (g : A → Prop) (d : Dynamics S O) (init : X → S) (fee : S → S → Nat)
    (cap : ∀ ⦃x t k⦄, d.Path fee (init x) t k → k ≤ time x)
    (advance : ∃ K : Nat, ∀ s a i, rep s a i → g a → ∃ t b j l,
      d.step s t ∧ body.run a b j ∧ rep t b l ∧ 1 + j + l ≤ i + K * fee s t) :
    (Kernel.loop g body).Pays (fun x a i => rep (init x) a i)
      (fun x b j => ¬ g b ∧ ∃ s, d.Reach (init x) s ∧ rep s b j) time := by
  obtain ⟨K, hk⟩ := advance
  refine ⟨K + 1, ?_⟩
  intro x a i hi
  let I := fun a (w : S × Nat × Nat) => d.Path fee (init x) w.1 w.2.1 ∧ rep w.1 a w.2.2
  let potential := fun (_ : A) (w : S × Nat × Nat) => w.2.2 + K * (time x - w.2.1)
  have move : ∀ a w, I a w → g a → ∃ b v j,
      body.run a b j ∧ I b v ∧ 1 + j + potential b v ≤ potential a w := by
    rintro a ⟨s, spent, credit⟩ ⟨path, related⟩ hg
    obtain ⟨t, b, j, l, hs, hr, ht, work⟩ := hk s a credit related hg
    have next : d.Path fee (init x) t (spent + fee s t) :=
      path.append (.cons hs (.nil _))
    refine ⟨b, (t, spent + fee s t, l), j, hr, ⟨next, ht⟩, ?_⟩
    have bound := cap next
    have eq : time x - spent = fee s t + (time x - (spent + fee s t)) := by omega
    change 1 + j + (l + K * (time x - (spent + fee s t))) ≤ credit + K * (time x - spent)
    rw [eq, Nat.mul_add]
    omega
  obtain ⟨b, ⟨s, spent, credit⟩, n, hr, hg, ⟨path, hs⟩, work⟩ :=
    loop_residual I potential move (a := a) (x := (init x, 0, i)) ⟨.nil _, hi⟩
  refine ⟨b, n, credit, hr, ⟨hg, s, path.reach, hs⟩, ?_⟩
  change n + (credit + K * (time x - spent)) ≤ i + K * (time x - 0) + 1 at work
  rw [Nat.sub_zero] at work
  rw [Nat.add_mul, Nat.mul_succ, Nat.one_mul]
  omega

/-- Lift a local priced operation to an entire traversal. The mathematical
fee includes one unit for each guard test. -/
theorem traverse (g : A → Prop) (d : Dynamics S O) (init : X → S) (cost : S → Nat)
    (cap : ∀ ⦃x t k⦄, d.Path (fun s _ => cost s + 1) (init x) t k → k ≤ time x)
    (step : body.Pays (fun s a i => rep s a i ∧ g a)
      (fun s b j => ∃ t, d.step s t ∧ rep t b j) cost) :
    (Kernel.loop g body).Pays (fun x a i => rep (init x) a i)
      (fun x b j => ¬ g b ∧ ∃ s, d.Reach (init x) s ∧ rep s b j) time := by
  apply paths g d init (fun s _ => cost s + 1) cap
  obtain ⟨K, hk⟩ := step
  refine ⟨K + 1, ?_⟩
  intro s a i hs hg
  obtain ⟨b, j, l, hr, ⟨t, move, ht⟩, work⟩ := hk s a i ⟨hs, hg⟩
  refine ⟨t, b, j, l, move, hr, ht, ?_⟩
  rw [Nat.add_mul, Nat.one_mul]
  omega

end Engine.Kernel.Pays
