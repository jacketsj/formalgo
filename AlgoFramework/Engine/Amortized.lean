import Engine.Duration

namespace Engine.Dynamics
variable {S T U O P V : Type*} {a : Dynamics S O} {b : Dynamics T P}
    {c : Dynamics U V}

/-- Match each fine step by a coarse path and pay for it using the coarse
charge and the drop in stored credit. A representation witness records how
much credit it carries. -/
structure Amortizes (b : Dynamics T P) (a : Dynamics S O)
    (rep : T → S → Nat → Prop) (fineFee : T → T → Nat) (coarseFee : S → S → Nat)
    (factor : Nat) : Prop where
  step : ∀ t u s k, rep t s k → b.step t u →
    ∃ v m l, a.Path coarseFee s v m ∧ rep u v l ∧ fineFee t u + l ≤ k + factor * m

namespace Amortizes
variable {rep : T → S → Nat → Prop} {fineFee : T → T → Nat}
    {coarseFee : S → S → Nat} {factor : Nat}

/-- Use a potential determined by the fine state as the stored credit. -/
theorem ofPotential {rel : T → S → Prop} {credit : T → Nat}
    (step : ∀ t u s, rel t s → b.step t u →
      ∃ v m, a.Path coarseFee s v m ∧ rel u v ∧
        fineFee t u + credit u ≤ credit t + factor * m) :
    b.Amortizes a (fun t s k => rel t s ∧ k = credit t) fineFee coarseFee factor where
  step := by
    rintro t u s _ ⟨related, rfl⟩ move
    obtain ⟨v, m, path, related', paid⟩ := step t u s related move
    exact ⟨v, m, credit u, path, ⟨related', rfl⟩, paid⟩

/-- The intermediate credits cancel along a fine path. -/
theorem path (h : b.Amortizes a rep fineFee coarseFee factor)
    {t u : T} {n : Nat} (p : b.Path fineFee t u n) {s : S} {k : Nat}
    (init : rep t s k) :
    ∃ v m l, a.Path coarseFee s v m ∧ rep u v l ∧ n + l ≤ k + factor * m := by
  induction p generalizing s k with
  | nil t => exact ⟨s, 0, k, .nil s, init, by simp⟩
  | @cons t u v n move rest ih =>
    obtain ⟨s', m, l, initialPath, related, first⟩ := h.step t u s k init move
    obtain ⟨s'', m', l', suffix, related', later⟩ := ih related
    refine ⟨s'', m + m', l', initialPath.append suffix, related', ?_⟩
    rw [Nat.mul_add]
    omega

theorem bound (h : b.Amortizes a rep fineFee coarseFee factor)
    {cap : S → Nat} (bounded : a.Bounded coarseFee cap)
    {t u : T} {n : Nat} (p : b.Path fineFee t u n) {s : S} {k : Nat}
    (init : rep t s k) :
    n ≤ k + factor * cap s := by
  obtain ⟨v, m, l, coarse, _, paid⟩ := h.path p init
  have le := Nat.mul_le_mul_left factor (bounded coarse)
  omega

/-- Related initial states with bounded credit give a uniform fine-system bound. -/
theorem bounded (h : b.Amortizes a rep fineFee coarseFee factor)
    {cap : S → Nat} (coarseBound : a.Bounded coarseFee cap) (budget : T → Nat)
    (start : ∀ t, ∃ s k, rep t s k ∧ k + factor * cap s ≤ budget t) :
    b.Bounded fineFee budget := by
  intro t u n p
  obtain ⟨s, k, related, le⟩ := start t
  exact Nat.le_trans (h.bound coarseBound p related) le

/-- Compose the representation witnesses and scale the second credit by the
first simulation's cost factor. -/
theorem trans {link : U → T → Nat → Prop} {fee : U → U → Nat} {scale : Nat}
    (left : c.Amortizes b link fee fineFee scale)
    (right : b.Amortizes a rep fineFee coarseFee factor) :
    c.Amortizes a
      (fun u s total => ∃ t k l, link u t k ∧ rep t s l ∧ total = k + scale * l)
      fee coarseFee (scale * factor) where
  step := by
    rintro u v s _ ⟨t, k, l, hu, hs, rfl⟩ move
    obtain ⟨w, m, k', middle, hw, paid⟩ := left.step u v t k hu move
    obtain ⟨x, n, l', coarse, hx, charge⟩ := right.path middle hs
    refine ⟨x, n, k' + scale * l', coarse, ⟨w, k', l', hw, hx, rfl⟩, ?_⟩
    have scaled := Nat.mul_le_mul_left scale charge
    simp only [Nat.mul_add, Nat.mul_assoc] at scaled ⊢
    omega

end Amortizes

/-- Reprice a move by a uniform amortized rate. No second dynamics or
representation witness needs to appear in the author's proof. -/
theorem Duration.amortize {rounds : S → Nat} (h : a.Duration rounds)
    (price : S → S → Nat) (credit : S → Nat) (rate : Nat)
    (pays : ∀ s t, a.step s t → price s t + credit t ≤ credit s + rate) :
    a.Bounded price (fun s => credit s + rate * rounds s) := by
  have same : a.Amortizes a (fun s t k => s = t ∧ k = credit s) price (fun _ _ => 1) rate := by
    apply Amortizes.ofPotential
    rintro s t _ rfl move
    exact ⟨t,_,.cons move (.nil _),rfl,by simpa using pays s t move⟩
  exact same.bounded h _ (fun s => ⟨s,credit s,⟨rfl,rfl⟩,le_rfl⟩)

end Engine.Dynamics
