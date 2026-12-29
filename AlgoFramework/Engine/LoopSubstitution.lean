import Engine.Call
import Mathlib.Data.Nat.Log

/-! Replace a loop body while retaining its logical trajectory. A
potential pays for the extra work of its replacement, independently
of the original proof of the trajectory and its total work. -/

namespace Engine.Kernel

variable {A S B : Type} {g : S → Prop} {p q : Kernel S S}

/-- Every replacement step preserves the original successor. The
intermediate potential balances cancel over a complete run. -/
theorem Repeat.substitute {x y : S} {k : Nat} (h : Repeat g p x y k)
    (potential : S → Nat) (C : Nat)
    (replace : ∀ s t n, g s → p.run s t n →
      ∃ m, q.run s t m ∧ m + potential t ≤ C * (n + 1) + potential s) :
    ∃ j, Repeat g q x y j ∧ j + potential y ≤ (C + 1) * k + potential x := by
  induction h with
  | stop hg => exact ⟨1, .stop hg, by rw [Nat.mul_one]; omega⟩
  | @step s t u i j hg hb _ ih =>
    obtain ⟨m, hm, hp⟩ := replace s t i hg hb
    obtain ⟨n, hn, ht⟩ := ih
    refine ⟨1 + m + n, .step hg hm hn, ?_⟩
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at hp ht ⊢
    omega

variable {init : A → S} {answer : S → B}

/-- A recurrence's initialization and answer remain the same after
substituting a potential-funded loop body. -/
theorem recurrence_substitute_run (potential : S → Nat) (C : Nat)
    (replace : ∀ s t n, g s → p.run s t n →
      ∃ m, q.run s t m ∧ m + potential t ≤ C * (n + 1) + potential s)
    {x : A} {y : B} {k : Nat} (h : (recurrence init g p answer).run x y k) :
    ∃ j, (recurrence init g q answer).run x y j ∧
      j ≤ (C + 1) * k + potential (init x) := by
  obtain ⟨s, _, _, ⟨u, _, k, hinit, hloop, rfl⟩, hresult, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := hinit
  obtain ⟨rfl, rfl⟩ := hresult
  obtain ⟨j, hq, hp⟩ := Repeat.substitute hloop potential C replace
  refine ⟨1 + j + 1, ⟨s, 1 + j, 1,
    ⟨init x, 1, j, ⟨rfl, rfl⟩, hq, rfl⟩, ⟨rfl, rfl⟩, rfl⟩, ?_⟩
  simp only [Nat.mul_add, Nat.mul_one]
  omega

namespace RunsIn

variable {goal : A → B → Prop} {work : A → Nat}

/-- The original time estimate and one initial potential allowance pay
for the entire substituted recurrence. -/
theorem substituteRecurrence (h : (recurrence init g p answer).RunsIn goal work)
    (potential : S → Nat) (C : Nat)
    (replace : ∀ s t n, g s → p.run s t n →
      ∃ m, q.run s t m ∧ m + potential t ≤ C * (n + 1) + potential s) :
    (recurrence init g q answer).RunsIn goal (fun x => work x + potential (init x)) := by
  obtain ⟨K, hk⟩ := h
  refine ⟨(C + 1) * K + 1, fun x => ?_⟩
  obtain ⟨y, k, hr, hy, hb⟩ := hk x
  obtain ⟨j, hq, hj⟩ := recurrence_substitute_run potential C replace hr
  have hs := Nat.mul_le_mul_left (C + 1) hb
  rw [← Nat.mul_assoc] at hs
  have bound := Nat.mul_le_mul_left ((C + 1) * K)
    (show work x + 1 ≤ work x + potential (init x) + 1 by omega)
  refine ⟨y, j, hq, hy, ?_⟩
  change j ≤ ((C + 1) * K + 1) * (work x + potential (init x) + 1)
  rw [Nat.add_mul, Nat.one_mul]
  omega

variable {next : S → S}

/-- Give an ordinary mathematical update a state-dependent call price.
A constant fee allowance plus the potential decrease pays for each call. -/
theorem repriceRecurrence (h : (recurrence init g (act next) answer).RunsIn goal work)
    (fee potential : S → Nat) (K : Nat)
    (pay : ∀ s, g s → fee s + potential (next s) ≤ K + potential s) :
    (recurrence init g (call next fee) answer).RunsIn goal
      (fun x => work x + potential (init x)) := by
  apply h.substituteRecurrence potential (K + 1)
  rintro s _ _ hg ⟨rfl, rfl⟩
  exact ⟨fee s + 1, call_run next fee s, by
    have paid := pay s hg
    omega⟩

/-- A nonincreasing measure can pay a call price proportional to its
absolute decrease, along with a fixed per-call allowance. -/
theorem repriceRecurrence_difference
    (h : (recurrence init g (act next) answer).RunsIn goal work)
    (fee measure : S → Nat) (K : Nat)
    (mono : ∀ s, g s → measure (next s) ≤ measure s)
    (pay : ∀ s, g s → fee s ≤ K + (measure s - measure (next s))) :
    (recurrence init g (call next fee) answer).RunsIn goal
      (fun x => work x + measure (init x)) :=
  h.repriceRecurrence fee measure K (fun s hg => by
    have hm := mono s hg
    have hp := pay s hg
    omega)

private theorem log2_mono {a b : Nat} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le (by omega)) h)

/-- A logarithmic potential gives the same account when fees are
bounded by decreases in the logarithm of a nonincreasing measure. -/
theorem repriceRecurrence_log2
    (h : (recurrence init g (act next) answer).RunsIn goal work)
    (fee measure : S → Nat) (K : Nat)
    (mono : ∀ s, g s → measure (next s) ≤ measure s)
    (pay : ∀ s, g s → fee s ≤ K + ((measure s).log2 - (measure (next s)).log2)) :
    (recurrence init g (call next fee) answer).RunsIn goal
      (fun x => work x + (measure (init x)).log2) :=
  h.repriceRecurrence_difference fee (fun s => (measure s).log2) K
    (fun s hg => log2_mono (mono s hg)) pay

end RunsIn
end Engine.Kernel
