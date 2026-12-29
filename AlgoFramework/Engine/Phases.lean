import Engine.Duration
import Mathlib.Data.Nat.Size

/-! Progress over whole phases. Intermediate steps may leave the measure
unchanged or even increase it. -/
namespace Engine.Dynamics
variable {S O : Type*} {a : Dynamics S O} {s t : S} {n k : Nat}

@[simp] theorem steps_zero : a.Steps s t 0 ↔ s = t := by
  constructor
  · intro p
    generalize e : 0 = m at p
    cases p with
    | nil => rfl
    | cons => change 0 = 1 + _ at e; omega
  · rintro rfl
    exact .nil _

@[simp] theorem steps_succ : a.Steps s t (n+1) ↔ ∃ u, a.step s u ∧ a.Steps u t n := by
  constructor
  · intro p
    generalize e : n + 1 = m at p
    cases p with
    | nil => omega
    | @cons _ u _ k h q =>
      change n + 1 = 1 + k at e
      exact ⟨u,h,by rwa [show n = k by omega]⟩
  · rintro ⟨u,h,q⟩
    rw [Nat.add_comm]
    exact .cons h q

theorem Path.cut (p : a.Steps s t n) (le : k ≤ n) :
    ∃ u, a.Steps s u k ∧ a.Steps u t (n - k) := by
  induction k generalizing s n with
  | zero => exact ⟨s,.nil _,p⟩
  | succ k ih =>
    cases p with
    | nil => omega
    | @cons _ v _ m h tail =>
      change k + 1 ≤ 1 + m at le
      obtain ⟨u,f,g⟩ := ih tail (by omega)
      exact ⟨u,by rw [Nat.add_comm]; exact .cons h f,
        by simpa [Nat.add_comm 1] using g⟩

theorem byBlocks (a : Dynamics S O) (span : Nat) (rank : S → Nat)
    (active : ∀ s t, a.step s t → 0 < rank s)
    (drop : ∀ s t, a.Steps s t span → rank t < rank s) :
    a.Duration (fun s => span * rank s) := by
  intro s t n p
  change n ≤ span * rank s
  induction s using (measure rank).wf.induction generalizing n with
  | h s ih =>
    by_cases full : span ≤ n
    · obtain ⟨u,q,r⟩ := p.cut full
      have lower := drop _ _ q
      have rem := ih u lower r
      have le := Nat.mul_le_mul_left span lower
      rw [Nat.mul_succ] at le
      omega
    · cases p with
      | nil => exact Nat.zero_le _
      | cons h _ =>
        exact Nat.le_trans (Nat.le_of_not_ge full)
          (by simpa using Nat.mul_le_mul_left span (active _ _ h))

theorem byHalving (a : Dynamics S O) (span : Nat)
    (weight : S → Nat) (active : ∀ s t, a.step s t → weight s ≠ 0)
    (drop : ∀ s t, a.Steps s t span → 2 * weight t < weight s) :
    a.Duration (fun s => span * (weight s).size) := by
  apply a.byBlocks span (fun s => (weight s).size)
  · intro s t h
    exact Nat.size_pos.mpr (Nat.pos_of_ne_zero (active _ _ h))
  · intro s t p
    have lt := Nat.lt_size_self (weight s)
    have half := drop _ _ p
    cases e : (weight s).size with
    | zero => rw [e, Nat.pow_zero] at lt; omega
    | succ n =>
      rw [e, Nat.pow_succ] at lt
      exact Nat.lt_succ_of_le (Nat.size_le.mpr (by omega))

end Engine.Dynamics
