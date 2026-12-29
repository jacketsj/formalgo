import Engine.Bounds

namespace Engine.Registers.Batch
open Formalgo Formalgo.Lib.IR

def cost (b : Pair → ℕ) (xs : List Pair) : ℕ :=
  (xs.map (fun x => b x + 1)).sum + 1

private theorem pairMetric_le {x : Pair} {xs : List Pair} (hx : x ∈ xs) :
    inputMetric x ≤ inputMetric xs := by
  have hfirst : x.1 ≤ inputMetric xs :=
    le_inputMetric xs (by
      change x.1 ∈ xs.length :: xs.flatMap (fun p => [p.1, p.2])
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x, hx, by simp⟩))
  have hsecond : x.2 ≤ inputMetric xs :=
    le_inputMetric xs (by
      change x.2 ∈ xs.length :: xs.flatMap (fun p => [p.1, p.2])
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x, hx, by simp⟩))
  have htwo : 2 ≤ inputMetric xs := by
    have h := length_le_inputMetric xs
    change (xs.length :: xs.flatMap (fun p => [p.1, p.2])).length ≤ inputMetric xs at h
    have hmem : x.1 ∈ xs.flatMap (fun p => [p.1, p.2]) :=
      List.mem_flatMap.mpr ⟨x, hx, by simp⟩
    have := List.length_pos_of_mem hmem
    simp only [List.length_cons] at h
    omega
  change max x.1 (max x.2 2) ≤ inputMetric xs
  exact max_le hfirst (max_le hsecond htwo)

private theorem sum_le_length_mul {α : Type*} (f : α → ℕ) (m : ℕ)
    (xs : List α) (h : ∀ x ∈ xs, f x ≤ m) : (xs.map f).sum ≤ xs.length * m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem bounded (budget : Pair → ℕ) [h : Small budget] :
    ∃ C d : ℕ, ∀ xs : List Pair,
      inputMetric xs + 2 + 6 * cost budget xs ≤ C * (inputMetric xs + 2) ^ d := by
  obtain ⟨A, hA⟩ := h.growth
  refine ⟨6 * (A + 1) + 7, 2, fun xs => ?_⟩
  let m := inputMetric xs + 2
  have hlength : xs.length ≤ m := by
    have h : xs.length ≤ inputMetric xs :=
      le_inputMetric xs (by change xs.length ∈ xs.length :: xs.flatMap _; simp)
    exact h.trans (Nat.le_add_right _ _)
  have hsum := sum_le_length_mul (fun x => budget x + 1) ((A + 1) * m) xs (by
    intro x hx
    have h := (hA x).trans
      (Nat.mul_le_mul_left A (Nat.add_le_add_right (pairMetric_le hx) 2))
    change budget x ≤ A * m at h
    have hm : 1 ≤ m := by dsimp [m]; omega
    rw [Nat.add_mul, Nat.one_mul]
    omega)
  have hsum' := hsum.trans (Nat.mul_le_mul_right ((A + 1) * m) hlength)
  have hsum'' : (xs.map (fun x => budget x + 1)).sum ≤ (A + 1) * m ^ 2 := by
    calc
      _ ≤ m * ((A + 1) * m) := hsum'
      _ = (A + 1) * m ^ 2 := by ring
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hm2 : m ≤ m ^ 2 := by
    rw [pow_two]
    simpa using Nat.mul_le_mul_left m hm
  change m + 6 * cost budget xs ≤ (6 * (A + 1) + 7) * m ^ 2
  unfold cost
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

end Engine.Registers.Batch
