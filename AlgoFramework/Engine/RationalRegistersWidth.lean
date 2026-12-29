import Engine.RationalRegistersExact

/-!
# Width bound for fixed arithmetic formulas

A tape of fixed depth incurs a constant factor in the input width.
Each instruction may at most double the width and add a carry.
The caller checks tags and source indices only. The same induction
supplies every intermediate width needed by the guarded machine.
-/

namespace Engine.RationalWords.Registers

open SignedRatio (Fits)

def width (w i : Nat) := 2 ^ i * (w + 1) - 1

theorem width_le (w : Nat) {i j : Nat} (h : i ≤ j) : width w i ≤ width w j :=
  Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)) _

theorem width_succ (w i : Nat) : width w (i+1) = width w i + width w i + 1 := by
  have hp : 0 < 2 ^ i * (w+1) := by positivity
  unfold width
  rw [pow_succ, Nat.mul_right_comm]
  omega

-- Sketch: Each canonical result uses the existing arithmetic width law.
theorem operation_fits {a b : ℚ} {w tag : Nat} (ht : tag ≤ 5)
    (ha : Fits (encode a) w) (hb : Fits (encode b) w) :
    Fits (encode (operation tag a b)) (w+w+1) := by
  interval_cases tag
  · exact ha.mono (by omega)
  · change Fits (encode (a + b)) _
    rw [← add_encode]
    exact add_fits (x := (encode a,encode b)) ha hb
  · change Fits (encode (a - b)) _
    rw [← sub_encode]
    exact sub_fits (x := (encode a,encode b)) ha hb
  · change Fits (encode (a * b)) _
    rw [← mul_encode]
    exact (mul_fits (x := (encode a,encode b)) ha hb).mono (by omega)
  · change Fits (encode (a / b)) _
    rw [← div_encode]
    exact (div_fits (x := (encode a,encode b)) ha hb).mono (by omega)
  · change Fits (encode |a|) _
    rw [← abs_encode]
    exact (abs_fits ha).mono (by omega)

def Legal (p : Param) (n : Nat) :=
  ∀ i < p.2.1, (instruction p i).1 ≤ 5 ∧
    (instruction p i).2.2.1 < n ∧ (instruction p i).2.2.2 < n

def Small (w : Nat) (xs : List ℚ) := ∀ x ∈ xs, Fits (encode x) w

variable {p : Param} {xs : List ℚ} {w i : Nat}

theorem Small.read (h : Small w xs) (hi : i < xs.length) :
    Fits (encode (Coordinates.read xs i)) w := by
  simp only [Coordinates.read,List.getElem?_eq_getElem hi,Option.getD_some]
  exact h _ (List.getElem_mem hi)

theorem partial_length (p : Param) (xs : List ℚ) (i : Nat) :
    (partialRegs p xs i).length = xs.length := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [partialRegs,List.range_succ,List.foldl_append]
    simpa only [partialRegs,List.foldl_cons,List.foldl_nil,ratStep,List.length_set] using ih

-- Sketch: On the next write, unchanged registers inherit the
-- old bound. The new numerator and denominator use the operation law.
theorem partial_small (hl : Legal p xs.length) (hx : Small w xs) (hi : i ≤ p.2.1) :
    Small (width w i) (partialRegs p xs i) := by
  induction i with
  | zero => simpa [width,partialRegs] using hx
  | succ i ih =>
    have hi' : i < p.2.1 := hi
    have prev := ih hi'.le
    obtain ⟨ht,ha,hb⟩ := hl i hi'
    rw [← partial_length p xs i] at ha hb
    have he : partialRegs p xs (i+1) = ratStep p (partialRegs p xs i) i := by
      rw [partialRegs, List.range_succ, List.foldl_append]
      rfl
    rw [he]
    intro x hm
    rcases List.mem_or_eq_of_mem_set hm with hm | rfl
    · exact (prev x hm).mono (width_le _ (Nat.le_succ _))
    · rw [width_succ]
      exact operation_fits ht (prev.read ha) (prev.read hb)

-- Sketch: Specialize the prefix bound at each program counter.
-- A single cap for the final depth covers every previous step.
theorem legal_exact (hl : Legal p xs.length) (hx : Small w xs)
    (hc : 2 ^ width w p.2.1 ≤ p.1) :
    output (p,(1,xs.map encode)) = (p,(1,(partialRegs p xs p.2.1).map encode)) := by
  apply output_exact
  intro j hj
  obtain ⟨ht,ha,hb⟩ := hl j hj
  rw [← partial_length p xs j] at ha hb
  have hs := partial_small hl hx hj.le
  have h₁ := hs.read ha
  have h₂ := hs.read hb
  refine ⟨ht,ha,hb,Guard.within_of_fits (h₁.mono (width_le _ hj.le)) hc,
    Guard.within_of_fits (h₂.mono (width_le _ hj.le)) hc,?_⟩
  have ho := operation_fits ht h₁ h₂
  rw [← width_succ] at ho
  exact Guard.within_of_fits (ho.mono (width_le _ hj)) hc

end Engine.RationalWords.Registers
