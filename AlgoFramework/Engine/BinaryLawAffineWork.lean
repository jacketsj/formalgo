import Engine.BinaryLawWork

/-!
# Affine per-node work in disjoint binary recursion

An empty leaf can incur constant overhead even though its vertex mass
is zero. Each branching node has positive integer mass, so a constant
per-node charge can be bounded by two additional mass units per depth,
plus a constant for the initial node. Every supported execution obeys
the bound, including paths with empty children.
-/

namespace Engine.BinaryLaw

variable {S E B : Type} (a : BinaryLaw S E B) (w fee : S → ℕ)
variable {base linear : ℕ}

-- Sketch: A completed child has zero work; a recursive child has the
-- induction bound with one copy of the constant overhead.
private theorem affine_child {k : ℕ}
    (ih : ∀ x y, y ∈ ((a.measured fee).run k x).support →
      y.2 ≤ base + (2 * k * base + (k + 1) * linear) * w x)
    (s : S ⊕ B) (y : B × ℕ)
    (hy : y ∈ (child ((a.measured fee).run k) (chargeChild s)).support) :
    y.2 ≤ base + (2 * k * base + (k + 1) * linear) * weight w s := by
  cases s with
  | inl x => exact ih x y hy
  | inr b =>
    change y ∈ (PMF.pure (b, (0 : ℕ))).support at hy
    rw [PMF.mem_support_pure_iff] at hy
    rw [hy]
    exact Nat.zero_le _

-- Sketch: The constant overhead of each of the two child calls is
-- covered by two extra copies of the positive parent mass. Their
-- variable work sums to the bound on their combined mass.
theorem measured_affine_le (h : a.Splits w) (hf : ∀ x, fee x ≤ base + linear * w x)
    (k : ℕ) (x : S) (y : B × ℕ) (hy : y ∈ ((a.measured fee).run k x).support) :
    y.2 ≤ base + (2 * k * base + (k + 1) * linear) * w x := by
  induction k generalizing x y with
  | zero =>
    rw [run_zero, PMF.mem_support_pure_iff] at hy
    rw [hy]
    simpa [measured] using hf x
  | succ k ih =>
    rw [run_succ, step] at hy
    split at hy
    · rw [PMF.mem_support_pure_iff] at hy
      rw [hy]
      refine (hf x).trans ?_
      apply Nat.add_le_add_left
      apply Nat.mul_le_mul_right
      have hlin : linear ≤ (k + 1 + 1) * linear := Nat.le_mul_of_pos_left _ (by omega)
      omega
    next hs =>
      rw [PMF.mem_support_bind_iff] at hy
      obtain ⟨e, he, hy⟩ := hy
      rw [PMF.mem_support_bind_iff] at hy
      obtain ⟨l, hl, hy⟩ := hy
      rw [PMF.mem_support_map_iff] at hy
      obtain ⟨r, hr, rfl⟩ := hy
      have hstop := Bool.eq_false_iff.mpr hs
      have hpos := h.positive x hstop
      have hb := h.children x e hstop he
      have hl' := affine_child a w fee ih (a.left x e) l hl
      have hr' := affine_child a w fee ih (a.right x e) r hr
      change fee x + l.2 + r.2 ≤ _
      let t := 2 * k * base + (k + 1) * linear
      calc
        _ ≤ (base + linear * w x) +
            (base + t * weight w (a.left x e)) +
            (base + t * weight w (a.right x e)) := by gcongr; exact hf x
        _ = base + 2 * base + linear * w x +
            t * (weight w (a.left x e) + weight w (a.right x e)) := by ring
        _ ≤ base + 2 * base + linear * w x + t * w x := by gcongr
        _ ≤ base + 2 * base * w x + linear * w x + t * w x := by
          have hmul : 2 * base ≤ 2 * base * w x := Nat.le_mul_of_pos_right _ hpos
          omega
        _ = _ := by dsimp [t]; ring

end Engine.BinaryLaw
