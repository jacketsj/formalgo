import Engine.BinaryLaw

/-!
# Pathwise charges for binary recursion

Annotate each visited node with the cost of its own work, including
its contribution to the merge. Returning a precomputed child answer
does not start another node. Forgetting the total charge gives the
same distribution. The bound holds on every supported execution.
-/

namespace Engine.BinaryLaw

variable {S E B : Type} (a : BinaryLaw S E B) (w : S → ℕ)

/-- No recursive charge for an answer supplied by the parent. -/
def chargeChild : S ⊕ B → S ⊕ (B × ℕ) := Sum.map id (fun b => (b, 0))

/-- Instrument every node with its local charge. -/
noncomputable def measured : BinaryLaw S E (B × ℕ) where
  stop := a.stop
  finish x := (a.finish x, w x)
  draw := a.draw
  left x e := chargeChild (a.left x e)
  right x e := chargeChild (a.right x e)
  merge x e l r := (a.merge x e l.1 r.1, w x + l.2 + r.2)

-- Sketch: Forgetting the charge commutes with both child constructors.
private theorem child_value {k : ℕ}
    (ih : ∀ x, ((a.measured w).run k x).map Prod.fst = a.run k x) (s : S ⊕ B) :
    (child ((a.measured w).run k) (chargeChild s)).map Prod.fst = child (a.run k) s := by
  cases s with
  | inl x => exact ih x
  | inr b => exact PMF.pure_map _ _

-- Sketch: Move the projection through the conditional laws. Apply
-- the induction hypothesis separately to each child.
theorem measured_value (k : ℕ) (x : S) :
    ((a.measured w).run k x).map Prod.fst = a.run k x := by
  induction k generalizing x with
  | zero => rw [run_zero, run_zero, PMF.pure_map]; rfl
  | succ k ih =>
    rw [run_succ, run_succ, step, step]
    simp only [measured]
    by_cases hs : a.stop x = true
    · simp [hs, PMF.pure_map]
    simp only [if_neg hs, PMF.map_bind]
    congr 1
    funext e
    rw [← child_value a w ih (a.left x e), ← child_value a w ih (a.right x e), PMF.bind_map]
    congr 1
    funext l
    simp only [Function.comp_apply, PMF.map_comp]
    rfl

-- Sketch: A recursive child inherits the bound. A completed one
-- contributes zero work below the current node.
private theorem child_charge {k : ℕ} (ih : ∀ x y, y ∈ ((a.measured w).run k x).support →
    y.2 ≤ (k + 1) * w x) (s : S ⊕ B) (y : B × ℕ)
    (hy : y ∈ (child ((a.measured w).run k) (chargeChild s)).support) :
    y.2 ≤ (k + 1) * weight w s := by
  cases s with
  | inl x => exact ih x y hy
  | inr b =>
    change y ∈ (PMF.pure (b, (0 : ℕ))).support at hy
    rw [PMF.mem_support_pure_iff] at hy
    rw [hy]
    exact Nat.zero_le _

-- Sketch: At a branching node add the two child bounds and
-- use the inequality on their combined weight.
theorem measured_le (h : a.Splits w) (k : ℕ) (x : S) (y : B × ℕ)
    (hy : y ∈ ((a.measured w).run k x).support) : y.2 ≤ (k + 1) * w x := by
  induction k generalizing x y with
  | zero =>
    rw [run_zero, PMF.mem_support_pure_iff] at hy
    simp [hy, measured]
  | succ k ih =>
    rw [run_succ, step] at hy
    split at hy
    · rw [PMF.mem_support_pure_iff] at hy
      rw [hy]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    next hs =>
      rw [PMF.mem_support_bind_iff] at hy
      obtain ⟨e, he, hy⟩ := hy
      rw [PMF.mem_support_bind_iff] at hy
      obtain ⟨l, hl, hy⟩ := hy
      rw [PMF.mem_support_map_iff] at hy
      obtain ⟨r, hr, rfl⟩ := hy
      have hb := h.children x e (Bool.eq_false_iff.mpr hs) he
      have hl' := child_charge a w ih (a.left x e) l hl
      have hr' := child_charge a w ih (a.right x e) r hr
      change w x + l.2 + r.2 ≤ _
      rw [Nat.succ_mul, Nat.add_comm _ (w x), Nat.add_assoc]
      apply Nat.add_le_add_left
      exact (Nat.add_le_add hl' hr').trans ((Nat.mul_add _ _ _).symm.le.trans
        (Nat.mul_le_mul_left _ hb))

end Engine.BinaryLaw
