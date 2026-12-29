import Engine.BinaryLaw

/-!
# Conditional error accounting for binary recursion

A branching node consumes one unit of risk. The sum of the two
child sizes is at most the parent size. Over k levels this gives
a bound of k times the input size, even if later laws depend on
earlier replies. A failed split need not preserve the invariant.
-/

namespace Engine

open scoped ENNReal

-- Sketch: The bad event excludes the only element of the support.
theorem Almost.pure_of {B : Type} {b : B} {P : B → Prop} (h : P b) (δ : ℝ≥0∞) :
    Almost (PMF.pure b) P δ := by
  simp [Almost, PMF.toOuterMeasure_pure_apply, h]

namespace BinaryLaw

variable {S E B : Type}

/-- One-level obligations for a conditional probability guarantee. -/
structure Contract (a : BinaryLaw S E B) (pre : ℕ → S → Prop)
    (good : ℕ → S → E → Prop) (post : ℕ → S → B → Prop) (δ : ℝ≥0∞) : Prop where
  limit : ∀ x, pre 0 x → post 0 x (a.finish x)
  stopped : ∀ k x, pre (k+1) x → a.stop x = true → post (k+1) x (a.finish x)
  draw : ∀ k x, pre (k+1) x → a.stop x = false → Almost (a.draw x) (good k x) δ
  children : ∀ k x e, pre (k+1) x → a.stop x = false → good k x e →
    ready (pre k) (a.left x e) ∧ ready (pre k) (a.right x e)
  merge : ∀ k x e, pre (k+1) x → a.stop x = false → good k x e → ∀ l r,
    answer (post k) (a.left x e) l → answer (post k) (a.right x e) r →
    post (k+1) x (a.merge x e l r)

variable {a : BinaryLaw S E B} {w : S → ℕ} {δ : ℝ≥0∞}
  {pre : ℕ → S → Prop} {good : ℕ → S → E → Prop} {post : ℕ → S → B → Prop}

-- Sketch: A recursive child uses the induction hypothesis. A finished
-- child returns its exact answer with zero error.
private theorem child_almost {k : ℕ}
    (ih : ∀ x, pre k x → Almost (a.run k x) (post k x) (↑(k * w x) * δ))
    (s : S ⊕ B) (hs : ready (pre k) s) :
    Almost (child (a.run k) s) (answer (post k) s) (↑(k * weight w s) * δ) := by
  cases s with
  | inl x => exact ih x hs
  | inr b => exact Almost.pure_of (P := fun y => y = b) rfl _

-- Sketch: Condition on the split, then on the first child. The two
-- recursive risks add and their sizes sum to at most the parent size.
theorem Contract.almost (h : a.Contract pre good post δ) (hw : a.Splits w)
    (k : ℕ) (x : S) (hx : pre k x) :
    Almost (a.run k x) (post k x) (↑(k * w x) * δ) := by
  induction k generalizing x with
  | zero =>
    rw [run_zero]
    exact Almost.pure_of (h.limit x hx) _
  | succ k ih =>
    rw [run_succ, step]
    split
    · exact Almost.pure_of (h.stopped _ _ hx ‹_›) _
    next hstop =>
      have hs := Bool.eq_false_iff.mpr hstop
      have ht : δ + ↑(k * w x) * δ ≤ ↑((k+1) * w x) * δ := by
        calc
          _ = ↑(1 + k * w x) * δ := by push_cast; rw [add_mul, one_mul]
          _ ≤ _ := by
            have := hw.positive x hs
            rw [Nat.succ_mul, Nat.add_comm 1]
            gcongr
            exact this
      refine le_trans (Almost.bind (h.draw k x hx hs) ?_) ht
      intro e he hg
      have hsum := hw.children x e hs he
      have hc : ↑(k * weight w (a.left x e)) * δ + ↑(k * weight w (a.right x e)) * δ ≤
          ↑(k * w x) * δ := by
        rw [← add_mul, ← Nat.cast_add, ← Nat.mul_add]
        gcongr
      obtain ⟨hl, hr⟩ := h.children k x e hx hs hg
      refine le_trans (Almost.bind (child_almost ih _ hl) ?_) hc
      intro l _ hleft
      refine Almost.map _ ((child_almost ih _ hr).monoOn ?_)
      exact fun r _ hright => h.merge k x e hx hs hg l r hleft hright

end BinaryLaw
end Engine
