import BlockFlow.Impl.Fair.GridActions

/-!
# One denominator factor for a complete directed solve

Each action uses the same box grid. An early cut produces no flow.
A completed list has exactly the requested length, so averaging
requires only that single new factor.
-/

namespace BlockFlow.Impl.Fair.Grid

open Engine BlockFlow.Spec BlockFlow.Gen

variable {n m L D E : ℕ}

variable (G : Digraph n m) (d : RowData n m L) (ms : Vector (List (Fin L)) n)
variable {u : BoxData ℚ m} (hu : BoxOn D u) (b : Fin n → ℚ)
variable (o ρ : ℚ) (v : Fin L → ℚ)

include hu in
theorem actions (k : ℕ) (w : Fin L → ℚ × ℚ) :
    RatPost (runWeightsM G d ms u b 0 o ρ v k w)
      (fun y => ∀ xs, y = .inr xs → xs.length = k ∧ ∀ f ∈ xs, On D f) := by
  induction k generalizing w with
  | zero =>
    rw [runWeightsM]
    exact RatPost.pure (by simp)
  | succ k ih =>
    rw [runWeightsM]
    refine (response G d ms hu b v w).bind fun y hy => ?_
    cases y with
    | inl S => exact RatPost.pure (by simp)
    | inr a =>
      refine RatPost.next fun t => (ih t).bind fun r hr => ?_
      cases r with
      | inl S => exact RatPost.pure (by simp)
      | inr l =>
        obtain ⟨hl, he⟩ := hr l rfl
        exact RatPost.pure (by simpa [hl, hy a rfl] using he)

theorem total (xs : List (Fin m → ℚ)) (h : ∀ f ∈ xs, On D f) (e : Fin m)
    {a : ℚ} (ha : Denom D a) :
    RatPost (sumListM a (fun f => f e) xs) (Denom D) := by
  unfold sumListM
  induction xs generalizing a with
  | nil => exact RatPost.pure ha
  | cons f xs ih =>
    rw [List.foldlM_cons]
    refine (add ha (h f (by simp) e)).bind fun _ hu => ?_
    exact ih (fun g hg => h g (List.mem_cons_of_mem f hg)) hu

def rounds (k : ℕ) := max 1 k

theorem mean (xs : List (Fin m → ℚ)) (h : ∀ f ∈ xs, On D f) :
    RatPost (meanM 0 xs) (On (D * rounds xs.length)) := by
  unfold meanM
  split
  · exact RatPost.pure (fun _ => Denom.zero _)
  · rename_i hne
    have hl : 1 ≤ xs.length := by cases xs <;> simp_all
    rw [rounds, max_eq_right hl]
    refine RatPost.atValue (xs.length : ℚ) rfl ?_
    refine gather fun i => (total xs h i (Denom.zero _)).bind fun t ht => ?_
    intro c hc
    change some (t / (xs.length : ℚ)) = some c at hc
    exact Option.some.inj hc ▸ ht.div_nat xs.length

include hu in
theorem solve (k : ℕ) :
    RatPost (solveWeightsM G d ms u b 0 o ρ v k)
      (fun y => ∀ f, y = .inr f → On (D * rounds k) f) := by
  unfold solveWeightsM
  refine (actions G d ms hu b o ρ v k (fun _ => (o, o))).bind fun y hy => ?_
  cases y with
  | inl S => exact RatPost.pure (by simp)
  | inr xs =>
    obtain ⟨hl, h⟩ := hy xs rfl
    refine (mean xs h).bind fun f hf => ?_
    rw [hl] at hf
    exact RatPost.pure (by simpa using hf)

end BlockFlow.Impl.Fair.Grid
