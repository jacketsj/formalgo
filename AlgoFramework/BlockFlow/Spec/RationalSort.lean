import BlockFlow.Spec.RationalData
import BlockFlow.Spec.SortM

/-!
# Rational linkage of the charged comparison sort

Identical comparisons give exactly the same merge order, including
ties, and the same counted local traversal work.
-/

namespace BlockFlow.Spec

open Engine

variable {A : Type}

-- Sketch: Induct on the sum of list lengths. The comparison
-- chooses the same head and recursive merge in both paths.
theorem mergePlanM_rat (f : A → A → Method (OpRet ℚ) Bool)
    (g : A → A → Method (OpRet ℝ) Bool) (h : ∀ a b, RatLink Eq (f a b) (g a b))
    (xs ys : List A) : RatLink Eq (Method.mergePlanM f xs ys) (Method.mergePlanM g xs ys) := by
  cases xs with
  | nil => simp only [Method.mergePlanM]; exact RatLink.pure rfl
  | cons a xs =>
    cases ys with
    | nil => simp only [Method.mergePlanM]; exact RatLink.pure rfl
    | cons b ys =>
      simp only [Method.mergePlanM]
      refine (h a b).bind_eq fun (first : Bool) => ?_
      cases first with
      | true => exact (mergePlanM_rat f g h xs (b::ys)).bind_eq fun _ => RatLink.pure rfl
      | false => exact (mergePlanM_rat f g h (a::xs) ys).bind_eq fun _ => RatLink.pure rfl
termination_by xs.length + ys.length

-- Sketch: Both sized sorts use the same list split. Their recursive
-- calls give equal charged lists; apply the linked merge theorem.
theorem sortSizedPlanM_rat (f : A → A → Method (OpRet ℚ) Bool)
    (g : A → A → Method (OpRet ℝ) Bool) (h : ∀ a b, RatLink Eq (f a b) (g a b))
    (k : ℕ) (xs : List A) : RatLink Eq (Method.sortSizedPlanM f k xs) (Method.sortSizedPlanM g k xs) := by
  cases k with
  | zero => rw [Method.sortSizedPlanM, Method.sortSizedPlanM]; exact RatLink.pure rfl
  | succ k =>
    cases k with
    | zero => rw [Method.sortSizedPlanM, Method.sortSizedPlanM]; exact RatLink.pure rfl
    | succ k =>
      rw [Method.sortSizedPlanM, Method.sortSizedPlanM]
      refine (sortSizedPlanM_rat f g h ((k+2)/2) _).bind_eq fun left => ?_
      refine (sortSizedPlanM_rat f g h ((k+2)-(k+2)/2) _).bind_eq fun right => ?_
      exact (mergePlanM_rat f g h left.value right.value).bind_eq fun _ => RatLink.pure rfl
termination_by k
decreasing_by all_goals omega

-- Sketch: The pure length pass and the sized sort give identical
-- results and identical work counts.
theorem sortPlanM_rat (f : A → A → Method (OpRet ℚ) Bool)
    (g : A → A → Method (OpRet ℝ) Bool) (h : ∀ a b, RatLink Eq (f a b) (g a b))
    (xs : List A) : RatLink Eq (Method.sortPlanM f xs) (Method.sortPlanM g xs) := by
  unfold Method.sortPlanM
  exact (sortSizedPlanM_rat f g h _ xs).bind_eq fun _ => RatLink.pure rfl

-- Sketch: Forgetting the local work count preserves list equality.
theorem sortM_rat (f : A → A → Method (OpRet ℚ) Bool)
    (g : A → A → Method (OpRet ℝ) Bool) (h : ∀ a b, RatLink Eq (f a b) (g a b))
    (xs : List A) : RatLink Eq (Method.sortM f xs) (Method.sortM g xs) := by
  unfold Method.sortM
  exact (sortPlanM_rat f g h xs).bind_eq fun _ => RatLink.pure rfl

-- Sketch: Comparing rational keys returns the same bits as their
-- real casts, in either ascending or descending order.
theorem sortByM_rat {f : A → ℚ} {g : A → ℝ} (h : ∀ a, ScalarRep (f a) (g a)) (xs : List A) :
    RatLink Eq (sortByM f xs) (sortByM g xs) :=
  sortM_rat _ _ (fun a b => ratLink_le (h a) (h b)) xs

theorem sortDownM_rat {f : A → ℚ} {g : A → ℝ} (h : ∀ a, ScalarRep (f a) (g a)) (xs : List A) :
    RatLink Eq (sortDownM f xs) (sortDownM g xs) :=
  sortM_rat _ _ (fun a b => ratLink_le (h b) (h a)) xs

end BlockFlow.Spec
