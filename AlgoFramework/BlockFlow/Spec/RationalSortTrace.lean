import BlockFlow.Spec.RationalRun
import BlockFlow.Spec.SortM

/-!
# Certified rational comparison traces for merge sort

All comparison requests occur within calls to the supplied
comparator. The output inherits the generic permutation theorem.
-/

namespace BlockFlow.Spec

open Engine BlockFlow.Gen

variable {A B : Type} {P : OpQ ℚ → Prop}

theorem RatTrace.next {p : Method (OpRet ℚ) A} {f : A → Method (OpRet ℚ) B}
    (h : RatTrace P p) (k : ∀ a, RatTrace P (f a)) :
    RatTrace P (p >>= f) :=
  h.bind (post := fun _ => True) (fun _ _ => trivial) fun a _ => k a

theorem RatPost.of_ensures {p : Method (OpRet ℚ) A} {Q : A → Prop}
    (h : p.Ensures Q) : RatPost p Q := by
  induction p with
  | done a => exact RatPost.pure h
  | call q k ih =>
    intro a ha
    rw [evalRat, Method.interpret] at ha
    cases he : replyRat q with
    | none => simp [he] at ha
    | some x =>
      rw [he] at ha
      exact ih x (h x) a ha

variable (f : A → A → Method (OpRet ℚ) Bool) (hf : ∀ a b, RatTrace P (f a b))
include hf

-- Sketch: The chosen head determines which list shortens.
theorem merge_trace (xs ys : List A) : RatTrace P (Method.mergePlanM f xs ys) := by
  cases xs with
  | nil => simp only [Method.mergePlanM]; exact RatTrace.pure _
  | cons a xs =>
    cases ys with
    | nil => simp only [Method.mergePlanM]; exact RatTrace.pure _
    | cons b ys =>
      simp only [Method.mergePlanM]
      refine (hf a b).next fun first => ?_
      cases first with
      | true => exact (merge_trace xs (b::ys)).next fun _ => RatTrace.pure _
      | false => exact (merge_trace (a::xs) ys).next fun _ => RatTrace.pure _
termination_by xs.length + ys.length

-- Sketch: Apply the comparator bound recursively to each half
-- and then to the merge of the actual sorted lists.
theorem sortSized_trace (k : ℕ) (xs : List A) :
    RatTrace P (Method.sortSizedPlanM f k xs) := by
  cases k with
  | zero => rw [Method.sortSizedPlanM]; exact RatTrace.pure _
  | succ k =>
    cases k with
    | zero => rw [Method.sortSizedPlanM]; exact RatTrace.pure _
    | succ k =>
      rw [Method.sortSizedPlanM]
      refine (sortSized_trace ((k+2)/2) _).next fun left => ?_
      refine (sortSized_trace ((k+2)-(k+2)/2) _).next fun right => ?_
      exact (merge_trace f hf left.value right.value).next fun _ => RatTrace.pure _
termination_by k
decreasing_by all_goals omega

theorem sort_trace (xs : List A) : RatTrace P (Method.sortM f xs) := by
  unfold Method.sortM Method.sortPlanM
  refine RatTrace.next ?_ fun _ => RatTrace.pure _
  exact (sortSized_trace f hf _ xs).next fun _ => RatTrace.pure _

omit hf in
theorem sortByM_run {w : ℕ} {p : A → ℚ} (hp : ∀ x, RatWidth w (p x)) (xs : List A) :
    RatRun w (sortByM p xs) (fun ys => ys.Perm xs) :=
  ⟨sort_trace _ (fun a b => ratWidthTrace_ask _ (.le _ _) ⟨hp a,hp b⟩) _,
    RatPost.of_ensures (Method.sortM_perm _ xs)⟩

end BlockFlow.Spec
