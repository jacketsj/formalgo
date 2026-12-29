import BlockFlow.Spec.RationalWidthTrace
import Engine.MethodGatherWork

/-! Erasing or adding a pure terminal projection does not change any
scalar request along the exact rational execution path. -/

namespace BlockFlow.Spec.RatTrace
open Engine

variable {A B : Type} {P : OpQ ℚ → Prop} {p : Method (OpRet ℚ) A}

theorem of_map (f : A → B) (h : RatTrace P (f <$> p)) : RatTrace P p := by
  induction p with
  | done => trivial
  | call q k ih =>
    obtain ⟨hq,x,hx,ht⟩ := h
    exact ⟨hq,x,hx,ih x ht⟩

theorem map (f : A → B) (h : RatTrace P p) : RatTrace P (f <$> p) := by
  induction p with
  | done => trivial
  | call q k ih =>
    obtain ⟨hq,x,hx,ht⟩ := h
    exact ⟨hq,x,hx,ih x ht⟩

/-- Each measured gather callback follows its own exact trace. Pure
vector writes and structural work accounting introduce no requests. -/
theorem gatherWorkFrom {n : Nat} {f : Fin n → Method (OpRet ℚ) (Charged A)}
    (h : ∀ i, RatTrace P (f i)) (is : List (Fin n)) (a : Charged (Vector A n)) :
    RatTrace P (Method.gatherWorkFrom f is a) := by
  induction is generalizing a with
  | nil => exact pure _
  | cons i is ih =>
    rw [Method.gatherWorkFrom]
    exact (h i).bind (post := fun _ => True) (fun _ _ => trivial) fun _ _ => ih _

theorem gatherWork {n : Nat} {f : Fin n → Method (OpRet ℚ) (Charged A)}
    (h : ∀ i, RatTrace P (f i)) (init : A) : RatTrace P (Method.gatherWork f init) :=
  gatherWorkFrom h _ _

end BlockFlow.Spec.RatTrace
