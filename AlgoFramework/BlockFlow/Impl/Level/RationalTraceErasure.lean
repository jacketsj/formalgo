import BlockFlow.Impl.Level.RationalLevelTrace
import BlockFlow.Impl.Level.RationalSignsMeasure

/-!
# Width traces under pure output transformations

Keeping and discarding a structural meter makes the same scalar
requests. A trace for the erased method therefore applies to the
actual eager measured method as well.
-/

namespace BlockFlow.Impl.Level

open Engine BlockFlow.Spec

variable {A B : Type}

-- Sketch: Mapping a pure output leaves the requests on every
-- exact scalar and sign continuation unchanged.
theorem WidthTrace.map_iff (bits : ℕ) (p : Method (Ret ℚ) A) (f : A → B) :
    WidthTrace bits (f <$> p) ↔ WidthTrace bits p := by
  induction p with
  | done => exact Iff.rfl
  | call q k ih =>
    cases q with
    | scalar q =>
      change (OpWidth bits q ∧ ∃ a, replyRat q = some a ∧ WidthTrace bits (f <$> k a)) ↔
        (OpWidth bits q ∧ ∃ a, replyRat q = some a ∧ WidthTrace bits (k a))
      constructor
      · rintro ⟨hq,a,ha,ht⟩
        exact ⟨hq,a,ha,(ih a).mp ht⟩
      · rintro ⟨hq,a,ha,ht⟩
        exact ⟨hq,a,ha,(ih a).mpr ht⟩
    | signs n T =>
      exact forall_congr' ih

/-- A finite interpreter for a supplied scalar implementation
and the same sign requests, retaining the original query count. -/
def rationalSignsMeasuredWith {A : Type} (reply : ∀ q : OpQ ℚ, Option (OpRet ℚ q)) :
    Method (Ret ℚ) A → Method SignRet (Option (A × ℕ))
  | .done a => pure (some (a,0))
  | .call (.scalar q) k => match reply q with
    | none => pure none
    | some x => do
      let out ← rationalSignsMeasuredWith reply (k x)
      pure (out.map fun a => (a.1,opFee 1 q+a.2))
  | .call (.signs n T) k => do
    let tape ← Method.ask (R := SignRet) ⟨n,T⟩
    let out ← rationalSignsMeasuredWith reply (k tape)
    pure (out.map fun a => (a.1,n*T+a.2))

-- Sketch: A width-correct finite implementation returns the same
-- exact reply at each checked scalar query. The recursion therefore
-- exposes the same sign requests and returns the same output/meter.
theorem rationalSignsMeasuredWith_eq {A : Type} (p : Method (Ret ℚ) A)
    (bits : ℕ) (h : WidthTrace bits p)
    (reply : ∀ q : OpQ ℚ, Option (OpRet ℚ q))
    (hr : ∀ q, OpWidth bits q → reply q = replyRat q) :
    rationalSignsMeasuredWith reply p = rationalSignsMeasured p := by
  induction p with
  | done => rfl
  | call q k ih =>
    cases q with
    | scalar q =>
      obtain ⟨hq,a,ha,ht⟩ := h
      simp only [rationalSignsMeasuredWith,rationalSignsMeasured,hr q hq,ha]
      rw [ih a ht]
    | signs n T =>
      simp only [rationalSignsMeasuredWith,rationalSignsMeasured]
      congr 1
      funext tape
      rw [ih tape (h tape)]

end BlockFlow.Impl.Level
