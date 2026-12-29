import BlockFlow.Impl.BuildRat.Builder
import BlockFlow.Impl.Build.DataWork

/-!
# Measured rational sparse construction

Running the version with explicit structural charges produces the
same rational records. The structural accounting and capacity bounds
hold for the actual returned arrays.
-/

namespace BlockFlow.Impl.BuildRat

open Engine BlockFlow.Spec

variable {n m J L K N p q : ℕ}

variable (x : IpmIn ℚ n m J L K)

theorem eval_map {A B : Type} (f : A → B) (p : Method (OpRet ℚ) A) :
    evalRat (f <$> p) = (evalRat p).map f := by
  induction p with
  | done => rfl
  | call q k ih =>
    change (replyRat q).bind (fun a => evalRat (f <$> k a)) =
      ((replyRat q).bind (fun a => evalRat (k a))).map f
    cases replyRat q with
    | none => rfl
    | some a => exact ih a

theorem eval_post {A : Type} {p : Method (OpRet ℚ) A} {P : A → Prop}
    (h : p.Ensures P) {a : A} (he : evalRat p = some a) : P a := by
  induction p with
  | done x =>
    change some x = some a at he
    exact Option.some.inj he ▸ (show P x from h)
  | call q k ih =>
    change (replyRat q).bind (fun b => evalRat (k b)) = some a at he
    obtain ⟨b, _, hb⟩ := Option.bind_eq_some_iff.mp he
    exact ih b (h b) hb

def build := evalRat (Build.dataWork x)

-- Sketch: Erase charges through the finite interpreter. Success of
-- the unmeasured builder forces success before erasure.
theorem build_spec :
    ∃ z, build x = some z ∧
      z.value.1.real = (buildVal x.real).1 ∧ realCoefs z.value.2 = (buildVal x.real).2 ∧
      z.cost ≤ Build.dataWorkFee x ∧ Build.records z.value.1 ≤ Build.capacity x := by
  obtain ⟨s, hs, hd, hf⟩ := buildResult x
  rw [← Build.data_eq, ← Build.dataWork_erase, eval_map] at hs
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hs
  exact ⟨z, hz, hd, hf, eval_post (Build.dataWork_cost x) hz,
    eval_post (Build.dataWork_size x) hz⟩

end BlockFlow.Impl.BuildRat
