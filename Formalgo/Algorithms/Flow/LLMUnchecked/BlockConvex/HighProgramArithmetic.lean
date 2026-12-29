import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.HighProgramTape
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.ScaledProgramTest

set_option linter.all false

/-! # Field arithmetic for search geometry

The two endpoints and every midpoint are formed by actual rational
constant and field requests. Their exact reply equations certify
that the results agree with the mathematical search controller.
-/
namespace Formalgo.Algorithms.BlockConvexFlow.HighProgram

open BlockFlow BlockFlow.Spec BlockFlow.Applications Scaling
open Engine Ipm.Nonlinear.Execution.Field Ipm.Nonlinear.Execution.Regularizer

private def ask (q : OpQ ℝ) (h : FieldQuery q) : Basic (OpR q) :=
  Method.ask (R := Ipm.Nonlinear.Execution.Field.Reply) ⟨q,h⟩

noncomputable def lowerM (lower : ℝ) : Basic {r : ℝ // r = lower/2} := do
  let two ← ask (.const 2) trivial
  let r ← ask (.div lower two.val) trivial
  pure ⟨r.val,by rw [r.property,two.property]; norm_num⟩

noncomputable def upperM (upper : ℝ) : Basic {r : ℝ // r = 4*upper} := do
  let four ← ask (.const 4) trivial
  let r ← ask (.mul four.val upper) trivial
  pure ⟨r.val,by rw [r.property,four.property]; norm_num⟩

noncomputable def midM (s : Search.Bracket A) : Basic {r : ℝ // r = s.mid} := do
  let t ← ask (.add s.a s.b) trivial
  let two ← ask (.const 2) trivial
  let r ← ask (.div t.val two.val) trivial
  pure ⟨r.val,by rw [r.property,t.property,two.property]; simp [Search.Bracket.mid,Gen.Bisection.mid]⟩

theorem lowerM_within (lower : ℝ) : (lowerM lower).Within (fun _ => 1) 2 := by
  unfold lowerM ask
  intro a b
  exact le_rfl

theorem upperM_within (upper : ℝ) : (upperM upper).Within (fun _ => 1) 2 := by
  unfold upperM ask
  intro a b
  exact le_rfl

theorem midM_within (s : Search.Bracket A) : (midM s).Within (fun _ => 1) 3 := by
  unfold midM ask
  intro a b c
  exact le_rfl

/-- Valid on every path of the search, independently of success of
any numerical solver call. -/
def InRange (lower upper : ℝ) (s : Search.Bracket A) : Prop :=
  lower/2 ≤ s.a ∧ s.a ≤ s.b ∧ s.b ≤ 4*upper

theorem mid_range {lower upper : ℝ} {s : Search.Bracket A} (h : InRange lower upper s) :
    lower/2 ≤ s.mid ∧ s.mid ≤ 4*upper :=
  ⟨h.1.trans (s.mid_mem h.2.1).1,(s.mid_mem h.2.1).2.trans h.2.2⟩

theorem record_range {ι : Type} [Fintype ι] (base : A → ι → ℝ) (p : ℕ)
    {lower upper : ℝ} {s : Search.Bracket A} (h : InRange lower upper s) (f : A) :
    InRange lower upper (s.record base p f) := by
  have hm := s.mid_mem h.2.1
  unfold Search.Bracket.record
  split
  · exact ⟨h.1,hm.1,hm.2.trans h.2.2⟩
  · exact ⟨h.1.trans hm.1,hm.2,h.2.2⟩

end Formalgo.Algorithms.BlockConvexFlow.HighProgram
