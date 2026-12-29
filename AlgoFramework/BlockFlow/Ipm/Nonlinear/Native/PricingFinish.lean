import BlockFlow.Ipm.Nonlinear.Native.PricingInput

/-! # Compute the lower bound and compare it with the objective -/
namespace BlockFlow.Ipm.Nonlinear.Native.Pricing

open Engine NativeReal IndexedExpr
open Applications Applications.Circuit.Reverse.Native
open Gen.Curvature

def finish (r : ℕ) : Code :=
  ((((((load (r+59) (r+61)).thenDo
    (binary .add (r+58) (r+59) (r+58))).thenDo (constant (r+64) 1)).thenDo
    (binary .add (r+64) (r+64) (r+62))).thenDo
    (binary .mul (r+64) (r+64) (r+58))).thenDo
    (binary .add (r+64) (r+64) (r+63))).thenDo
    (binary .less (r+60) (r+64) (r+59))

def finishWrites (r j : ℕ) := j = r+58 ∨ j = r+59 ∨ j = r+60 ∨ j = r+64

structure Result (r : ℕ) (obj lb ε δ : ℝ) (u : Memory) : Prop where
  lower : u.read (r+58) = lb
  objective : u.read (r+59) = obj
  rejected : u.read (r+60) = if (1+ε)*lb+δ < obj then 1 else 0

theorem accepted {r : ℕ} {obj lb ε δ : ℝ} {u : Memory}
    (h : Result r obj lb ε δ u) : u.read (r+60) = 0 ↔ obj ≤ (1+ε)*lb+δ := by
  rw [h.rejected]
  split <;> simp <;> linarith

-- Sketch: Fetch the value once, add the signed correction, and
-- form the upper threshold in one reused scalar cell.
theorem finish_runs {r a : ℕ} {obj lb ε δ : ℝ} {t : Memory}
    (hp : t.read (r+61) = a) (ho : t.read a = obj) (hl : obj + t.read (r+58) = lb)
    (he : t.read (r+62) = ε) (hd : t.read (r+63) = δ) :
    ∃ u, (finish r).Runs sem t u 7 ∧ Result r obj lb ε δ u ∧
      PreservesOutside t u (finishWrites r) := by
  let v := t.write (r+59) obj
  have h₁ : (load (r+59) (r+61)).Runs sem t v 1 := by
    simpa only [v,ho] using load_runs t (r+59) _ a hp
  let w := v.write (r+58) lb
  have h₂ : (binary .add (r+58) (r+59) (r+58)).Runs sem v w 1 := by
    simpa [w,v,evalOp,Formalgo.Tape.write,hl] using binary_runs v .add (r+58) (r+59) (r+58)
  let z := w.write (r+64) 1
  let z₁ := z.write (r+64) (1+ε)
  let z₂ := z₁.write (r+64) ((1+ε)*lb)
  let z₃ := z₂.write (r+64) ((1+ε)*lb+δ)
  have h₃ := constant_runs w (r+64) 1
  have h₄ : (binary .add (r+64) (r+64) (r+62)).Runs sem z z₁ 1 := by
    simpa [z₁,z,w,v,Formalgo.Tape.write,he,evalOp] using binary_runs z .add (r+64) (r+64) (r+62)
  have h₅ : (binary .mul (r+64) (r+64) (r+58)).Runs sem z₁ z₂ 1 := by
    simpa [z₂,z₁,z,w,Formalgo.Tape.write,evalOp] using binary_runs z₁ .mul (r+64) (r+64) (r+58)
  have h₆ : (binary .add (r+64) (r+64) (r+63)).Runs sem z₂ z₃ 1 := by
    simpa [z₃,z₂,z₁,z,w,v,Formalgo.Tape.write,hd,evalOp] using
      binary_runs z₂ .add (r+64) (r+64) (r+63)
  have h₇ := binary_runs z₃ .less (r+60) (r+64) (r+59)
  refine ⟨_,((((((h₁.thenDo h₂).thenDo h₃).thenDo h₄).thenDo h₅).thenDo h₆).thenDo h₇),?_,?_⟩
  · constructor <;> simp [z₃,z₂,z₁,z,w,v,Formalgo.Tape.write,evalOp]
  · intro j hj
    simp only [finishWrites,not_or] at hj
    simp [z₃,z₂,z₁,z,w,v,Formalgo.Tape.write,hj.1,hj.2.1,hj.2.2.1,hj.2.2.2]

end BlockFlow.Ipm.Nonlinear.Native.Pricing
