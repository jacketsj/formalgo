import BlockFlow.Ipm.Nonlinear.Native.ScaleRun
import BlockFlow.Ipm.Nonlinear.Native.ScaleDyadic

/-! # Complete native scale and ceiling-logarithm service

The edge scan's output directly serves as the source of the dyadic
loop. The two passes have explicit writable regions and preserve the
scalar scale and all other cells outside their union.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Scale

open Engine NativeReal BlockFlow.Gen

variable {I : BlockInstance} {r base s : ℕ} {t : Memory}
    {f : Fin I.m → ℝ} {L ε δ : ℝ}

def dyadicCode (r base s : ℕ) := (code r).thenDo (Doubling.code s base)

/-- All arithmetic in the numerical data scale and its dyadic
ceiling is performed by native instructions. The running time
counts the actual number of doubling iterations and their tests. -/
theorem Input.dyadic_runs (h : Input I r base t f L ε δ)
    (hsep : ¬Doubling.region s base) :
    let R := max 2 (I.R f L ε δ)
    ∃ u, (dyadicCode r base s).Runs sem t u (390*I.m+4*scaleBits R+610) ∧
      u.read base = R ∧ u.read s = (scaleBits R : ℝ) ∧
      u.read (s+1) = dyadicScale R ∧ R ≤ u.read (s+1) ∧
      PreservesOutside t u (fun i => (plan r).writeSet (output base) i ∨ Doubling.region s i) := by
  intro R
  obtain ⟨v,hv,he,hf⟩ := h.runs
  rw [fee_eq] at hv
  obtain ⟨u,hu,hj,hb,hpos,hkeep⟩ := Doubling.runs hsep he
  refine ⟨u,?_,(hkeep _ hsep).trans he,hj,hb,hpos,hf.trans hkeep⟩
  rw [show 390*I.m+4*scaleBits R+610 = (390*I.m+604)+(4*scaleBits R+6) by omega]
  exact hv.thenDo hu

end BlockFlow.Ipm.Nonlinear.Native.Scale
