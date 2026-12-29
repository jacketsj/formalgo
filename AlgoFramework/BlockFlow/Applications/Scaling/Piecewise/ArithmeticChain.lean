import BlockFlow.Applications.Scaling.Piecewise.ArithmeticScalar
import BlockFlow.Applications.Scaling.Piecewise.Cost
import BlockFlow.Applications.Power.Arithmetic.Vector

/-! # Scaled clipped gradient service with a supplied base gradient

The base value and gradient are given by the base oracle.
Normalize the value by the scale, compute the scalar clipping
and slope, and reuse the latter for every gradient coordinate.
-/
namespace BlockFlow.Applications.Scaling.Piecewise.Arithmetic

open Engine BlockFlow.Spec Gen.Curvature
open BlockFlow.Applications.Power.Arithmetic

variable {J : ℕ} {V : Type} [Inhabited V]

def scaledClipM (p : ℕ) (r val : V) (g : Fin J → V) :
    Method (OpRet V) (V × (Fin J → V)) := do
  let t ← Method.ask (R := OpRet V) (.div val r)
  let a ← clipValueGradM p t
  let c ← Method.ask (R := OpRet V) (.div a.2 r)
  let out ← scaleGradM c g
  pure (a.1,out)

theorem scaledClipM_exact (p : ℕ) (r val : ℝ) (g : Fin J → ℝ) :
    evalExact (scaledClipM p r val g) =
      (clipped p (val/r), fun j => (slope p (val/r)/r)*g j) := by
  simp only [scaledClipM,evalExact_bind,evalExact_ask,evalOp,clipValueGradM_exact,
    scaleGradM_exact,evalExact_pure]

-- Sketch: Specialize the chain rule to each basis direction.
-- The normalization contributes 1/r, and the scalar slope of
-- the outer clipping is shared by the full gradient.
theorem costGrad_chain {F : (Fin J → ℝ) → ℝ} {x : Fin J → ℝ}
    (hF : ContDiffAt ℝ 1 F x) (p : ℕ) (r : ℝ) (j : Fin J) :
    costGrad (cost F p r) x j = slope p (F x/r)/r * costGrad F x j := by
  let d : Fin J → ℝ := Pi.single j (1 : ℝ)
  have hdF : HasDerivAt (fun s : ℝ => F (x+s•d)) (costGrad F x j) 0 := by
    have hl := hasDerivAt_line_c1 F x d 0 (by simpa using hF)
    simpa [costGrad,d] using hl
  have hn : HasDerivAt (fun s : ℝ => normalized F r (x+s•d)) (costGrad F x j/r) 0 :=
    hdF.div_const r
  have hh : normalized F r (x+(0 : ℝ)•d) = F x/r := by simp [normalized]
  have hclip := (hasDerivAt_clipped p (F x/r))
  rw [← hh] at hclip
  have hline := hclip.comp 0 hn
  have hC : ContDiffAt ℝ 1 (cost F p r) x :=
    (contDiff_clipped p).contDiffAt.comp x (hF.div_const r)
  have hcost : HasDerivAt (fun s : ℝ => cost F p r (x+s•d)) (costGrad (cost F p r) x j) 0 := by
    have hl := hasDerivAt_line_c1 (cost F p r) x d 0 (by simpa using hC)
    simpa [costGrad,d] using hl
  have he := hcost.unique hline
  rw [he,hh]
  ring

theorem scaledClipM_correct {F : (Fin J → ℝ) → ℝ} {x : Fin J → ℝ}
    (hF : ContDiffAt ℝ 1 F x) (p : ℕ) (r : ℝ) :
    evalExact (scaledClipM p r (F x) (costGrad F x)) =
      (cost F p r x,costGrad (cost F p r) x) := by
  rw [scaledClipM_exact]
  congr 1
  funext j
  exact (costGrad_chain hF p r j).symm

theorem scaledClipM_work (p : ℕ) (r val : V) (g : Fin J → V) (hCost : ℕ) :
    (scaledClipM p r val g).Within (opFee hCost) (2*bits p+J+8) := by
  have hd (a : V) : (Method.ask (R := OpRet V) (.div a r)).Within (opFee hCost) 1 :=
    Method.within_ask _ _
  have hrun : (scaledClipM p r val g).Within (opFee hCost) (1+(2*bits p+6+(1+(J+0)))) :=
    (hd val).bind fun t => (clipValueGradM_work p t hCost).bind fun a =>
      (hd a.2).bind fun c => (scaleGradM_work (V := V) c g hCost).bind (m := 0) fun out =>
        Method.within_pure (a.1,out) _
  exact hrun.mono (by omega)

end BlockFlow.Applications.Scaling.Piecewise.Arithmetic
