import BlockFlow.Impl.Settings.Words.Basic
import BlockFlow.Impl.Settings.ParameterPlan

/-! Actual word realization of the fixed public quality polynomial
and exact dyadic refinement parameters. All fractions are
unreduced pairs as in the source charged parameter plan. -/

namespace BlockFlow.Impl.Settings.Words
open Engine Engine.Library MachineKit.Control
open BlockFlow.Impl.Sampling

local infixl:65 " +q " => plus
local infixl:70 " *q " => times
local infixl:70 " /q " => quot

abbrev Param := ℕ × ℕ × Q × Q × Q
def encodeParam (p : ParameterData) : Param := (p.alpha,p.log,p.h.words,p.mu.words,p.eta.words)

def quality (a ell : ℕ) : ℕ × ℕ :=
  let logs := 35*ell+2
  let overlap := 1+3*logs
  let risk := 2*(a+1)+40
  let rounds := 829440*(risk+8)*logs^2
  let depth := 36*rounds*logs
  let K := 4*rounds+1
  let invPhi := 208*(depth+1)*rounds
  let alpha := max 1 (depth*(6*rounds*invPhi))
  let beta := max 1 (2*depth*K)
  (16*overlap^2*alpha*beta,overlap)

theorem quality_source (a ell : ℕ) : quality a ell=(qualityPlan a ell).value := rfl

def parameter (m count quality e H : ℕ) : Param :=
  let A := 4+4 * quality
  let h := q 7 /q q H
  let α := q A
  let E := q e
  let M := q m
  let N := q (dim m count)
  let Q := q quality
  let mu := (q 1 /q q 10000) /q (α *q cube E)
  let Γ := M *q sq h /q q 4
  let eta := lower (mu /q q 2)
    (lower (Γ /q (q 20 *q α *q sq h *q (N +q q 300 *q M)))
      (lower (mu /q (N +q q 300 *q M))
        (lower ((M *q h /q q 2) /q (q 8 *q α *q h *q
          (q 3 *q M +q h *q (q 1300 *q M *q E))))
          ((q 1 /q q 1000000) /q (q 4 +q q 4 *q Q)))))
  (A,e,h,mu,eta)

-- Sketch: Every fixed fraction operation agrees with its exact
-- source word pair, including totalized division.
theorem parameter_source (m count quality e H : ℕ) :
    parameter m count quality e H=encodeParam (paramBlock m count quality e H).value := by
  simp only [parameter,paramBlock,Charged.pay_value,encodeParam,Fraction.cube,Fraction.sq,
    Fraction.words_mul,Fraction.words_add,Fraction.words_div,Fraction.words_min,Fraction.words_ofNat]
  rfl

/-- Runtime a, public power cap, m, ell, remaining count, cuts. -/
abbrev Input := (ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)
def a (x : Input) := x.1.1
def C (x : Input) := x.1.2
def m (x : Input) := x.2.1
def ell (x : Input) := x.2.2.1
def left (x : Input) := x.2.2.2.1
def count (x : Input) := x.2.2.2.2
def exponent (x : Input) := (169*ell x-left x)/2
def H (x : Input) := Library.cappedPower (exponent x) (C x)
def conditioning (x : Input) := max 100 (clog (1+1300*m x+dim (m x) (count x)))
def output (x : Input) : Param × ℕ :=
  (parameter (m x) (count x) (quality (a x) (ell x)).1 (conditioning x) (H x),
    (quality (a x) (ell x)).2)

def HPlan : Algorithm (fun x : Input => (H x,x)) :=
  (Library.cappedPowerPlan.first Input).prepare (fun x : Input => ((exponent x,C x),x))
def condPlan : Algorithm (fun z : ℕ × Input => (conditioning z.2,z)) :=
  ((clogPlan.first (ℕ × Input)).prepare
    (fun z : ℕ × Input => (1+1300*m z.2+dim (m z.2) (count z.2),z))).map
      (fun z => (max 100 z.1,z.2))
def paramPlan : Algorithm output :=
  (HPlan.thenDo condPlan).map (fun z =>
    let x := z.2.2
    let qu := quality (a x) (ell x)
    (parameter (m x) (count x) qu.1 z.1 z.2.1,qu.2))

-- Sketch: Only one bounded power and one binary logarithm
-- precede the fixed arithmetic block.
def paramWork (x : Input) := 2*exponent x+2*clog (1+1300*m x+dim (m x) (count x))+20

theorem paramPlan_cost (x : Input) : paramPlan.cost x≤paramWork x := by
  change 1+Library.cappedPowerPlan.cost (exponent x,C x)+
    (1+clogPlan.cost (1+1300*m x+dim (m x) (count x))+1)+1≤_
  have hc := clogPlan_cost (1+1300*m x+dim (m x) (count x))
  unfold paramWork
  have hp := Library.cappedPowerPlan_cost (exponent x) (C x)
  omega

-- Sketch: The cap does not clip the required dyadic
-- denominator, and the shared conditioning logarithm is exact.
theorem output_source (x : Input) (h : 2^exponent x≤C x) :
    output x=(encodeParam (parameterPlan (m x) (169*ell x-left x) (count x)
      (qualityPlan (a x) (ell x)).value.1).value,(qualityPlan (a x) (ell x)).value.2) := by
  unfold output parameterPlan conditioning H Library.cappedPower refinementLogPlan
  rw [min_eq_right h,clog_eq,quality_source,parameter_source]
  simp [exponent]

end BlockFlow.Impl.Settings.Words
