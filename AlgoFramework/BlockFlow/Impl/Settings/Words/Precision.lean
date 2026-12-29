import BlockFlow.Impl.Settings.Words.Range
import BlockFlow.Impl.Settings.TrialPrecision

/-! Primitive word version of the exact gap, geometric iteration
count and final draw precision computations. Every fractional
expression has fixed arithmetic size. The three variable-length
operations are the certified ratio ceiling logarithms. -/

namespace BlockFlow.Impl.Settings.Words
open Engine Engine.Library MachineKit.Control

local infixl:65 " +q " => plus
local infixl:70 " *q " => times
local infixl:70 " /q " => quot

abbrev Iteration := ℕ × ℕ × Q × Q
abbrev Counts := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def halves (a : Iteration) := a.1
def K (a : Iteration) := a.2.1
def allowance (a : Iteration) := a.2.2.1
def error (a : Iteration) := a.2.2.2

def encodeIteration (a : TrialIteration) : Iteration :=
  (a.halves,a.K,a.allowance.words,a.error.words)
def encodeCounts (a : TrialCounts) : Counts :=
  (a.bits,a.up,a.down,a.bis,a.K,a.halves)

def gap (p : Param) (g : Geometry) (r : Range) : Q :=
  let U := q (U g)
  let mass := q (mass g)
  let margin := lo g /q (U +q hi g +q (mass +q q 1) *q U)
  let half := margin /q q 2
  let radius := margin /q (q 2 *q h p)
  let LF := hi g *q h p /q sq half
  let distance := lower radius (eta p /q (q 2 +q LF +q mass))
  lower (q 1) (sq distance /q (q 2 *q (q 1 +q Y r)))

-- Sketch: Word fraction operations commute with the exact
-- source fraction arithmetic.
theorem gap_source (p : ParameterData) (g : TrialGeometry) (r : TrialRange) :
    gap (encodeParam p) (encodeGeom g) (encodeRange r)=(gapPlan g p r).value.words := by
  simp only [gap,gapPlan,Charged.pay_value,TrialRange.Y,Fraction.sq,Fraction.words_min,
    Fraction.words_mul,Fraction.words_div,Fraction.words_add,Fraction.words_ofNat]
  rfl

abbrev PrecisionInput := Param × Geometry × Range
def iterations (x : PrecisionInput) (j : ℕ) : Iteration :=
  let p := x.1
  let g := x.2.1
  let r := x.2.2
  let ζ := gap p g r
  let K := ceil (q (rate g) /q mu p)*j
  let a := ζ /q (q 64 *q q (K+1))
  let Λ := q 4 *q Y r *q (q 1 +q (q 1 +q Y r) *q q (mass g))
  let ε := a /q (q 1 +q Λ)
  (j,K,a,ε)

def halfRatio (x : PrecisionInput) : Q := q (U x.2.1) /q (gap x.1 x.2.1 x.2.2 /q q 32)
def iteration (x : PrecisionInput) := iterations x (log (halfRatio x))
def iterationPlanWords : Algorithm (fun x : PrecisionInput => (iteration x,x)) :=
  ((logPlan.first PrecisionInput).prepare (fun x : PrecisionInput => (halfRatio x,x))).map
    (fun z => (iterations z.2 z.1,z.2))

-- Sketch: Substitute the exact gap, the verified ratio
-- logarithm, and the fixed arithmetic allowance.
set_option maxHeartbeats 1200000 in
-- Exact fixed fraction expressions have many expanded operations.
theorem iteration_source (p : ParameterData) (g : TrialGeometry) (r : TrialRange) :
    iteration (encodeParam p,encodeGeom g,encodeRange r)=encodeIteration
      (iterationPlan g p r (gapPlan g p r).value).value := by
  have hg := gap_source p g r
  have hh : halfRatio (encodeParam p,encodeGeom g,encodeRange r)=
      (Fraction.ofNat g.U/((gapPlan g p r).value/Fraction.ofNat 32)).words := by
    unfold halfRatio
    rw [hg]
    simp only [Fraction.words_div,Fraction.words_ofNat]
    rfl
  unfold iteration
  rw [hh,log_words]
  unfold iterations iterationPlan
  simp only [Charged.thenDo_value,Charged.pay_value,encodeIteration,TrialRange.Y,Fraction.words_mul,
    Fraction.words_add,Fraction.words_div,Fraction.words_ofNat,Fraction.ceil]
  rw [hg]
  have hc : ceil (q (rate (encodeGeom g)) /q mu (encodeParam p)) =
      (Fraction.ofNat g.rate/p.mu).ceil := by
    change ceil (NatFraction.div (Fraction.ofNat g.rate).words p.mu.words)=_
    rw [←Fraction.words_div]
    rfl
  simp only [hc,Fraction.ceil]
  rfl

abbrev FinishInput := Iteration × PrecisionInput
def bitRatio (z : FinishInput) : Q :=
  let g := z.2.2.1
  let num := 4*(mass g+2)*(pCount g + qCount g)*(2048*U g)^2
  q num /q allowance z.1
def bisRatio (z : FinishInput) : Q :=
  let p := z.2.1
  let g := z.2.2.1
  let r := z.2.2.2
  let range := (q 1 +q hi g *q h p *q q (downPow r) /q q 200) *q
    (q (upPow r) +q q 1 /q h p)
  let root := lower (error z.1) (q 1) /q (q 1 +q bound r)
  range /q root
def finish (z : FinishInput) : Counts :=
  (log (bitRatio z),up z.2.2.2,down z.2.2.2,log (bisRatio z),K z.1,halves z.1)

def bitsPlan : Algorithm (fun z : FinishInput => (log (bitRatio z),z)) :=
  (logPlan.first FinishInput).prepare (fun z : FinishInput => (bitRatio z,z))
def bisPlan : Algorithm (fun z : ℕ × FinishInput => (log (bisRatio z.2),z)) :=
  (logPlan.first (ℕ × FinishInput)).prepare (fun z : ℕ × FinishInput => (bisRatio z.2,z))
def finishPlan : Algorithm finish :=
  (bitsPlan.thenDo bisPlan).map (fun z =>
    (z.2.1,up z.2.2.2.2.2,down z.2.2.2.2.2,z.1,K z.2.2.1,halves z.2.2.1))

-- Sketch: Both ratios are the source fixed arithmetic
-- expressions and both logs agree exactly on their pairs.
theorem finish_source (p : ParameterData) (g : TrialGeometry) (r : TrialRange) (a : TrialIteration) :
    finish (encodeIteration a,encodeParam p,encodeGeom g,encodeRange r)=
      encodeCounts (finishTrialPlan g p r a).value := by
  unfold finish finishTrialPlan
  simp only [Charged.thenDo_value,Charged.pay_value,encodeCounts]
  have hbit : bitRatio (encodeIteration a,encodeParam p,encodeGeom g,encodeRange r)=
      (Fraction.ofNat (4*(g.mass+2)*(g.p+g.q)*(2048*g.U)^2)/a.allowance).words := by
    simp only [bitRatio,Fraction.words_div,Fraction.words_ofNat]
    rfl
  have hbis : bisRatio (encodeIteration a,encodeParam p,encodeGeom g,encodeRange r)=
      ((((Fraction.ofNat 1+g.hi*p.h*Fraction.ofNat r.downPow/Fraction.ofNat 200)*
      (Fraction.ofNat r.upPow+Fraction.ofNat 1/p.h)))/
      (Fraction.min a.error (Fraction.ofNat 1)/(Fraction.ofNat 1+r.bound))).words := by
    simp only [bisRatio,Fraction.words_div,Fraction.words_mul,Fraction.words_add,
      Fraction.words_min,Fraction.words_ofNat]
    rfl
  rw [hbit,hbis,log_words,log_words]
  rfl

-- Sketch: Three real logarithm loops plus constant framing.
def iterationWork (x : PrecisionInput) := 2*log (halfRatio x)+9
def finishWork (x : FinishInput) := 2*log (bitRatio x)+2*log (bisRatio x)+17

theorem iterationPlanWords_cost (x : PrecisionInput) :
    iterationPlanWords.cost x≤ iterationWork x := by
  change 1+logPlan.cost (halfRatio x)+1≤_
  have h := logPlan_cost (halfRatio x)
  unfold iterationWork
  omega

theorem finishPlan_cost (x : FinishInput) : finishPlan.cost x≤finishWork x := by
  change (1+logPlan.cost (bitRatio x))+(1+logPlan.cost (bisRatio x))+1≤_
  have ha := logPlan_cost (bitRatio x)
  have hb := logPlan_cost (bisRatio x)
  unfold finishWork
  omega

end BlockFlow.Impl.Settings.Words
