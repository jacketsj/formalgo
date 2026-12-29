import BlockFlow.Impl.Settings.Words.Parameter
import BlockFlow.Impl.Settings.TrialRange

/-! Physical response-range preparation. Two verified logarithm
calls and two publicly capped power calls yield the up/down
range and the exact unreduced response bound. -/

namespace BlockFlow.Impl.Settings.Words
open Engine Engine.Library MachineKit.Control

local infixl:65 " +q " => plus
local infixl:70 " *q " => times
local infixl:70 " /q " => quot

abbrev Geometry := (ℕ × ℕ × ℕ × ℕ × ℕ) × Q × Q
abbrev Range := (ℕ × ℕ × ℕ × ℕ) × Q

def alpha (p : Param) := p.1
def pLog (p : Param) := p.2.1
def h (p : Param) := p.2.2.1
def mu (p : Param) := p.2.2.2.1
def eta (p : Param) := p.2.2.2.2
def N (g : Geometry) := g.1.1
def pCount (g : Geometry) := g.1.2.1
def qCount (g : Geometry) := g.1.2.2.1
def U (g : Geometry) := g.1.2.2.2.1
def mass (g : Geometry) := g.1.2.2.2.2
def lo (g : Geometry) := g.2.1
def hi (g : Geometry) := g.2.2
def cutoff (g : Geometry) := 260*U g
def rate (g : Geometry) := 200*(800+300*mass g)*U g
def up (r : Range) := r.1.1
def down (r : Range) := r.1.2.1
def upPow (r : Range) := r.1.2.2.1
def downPow (r : Range) := r.1.2.2.2
def bound (r : Range) := r.2
def Y (r : Range) := q 2 *q (q 1 +q bound r)

def encodeGeom (g : TrialGeometry) : Geometry :=
  ((g.N,g.p,g.q,g.U,g.mass),g.lo.words,g.hi.words)
def encodeRange (r : TrialRange) : Range :=
  ((r.up,r.down,r.upPow,r.downPow),r.bound.words)

def geometry (m count overlap : ℕ) (p : Param) : Geometry :=
  let mass := 2*overlap+1
  let U := dim m count+1200*m*pLog p+9*m*mass+12*m
  let den := q (alpha p) *q h p
  ((3*m,count+m,3*m,U,mass),q 1 /q den,q (m+1) /q den)

-- Sketch: Both raw fraction endpoints are precisely the
-- source geometry's two divisions at the same parameters.
theorem geometry_source (m count overlap : ℕ) (p : ParameterData) :
    geometry m count overlap (encodeParam p)=encodeGeom (geometryPlan m count overlap p).value := by
  simp only [geometry,geometryPlan,Charged.pay_value,encodeGeom,Fraction.words_div,Fraction.words_mul,Fraction.words_ofNat]
  rfl

def upLog (g : Geometry) := clog (1+cutoff g)+5
def downRatio (g : Geometry) (u : ℕ) := (q (U g) +q hi g +q q (rate g) *q q u) /q lo g
def responseBound (p : Param) (g : Geometry) (u : ℕ) :=
  higher (q (cutoff g))
    (higher (q (7*(N g+pCount g+cutoff g))) (higher (q 1 /q h p) (q u)))

abbrev RangeInput := ℕ × Param × Geometry
def range (x : RangeInput) : Range :=
  let u := upLog x.2.2
  let d := log (downRatio x.2.2 u)
  let U := Library.cappedPower u x.1
  let D := Library.cappedPower (2*d) x.1
  ((u,d,U,D),responseBound x.2.1 x.2.2 U)

abbrev UpFrame := ℕ × RangeInput
abbrev DownFrame := ℕ × UpFrame
abbrev PowerFrame := ℕ × DownFrame
def upPlan : Algorithm (fun x : RangeInput => (upLog x.2.2,x)) :=
  ((clogPlan.first RangeInput).prepare (fun x : RangeInput => (1+cutoff x.2.2,x))).map
    (fun z => (z.1+5,z.2))
def downPlan : Algorithm (fun z : UpFrame => (log (downRatio z.2.2.2 z.1),z)) :=
  (logPlan.first UpFrame).prepare (fun z : UpFrame => (downRatio z.2.2.2 z.1,z))
def upPowerPlan : Algorithm (fun z : DownFrame => (Library.cappedPower z.2.1 z.2.2.1,z)) :=
  (Library.cappedPowerPlan.first DownFrame).prepare (fun z : DownFrame => ((z.2.1,z.2.2.1),z))
def downPowerPlan : Algorithm (fun z : PowerFrame => (Library.cappedPower (2*z.2.1) z.2.2.2.1,z)) :=
  (Library.cappedPowerPlan.first PowerFrame).prepare
    (fun z : PowerFrame => ((2*z.2.1,z.2.2.2.1),z))
def rangePlanWords : Algorithm range :=
  (((upPlan.thenDo downPlan).thenDo upPowerPlan).thenDo downPowerPlan).map
    (fun z => ((z.2.2.2.1,z.2.2.1,z.2.1,z.1),
      responseBound z.2.2.2.2.2.1 z.2.2.2.2.2.2 z.2.1))

-- Sketch: Add both logarithm bounds, both charge-per-exponent
-- power allowances and the constant retained frames.
def rangeWork (x : RangeInput) := 4*up (range x)+6*down (range x)+30

theorem rangePlanWords_cost (x : RangeInput) : rangePlanWords.cost x≤rangeWork x := by
  let u := upLog x.2.2
  let d := log (downRatio x.2.2 u)
  change (1+clogPlan.cost (1+cutoff x.2.2)+1)+(1+logPlan.cost (downRatio x.2.2 u))+
    (1+Library.cappedPowerPlan.cost (u,x.1))+
    (1+Library.cappedPowerPlan.cost (2*d,x.1))+1≤_
  rw [Library.cappedPowerPlan_cost,Library.cappedPowerPlan_cost]
  have hu := clogPlan_cost (1+cutoff x.2.2)
  have hd := logPlan_cost (downRatio x.2.2 u)
  change _ ≤ 4*u+6*d+30
  unfold d u upLog at hd ⊢
  omega

-- Sketch: Every intermediate raw fraction uses the original
-- source arithmetic. Exact power premises make both cap
-- guards transparent.
theorem range_source (C : ℕ) (g : TrialGeometry) (p : ParameterData)
    (hu : (2:ℕ)^((rangePlan g p).value.up)≤C)
    (hd : (2:ℕ)^(2*(rangePlan g p).value.down)≤C) :
    range (C,encodeParam p,encodeGeom g)=encodeRange (rangePlan g p).value := by
  let u := Nat.clog 2 (1+g.cutoff)+5
  let d := (Fraction.logPlan ((Fraction.ofNat g.U+g.hi+Fraction.ofNat g.rate*Fraction.ofNat u)/g.lo)).value
  have hh : upLog (encodeGeom g)=u := by simp [upLog,clog_eq,u,cutoff,U,encodeGeom,TrialGeometry.cutoff]
  have hd' : log (downRatio (encodeGeom g) u)=d := by
    have hq : downRatio (encodeGeom g) u=
        ((Fraction.ofNat g.U+g.hi+Fraction.ofNat g.rate*Fraction.ofNat u)/g.lo).words := by
      simp only [downRatio,Fraction.words_div,Fraction.words_mul,Fraction.words_add,Fraction.words_ofNat]
      rfl
    rw [hq,log_words]
  unfold range
  simp only [hh,hd',Library.cappedPower]
  simp only [rangePlan,Charged.thenDo_value,Charged.pay_value,ceilLogPlan_value,
    BlockFlow.MaxFlow.Input.powerTwoPlan_value] at hu hd
  change 2^u≤C at hu
  change 2^(2*d)≤C at hd
  rw [min_eq_right hu,min_eq_right hd]
  unfold rangePlan encodeRange
  simp only [Charged.thenDo_value,Charged.pay_value,ceilLogPlan_value,
    BlockFlow.MaxFlow.Input.powerTwoPlan_value]
  change ((u,d,2^u,2^(2*d)),responseBound (encodeParam p) (encodeGeom g) (2^u))=_
  simp only [responseBound,Fraction.words_max,Fraction.words_div,Fraction.words_ofNat]
  rfl

end BlockFlow.Impl.Settings.Words
