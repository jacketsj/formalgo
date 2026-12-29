import BlockFlow.Impl.Settings.Words.Execution.Range

/-! The gap and the trial count use the exact source fractions.
The response-root margin, radius, Lipschitz estimate and error
allowance are evaluated in small charged arithmetic regions. -/
set_option maxHeartbeats 4000000

namespace BlockFlow.Impl.Settings.Words.Execution
open Engine Engine.Library MachineKit.Control
local infixl:65 " +q " => plus
local infixl:70 " *q " => times
local infixl:70 " /q " => quot

abbrev GapFrame := Q × PrecisionInput
abbrev RadiusFrame := (Q × Q) × PrecisionInput

def margin (x : PrecisionInput) : GapFrame :=
  let g := x.2.1
  (lo g /q (q (U g) +q hi g +q (q (mass g) +q q 1) *q q (U g)),x)
def halfRadius (z : GapFrame) : RadiusFrame :=
  ((z.1 /q q 2,z.1 /q (q 2 *q h z.2.1)),z.2)
def lipschitz (z : RadiusFrame) : RadiusFrame :=
  ((hi z.2.2.1 *q h z.2.1 /q sq z.1.1,z.1.2),z.2)
def etaDistance (z : RadiusFrame) : RadiusFrame :=
  ((eta z.2.1 /q (q 2 +q z.1.1 +q q (mass z.2.2.1)),z.1.2),z.2)
def distance (z : RadiusFrame) : GapFrame := (lower z.1.2 z.1.1,z.2)
def gapSquared (z : GapFrame) : GapFrame :=
  (sq z.1 /q (q 2 *q (q 1 +q Y z.2.2.2)),z.2)
def gapClamp (z : GapFrame) : GapFrame := (lower (q 1) z.1,z.2)
def gapOutput (x : PrecisionInput) : GapFrame :=
  gapClamp (gapSquared (distance (etaDistance (lipschitz (halfRadius (margin x))))))

-- Sketch: Source arithmetic preserves the exact operation order,
-- hence even the unreduced pairs coincide.
theorem gapOutput_eq (x : PrecisionInput) : gapOutput x=(gap x.1 x.2.1 x.2.2,x) := by
  simp only [gapOutput,gapClamp,gapSquared,distance,etaDistance,lipschitz,halfRadius,margin,gap]

def gapPlan : Algorithm gapOutput :=
  ((((((Algorithm.act margin).map halfRadius).map lipschitz).map etaDistance).map
    distance).map gapSquared).map gapClamp

def halfDen (z : GapFrame) : Q × GapFrame := (z.1 /q q 32,z)
def halfInput (z : Q × GapFrame) : Q × GapFrame := (q (U z.2.2.2.1) /q z.1,z.2)
def halfPlan : Algorithm (fun x : PrecisionInput => (log (halfRatio x),gapOutput x)) :=
  (((gapPlan.map halfDen).map halfInput).thenDo (logPlan.first GapFrame)).congr (fun x => by
    simp only [halfInput,halfDen,halfRatio,gapOutput_eq])

abbrev HalfFrame := ℕ × GapFrame
abbrev RateFrame := Q × HalfFrame
abbrev CountFrame := (ℕ × ℕ) × GapFrame
abbrev AllowFrame := (ℕ × ℕ × Q) × PrecisionInput

def rateInput (z : HalfFrame) : RateFrame := (q (rate z.2.2.2.1) /q mu z.2.2.1,z)
def countFrame (z : RateFrame) : CountFrame := ((z.2.1,ceil z.1*z.2.1),z.2.2)
def allowFrame (z : CountFrame) : AllowFrame :=
  ((z.1.1,z.1.2,z.2.1 /q (q 64 *q q (z.1.2+1))),z.2.2)
def iterFinish (z : AllowFrame) : Iteration × PrecisionInput :=
  let y := Y z.2.2.2
  let Λ := q 4 *q y *q (q 1 +q (q 1 +q y) *q q (mass z.2.2.1))
  ((z.1.1,z.1.2.1,z.1.2.2,z.1.2.2 /q (q 1 +q Λ)),z.2)

def iterationPlan : Algorithm (fun x : PrecisionInput => (iteration x,x)) :=
  ((((halfPlan.map rateInput).map countFrame).map allowFrame).map iterFinish).congr (fun x => by
    simp only [rateInput,countFrame,allowFrame,iterFinish,gapOutput_eq,iteration,iterations])

-- Sketch: Seven fixed gap operations, two ratio frames, one
-- logarithm and the four final iteration arithmetic operations.
def iterationFee (x : PrecisionInput) := iterationWork x+12
theorem iterationPlan_cost (x : PrecisionInput) : iterationPlan.cost x≤ iterationFee x := by
  change 9+logPlan.cost (halfRatio x)+4≤_
  have h := logPlan_cost (halfRatio x)
  unfold iterationFee iterationWork
  omega

instance : Growth iterationFee := by unfold iterationFee; infer_instance
attribute [charge_atom] iterationFee

theorem iterationSolves : iterationPlan.kernel.Solves (fun x y=>y=(iteration x,x)) iterationFee :=
  iterationPlan.correct.bound iterationPlan_cost

noncomputable def iterationTree : InvariantProgram iterationPlan.kernel := .infer _
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
noncomputable def iterationCode := compile_invariant_region(iterationTree)

end BlockFlow.Impl.Settings.Words.Execution
