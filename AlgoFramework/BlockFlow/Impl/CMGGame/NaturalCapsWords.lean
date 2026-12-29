import BlockFlow.Impl.CMGPrep.NaturalWeightsWords
import Engine.PlanAllocation
import MachineKit.QuoteInvariantProgram
import MachineKit.WordDispatch

/-! # Common-grid auxiliary capacity construction

The graph capacities, actual degrees, and repair boundary
weights share the original grid. Positive parameter ratios
φ and ε have separately supplied numerator/denominator
fields. Multiplying the grid by twice both denominators
represents every auxiliary block exactly. One fixed-size
natural expression computes each edge numerator, including
the parent mask and current round or repair selection. -/

namespace BlockFlow.Impl.CMGGame.NaturalCapsWords

open Engine MachineKit.Control

abbrev Graph := CMGPrep.NaturalWeightsWords.Input
/-- φ numerator/denominator, ε numerator/denominator. -/
abbrev Params := (Nat × Nat) × Nat × Nat
/-- Graph, scale parameters, mode (0 round or 1 repair),
active/left eligibility, right/removed mask, actual and
outer boundary degree numerators. -/
abbrev Input := Graph × Params × Nat × List Nat × List Nat × List Nat × List Nat
abbrev Output := Nat × List Nat

def graph (x : Input) := x.1
def params (x : Input) := x.2.1
def mode (x : Input) := x.2.2.1
def active (x : Input) := x.2.2.2.1
def side (x : Input) := x.2.2.2.2.1
def actual (x : Input) := x.2.2.2.2.2.1
def outer (x : Input) := x.2.2.2.2.2.2

def n (x : Input) := CMGPrep.NaturalWeightsWords.n x.1
def m (x : Input) := CMGPrep.NaturalWeightsWords.m x.1
def denFactor (x : Input) := 2*(params x).1.2*(params x).2.2
def grid (x : Input) := CMGPrep.NaturalWeightsWords.D x.1*denFactor x

def sourceScale (x : Input) := 2*(params x).1.1*(params x).2.2
def lossScale (x : Input) := 2*(params x).1.1*(params x).2.1
def hubScale (x : Input) := (params x).1.1*(params x).2.1
def sinkScale (x : Input) := 24*(params x).1.1*(params x).2.2

def parent (x : Input) (v : Nat) : Prop := CMGPrep.NaturalWeightsWords.member (graph x) v
instance (x : Input) (v : Nat) : Decidable (parent x v) := inferInstanceAs (Decidable (CMGPrep.NaturalWeightsWords.member (graph x) v))

def oldArc (x : Input) (i : Nat) :=
  let uv := Coordinates.read (CMGPrep.NaturalWeightsWords.ends (graph x)) i
  if parent x uv.1 ∧ parent x uv.2 then denFactor x*Coordinates.read (CMGPrep.NaturalWeightsWords.cap (graph x)) i else 0

def hub (x : Input) (v : Nat) := if parent x v then hubScale x*Coordinates.read (actual x) v else 0

def sourceArm (x : Input) (v : Nat) :=
  if parent x v then
    lossScale x*Coordinates.read (actual x) v +
      (if mode x=0 then
        if Coordinates.read (active x) v ≠ 0 ∧ Coordinates.read (side x) v=0 then sourceScale x*Coordinates.read (actual x) v else 0
      else denFactor x*Coordinates.read (outer x) v)
  else 0

def sinkArm (x : Input) (v : Nat) :=
  if parent x v ∧ (if mode x=0 then Coordinates.read (side x) v ≠ 0 else Coordinates.read (side x) v=0) then
    sinkScale x*Coordinates.read (actual x) v else 0

def count (x : Input) := m x+3*n x

def cell (x : Input) (i : Nat) := if i<m x then oldArc x i else if i<m x+n x then hub x (i-m x)
  else if i<m x+2*n x then sourceArm x (i-m x-n x) else sinkArm x (i-m x-2*n x)

def output (x : Input) : Output := (grid x,(List.range (count x)).map (cell x))
def plan : Algorithm output := (Algorithm.fillRows count cell).map (fun z => (grid z.1,z.2))
def work (x : Input) := 3*count x+5

-- Sketch: Fill exactly one natural numerator per auxiliary
-- graph edge, then emit the shared product grid.
theorem solves : plan.kernel.Solves (fun x y => y=output x) work := by
  apply plan.correct.bound
  intro x
  change count x+1+(2*count x+3)+1≤_
  unfold work
  omega

instance : Growth work := by
  unfold work count n m CMGPrep.NaturalWeightsWords.n CMGPrep.NaturalWeightsWords.m
  infer_instance
attribute [charge_atom] work

noncomputable def tree : InvariantProgram plan.kernel := .infer _

set_option maxHeartbeats 8000000 in
-- Materialize the four disjoint blocks through one indexed fill.
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.CMGGame.NaturalCapsWords
