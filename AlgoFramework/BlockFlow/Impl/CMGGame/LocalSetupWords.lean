import BlockFlow.Impl.CMGPrep.NaturalWeightsWords
import Engine.NaturalParentGeometry
import Engine.Library.OrderedCrossingsExact
import Engine.Library.SegmentLayoutExact
import Engine.ClonePlan
import MachineKit.MobileGrowth
import MachineKit.Retain

/-! # Prepare one compact physical game

The incident parent materializer has already trimmed the graph and
restricted the family. Convert its canonical capacity words back
to the known common numerator grid, form auxiliary endpoint arms,
and construct the actual crossing-edge rows using a sparse membership
join. Public controls are retained. -/

namespace BlockFlow.Impl.CMGGame.LocalSetupWords

open Engine Engine.Library Engine.RationalWords MachineKit.Control
open BlockFlow.Impl.CMGPrep

/-- Original grid, rounds, depth, projection grid, guard cap,
parameter tuple, and public fair counts and magnitude caps. -/
abbrev Control := Nat × Nat × Nat × Nat × Nat × (Words × Words × Words × Words) × (Nat × Nat × Nat × Nat × Nat)
abbrev Input := Control × NaturalParentGeometry.Local × (List Nat × List Nat)
abbrev AuxGraph := Nat × Nat × List (Nat × Nat)
abbrev Shared := AuxGraph × (PrependSegment.Table × PrependSegment.Table)
abbrev FairControls := (Nat × Nat × Words × Words × Nat) × Nat × Nat × Nat × Nat
abbrev Params := (Nat × Nat) × Nat × Nat
abbrev Output := Control × NaturalWeightsWords.Input × Shared

def D (c : Control) := c.1
def T (c : Control) := c.2.1
def depth (c : Control) := c.2.2.1
def F (c : Control) := c.2.2.2.1
def cap (c : Control) := c.2.2.2.2.1
def φ (c : Control) := c.2.2.2.2.2.1.1
def ε (c : Control) := c.2.2.2.2.2.1.2.1
def qRound (c : Control) := c.2.2.2.2.2.1.2.2.1
def qRepair (c : Control) := c.2.2.2.2.2.1.2.2.2
def N (c : Control) := c.2.2.2.2.2.2.1
def k (c : Control) := c.2.2.2.2.2.2.2.1
def K (c : Control) := c.2.2.2.2.2.2.2.2.1
def fairMass (c : Control) := c.2.2.2.2.2.2.2.2.2.1
def fairGuard (c : Control) := c.2.2.2.2.2.2.2.2.2.2

def params (c : Control) : Params := (((φ c).1.1,(φ c).2),(ε c).1.1,(ε c).2)
def fairControls (c : Control) (n mode : Nat) : FairControls :=
  ((n+1,n+2,ε c,if mode=0 then qRound c else qRepair c,N c),fairMass c,fairGuard c,k c,K c)

def n (x : Input) := x.2.1.1
def active (x : Input) := x.2.1.2.1
def m (x : Input) := x.2.1.2.2.1
def edges (x : Input) := x.2.1.2.2.2.1
def tops (x : Input) := x.2.1.2.2.2.2

def oldEnd (x : Input) (i : Nat) : Nat × Nat :=
  let e := Coordinates.read (edges x) i
  (e.2.1,e.2.2.1)
def oldCap (x : Input) (i : Nat) : Nat :=
  let e := (Coordinates.read (edges x) i).2.2.2
  (e.1.1-e.1.2)*(D x.1/e.2)
def parentBit (x : Input) (i : Nat) : Nat := if i<active x then 1 else 0

def auxEnd (x : Input) (i : Nat) : Nat × Nat :=
  if i < m x then oldEnd x i else if i < m x+n x then (n x,i-m x)
  else if i < m x+2*n x then (n x+1,i-m x-n x) else (n x+2,i-m x-2*n x)

def origEnds (x : Input) := (List.range (m x)).map (oldEnd x)
def origCaps (x : Input) := (List.range (m x)).map (oldCap x)
def parentBits (x : Input) := (List.range (n x)).map (parentBit x)
def auxEnds (x : Input) := (List.range (m x+3*n x)).map (auxEnd x)
def graph (x : Input) : NaturalWeightsWords.Input := (D x.1,n x,m x,origEnds x,origCaps x,parentBits x,tops x)
def auxiliary (x : Input) : AuxGraph := (n x+3,m x+3*n x,auxEnds x)
def tableInput (x : Input) : OrderedCrossings.Input := (auxiliary x,x.2.2)
def convertTables (z : OrderedCrossings.Output) : PrependSegment.Table × PrependSegment.Table :=
  (SegmentLayout.unpack z.1,SegmentLayout.unpack z.2)
def shared (x : Input) : Shared :=
  (auxiliary x,convertTables (OrderedCrossings.output (tableInput x)))

def one := Algorithm.fillRows m oldEnd
abbrev One := Input × List (Nat × Nat)
def two := Algorithm.fillRows (fun z : One => m z.1) (fun z => oldCap z.1)
abbrev Two := One × List Nat
def three := Algorithm.fillRows (fun z : Two => n z.1.1) (fun z => parentBit z.1.1)
abbrev Three := Two × List Nat
def four := Algorithm.fillRows (fun z : Three => m z.1.1.1+3*n z.1.1.1) (fun z => auxEnd z.1.1.1)
abbrev Four := Three × List (Nat × Nat)
abbrev Saved := Control × NaturalWeightsWords.Input × AuxGraph
abbrev Materialized := AuxGraph × Control × NaturalWeightsWords.Input × SparseCrossings.CSR

def arrange (z : Four) : Materialized :=
  let x := z.1.1.1.1
  ((n x+3,m x+3*n x,z.2),x.1,
    (D x.1,n x,m x,z.1.1.1.2,z.1.1.2,z.1.2,tops x),x.2.2)
def materialized (x : Input) : Materialized := (auxiliary x,x.1,graph x,x.2.2)
def materialize : Algorithm materialized := (((one.thenDo two).thenDo three).thenDo four).map arrange

/-- The auxiliary endpoint list survives the crossing construction.
Copy it once using the charged structural clone; only the other
copy is consumed by the stable tagged-incidence builder. -/
def duplicate : Algorithm (fun z : Materialized => ((z.1,z.2.2.2),z.2.1,z.2.2.1,z.1)) :=
  ((ClonePlan.plan AuxGraph).first (Control × NaturalWeightsWords.Input × SparseCrossings.CSR)).map
    (fun z => ((z.1.1,z.2.2.2),z.2.1,z.2.2.1,z.1.2))
def prepared (x : Input) : OrderedCrossings.Input × Saved :=
  (tableInput x,x.1,graph x,auxiliary x)
def prepPlan : Algorithm prepared := materialize.thenDo duplicate
def tableCore : Algorithm OrderedCrossings.output :=
  ⟨OrderedCrossings.plan.kernel,OrderedCrossings.work,OrderedCrossings.solves⟩
def viewPlan : Algorithm convertTables :=
  (SegmentLayout.unpackPlan.first SparseCrossings.CSR).thenDo
    (SegmentLayout.unpackPlan.second PrependSegment.Table)
def output (x : Input) : Output := (x.1,graph x,shared x)
def plan : Algorithm output :=
  ((prepPlan.thenDo (tableCore.first Saved)).thenDo (viewPlan.first Saved)).map
    (fun z => (z.2.1,z.2.2.1,z.2.2.2,z.1))

def prepareWork (x : Input) := 16*m x+33*n x+26

theorem prepPlan_cost (x : Input) : prepPlan.cost x ≤ prepareWork x := by
  change (m x+1+(2*m x+3))+(m x+1+(2*m x+3))+(n x+1+(2*n x+3))+
    (m x+3*n x+1+(2*(m x+3*n x)+3))+1+ClonePlan.work (auxiliary x)+1 ≤ _
  simp only [ClonePlan.work_prod,ClonePlan.work_nat,ClonePlan.work_list,
    auxiliary,auxEnds,List.length_map,List.length_range]
  unfold prepareWork
  omega

theorem prepares : prepPlan.kernel.Solves (fun x y => y=prepared x) prepareWork :=
  prepPlan.correct.bound prepPlan_cost

def work (x : Input) := prepareWork x+OrderedCrossings.work (tableInput x)+6*x.2.2.1.length+11

-- Sketch: Pay the four local fills, the one owned clone, the sparse
-- membership join, and the two final cumulative-header conversions.
theorem solves : plan.kernel.Solves (fun x y => y=output x) work := by
  apply plan.correct.bound
  intro x
  have hcount := OrderedCrossings.output_rowCounts (tableInput x)
  change (OrderedCrossings.output (tableInput x)).1=x.2.2 ∧
    (OrderedCrossings.output (tableInput x)).2.1.length=x.2.2.1.length at hcount
  change prepPlan.cost x+OrderedCrossings.work (tableInput x)+
    (SegmentLayout.unpackPlan.cost (OrderedCrossings.output (tableInput x)).1+
      SegmentLayout.unpackPlan.cost (OrderedCrossings.output (tableInput x)).2)+1 ≤ _
  rw [SegmentLayout.unpack_price,SegmentLayout.unpack_price,hcount.1,hcount.2]
  have hprep := prepPlan_cost x
  unfold work
  omega

instance : Growth prepareWork := by unfold prepareWork m n; infer_instance

set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 4000000
set_option synthInstance.maxSize 65536

noncomputable def prepTree : InvariantProgram prepPlan.kernel := .infer _
noncomputable def prepCode := compile_invariant_region(prepTree)

instance : Growth work := by
  letI : Growth (fun y : OrderedCrossings.Input × Saved => OrderedCrossings.work y.1) :=
    Growth.fst (B := Saved) OrderedCrossings.work
  letI : Growth (fun x : Input => OrderedCrossings.work (tableInput x)) :=
    prepCode.nextGrowth prepares (fun y => OrderedCrossings.work y.1)
  letI : Growth (fun x : Input => x.2.2.1.length) := by infer_instance
  unfold work
  infer_instance

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.thenDo (.cached prepCode prepTree)
    (.retain OrderedCrossings.code OrderedCrossings.tree Saved)) (.infer _)) (.infer _)
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.CMGGame.LocalSetupWords
