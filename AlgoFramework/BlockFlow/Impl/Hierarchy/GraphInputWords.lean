import BlockFlow.Impl.Hierarchy.DriverWords
import Engine.RationalScaleBatchWord
import Engine.Library.NaturalDirectedIncidence
import Engine.ClonePlan
import MachineKit.MobileGrowth
import MachineKit.Retain

/-! Physical static graph preparation for one hierarchy call.
Scale and reduce the shared-grid column, build the exact directed
incidence, and retain the original endpoint and tail arrays
across all hierarchy levels. -/
namespace BlockFlow.Impl.Hierarchy.GraphInputWords

open Engine Engine.Library Engine.RationalWords MachineKit.Control

abbrev Raw := NaturalIncidence.Directed.Input
/-- Scale numerator, common denominator, directed endpoint graph,
and original natural capacity numerators. -/
abbrev Input := Nat × Nat × Raw × List Nat
abbrev Output := DriverWords.Graph
abbrev Scaled := Raw × List Words
abbrev Indexed := (List Nat × List Nat) × Scaled

def graph (x : Input) := x.2.2.1
def scaleInput (x : Input) : ScaleBatch.Input := (x.2.2.2,x.1,x.2.1)
def scaled (x : Input) : Scaled := (graph x,ScaleBatch.values (scaleInput x))
def prepareScale (x : Input) : ScaleBatch.Input × Raw := (scaleInput x,graph x)
def preparePlan : Algorithm prepareScale := Algorithm.act prepareScale
def scaleCore : Algorithm ScaleBatch.values := ⟨ScaleBatch.plan.kernel,ScaleBatch.work,ScaleBatch.solves⟩
def scalePlan : Algorithm scaled := (preparePlan.thenDo (scaleCore.first Raw)).map Prod.swap

/-- Copy the endpoint list once: the temporary incidence builder
consumes its graph, while every later parent uses the retained graph. -/
def duplicate : Algorithm (fun x : Scaled => (x.1,x)) :=
  ((ClonePlan.plan Raw).first (List Words)).map (fun z => (z.1.1,z.1.2,z.2))

def incidenceCore : Algorithm NaturalIncidence.Directed.output :=
  ⟨NaturalIncidence.Directed.plan.kernel,NaturalIncidence.Directed.work,NaturalIncidence.Directed.solves⟩
def indexed (x : Scaled) : Indexed := (NaturalIncidence.Directed.output x.1,x)
def indexPlan : Algorithm indexed := duplicate.thenDo (incidenceCore.first Scaled)

def tails (x : Raw) := x.2.2.map Prod.fst
def output (x : Input) : Output :=
  let g := graph x
  (g.1,g.2.1,NaturalIncidence.Directed.output g,tails g,g.2.2,ScaleBatch.values (scaleInput x))
def finish (z : Indexed) : Output :=
  (z.2.1.1,z.2.1.2.1,z.1,tails z.2.1,z.2.1.2.2,z.2.2)
def tailPlan : Algorithm finish :=
  ((Algorithm.fillRows (fun z : Indexed => z.2.1.2.2.length)
    (fun z i => (Coordinates.read z.2.1.2.2 i).1)).map
      (fun z => (z.1.2.1.1,z.1.2.1.2.1,z.1.1,z.2,z.1.2.1.2.2,z.1.2.2))).congr
        (fun z => by
          have h : (List.range z.2.1.2.2.length).map
              (fun i => (Coordinates.read z.2.1.2.2 i).1)=tails z.2.1 := by
            unfold tails
            rw [show (fun i => (Coordinates.read z.2.1.2.2 i).1)=
              Prod.fst ∘ Coordinates.read z.2.1.2.2 from rfl,← List.map_map,FlatRuns.read_range]
          simp only [finish,h])

def plan : Algorithm output := (scalePlan.thenDo indexPlan).thenDo tailPlan

def scaleWork (x : Input) := ScaleBatch.work (scaleInput x)+2
def work (x : Input) := scaleWork x+NaturalIncidence.Directed.work (graph x)+
  10*(graph x).2.2.length+14

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := by
  apply plan.correct.bound
  intro x
  change (1+ScaleBatch.work (scaleInput x)+1)+
    (ClonePlan.work (graph x)+1+NaturalIncidence.Directed.work (graph x))+
    ((graph x).2.2.length+1+(2*(graph x).2.2.length+3)+1) ≤ _
  simp only [ClonePlan.work_prod,ClonePlan.work_nat,ClonePlan.work_list]
  unfold work scaleWork
  omega

noncomputable def prepareTree : InvariantProgram preparePlan.kernel := .infer _
noncomputable def prepareCode := compile_invariant_region(prepareTree)

theorem prepares : preparePlan.kernel.Solves (fun x y => y=prepareScale x) (fun _ => 1) :=
  preparePlan.correct

instance : Growth scaleWork := by
  letI : Growth (fun y : ScaleBatch.Input × Raw => ScaleBatch.work y.1) := Growth.fst (B := Raw) ScaleBatch.work
  letI : Growth (fun x : Input => ScaleBatch.work (scaleInput x)) :=
    prepareCode.nextGrowth prepares (fun y => ScaleBatch.work y.1)
  unfold scaleWork
  infer_instance

instance : Growth work := by
  letI : Growth (fun z : Raw × List Nat => NaturalIncidence.Directed.work z.1) :=
    Growth.fst (B := List Nat) NaturalIncidence.Directed.work
  letI : Growth (fun z : Nat × (Raw × List Nat) => NaturalIncidence.Directed.work z.2.1) :=
    Growth.snd (A := Nat) (fun z : Raw × List Nat => NaturalIncidence.Directed.work z.1)
  letI : Growth (fun x : Input => NaturalIncidence.Directed.work (graph x)) :=
    Growth.snd (A := Nat) (fun z : Nat × (Raw × List Nat) => NaturalIncidence.Directed.work z.2.1)
  letI : Growth (fun z : Raw => z.2.2.length) := by infer_instance
  letI : Growth (fun z : Raw × List Nat => z.1.2.2.length) :=
    Growth.fst (B := List Nat) (fun z : Raw => z.2.2.length)
  letI : Growth (fun z : Nat × (Raw × List Nat) => z.2.1.2.2.length) :=
    Growth.snd (A := Nat) (fun z : Raw × List Nat => z.1.2.2.length)
  letI : Growth (fun x : Input => (graph x).2.2.length) :=
    Growth.snd (A := Nat) (fun z : Nat × (Raw × List Nat) => z.2.1.2.2.length)
  unfold work
  infer_instance

noncomputable def scaleTree : InvariantProgram scalePlan.kernel := .infer _
noncomputable def indexTree : InvariantProgram indexPlan.kernel := .infer _
noncomputable def tailTree : InvariantProgram tailPlan.kernel := .infer _
noncomputable def tree : InvariantProgram plan.kernel := .thenDo (.thenDo scaleTree indexTree) tailTree
set_option maxHeartbeats 12000000 in
-- Compile the canonical fraction reductions and the shared sparse
-- directed incidence builder, using only fixed-size scalar frames.
set_option maxRecDepth 16000 in
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Hierarchy.GraphInputWords
