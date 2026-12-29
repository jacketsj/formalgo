import BlockFlow.MaxFlow.Public.ReadScan
import BlockFlow.MaxFlow.Return.Run

/-! # Bounded parser of the public output record

The natural code stores two scalar fields followed by three
length-prefixed lists. Every list length is clipped to the number
of available cells before allocation. Each payload is gathered in
order from the finite decoded stream.
-/
namespace BlockFlow.MaxFlow.Public.Read

open Engine MachineKit.Control

def lengthAt (xs : List Nat) (i : Nat) := min (Coordinates.read xs i) (xs.length-(i+1))

def flowLength (xs : List Nat) := lengthAt xs 2
def markHeader (xs : List Nat) := 3+flowLength xs
def markLength (xs : List Nat) := lengthAt xs (markHeader xs)
def labelHeader (xs : List Nat) := markHeader xs+1+markLength xs
def labelLength (xs : List Nat) := lengthAt xs (labelHeader xs)

def flowCell (xs : List Nat) (j : Nat) := Coordinates.read xs (3+j)
def markCell (xs : List Nat) (j : Nat) := Coordinates.read xs (markHeader xs+1+j)
def labelCell (xs : List Nat) (j : Nat) := Coordinates.read xs (labelHeader xs+1+j)

def parse (xs : List Nat) : Return.Output :=
  (Coordinates.read xs 0,Coordinates.read xs 1,
    Coordinates.tabulate (flowLength xs) (flowCell xs),
    Coordinates.tabulate (markLength xs) (markCell xs),
    Coordinates.tabulate (labelLength xs) (labelCell xs))

-- Header reads are ordinary checked scalar actions. Later allocation
-- lengths are the materialized small naturals in this frame.
abbrev First := Nat × List Nat
abbrev Second := Nat × Nat × List Nat
abbrev ShapeFrame := Nat × Nat × Nat × List Nat

def firstHeader (xs : List Nat) : First := (flowLength xs,xs)
def secondHeader (z : First) : Second := (z.1,lengthAt z.2 (3+z.1),z.2)
def thirdHeader (z : Second) : ShapeFrame :=
  (z.1,z.2.1,lengthAt z.2.2 (3+z.1+1+z.2.1),z.2.2)

abbrev FlowFrame := ShapeFrame × List Nat
abbrev MarkFrame := FlowFrame × List Nat

def flowPlan := Algorithm.fillRows (fun z : ShapeFrame=>z.1)
  (fun z j=>Coordinates.read z.2.2.2 (3+j))
def markPlan := Algorithm.fillRows (fun z : FlowFrame=>z.1.2.1)
  (fun z j=>Coordinates.read z.1.2.2.2 (3+z.1.1+1+j))
def labelPlan := Algorithm.fillRows (fun z : MarkFrame=>z.1.1.2.2.1)
  (fun z j=>Coordinates.read z.1.1.2.2.2 (3+z.1.1.1+1+z.1.1.2.1+1+j))
def parsePlan : Algorithm parse :=
  ((((((Algorithm.act firstHeader).map secondHeader).map thirdHeader).thenDo flowPlan).thenDo
    markPlan).thenDo labelPlan).map (fun z =>
      (Coordinates.read z.1.1.1.2.2.2 0,Coordinates.read z.1.1.1.2.2.2 1,z.1.1.2,z.1.2,z.2))

def parseWork (xs : List Nat) := 9*xs.length+16

private theorem length_le (xs : List Nat) (i : Nat) : lengthAt xs i ≤ xs.length :=
  (min_le_right _ _).trans (Nat.sub_le _ _)

theorem parse_cost (xs : List Nat) : parsePlan.cost xs ≤ parseWork xs := by
  change 1+1+1+(flowLength xs+1+(2*flowLength xs+3))+
    (markLength xs+1+(2*markLength xs+3))+
    (labelLength xs+1+(2*labelLength xs+3))+1 ≤ _
  have hf : flowLength xs ≤ xs.length := length_le xs _
  have hm : markLength xs ≤ xs.length := length_le xs _
  have hl : labelLength xs ≤ xs.length := length_le xs _
  unfold parseWork
  omega

instance : Growth parseWork := by unfold parseWork; infer_instance

noncomputable def parseRegion : VerifiedRegion parse := verified_bounded(parsePlan,parseWork,parse_cost)

theorem parse_region_work (xs : List Nat) : parseRegion.plan.cost xs=parseWork xs := rfl

def clipped (c : Nat) (y : Return.Output) : Return.Output :=
  (min c y.1,min c y.2.1,y.2.2.1.map (min c),y.2.2.2.1.map (min c),y.2.2.2.2.map (min c))

def output (x : Input) : Return.Output := parse (scan x)

noncomputable def region : VerifiedRegion output := scanRegion.thenDo parseRegion

theorem work (x : Input) :
    region.plan.cost x=(5*width x+29)*count x+21 := by
  change scanRegion.plan.cost x+parseRegion.plan.cost (scan x)=_
  rw [scan_region_work,parse_region_work,scanWork,parseWork,scan_length]
  ring

/-- Cost charges each bit scan and every parsed list cell. The
coefficient is independent of the decoded numerical values. -/
theorem work_le (x : Input) :
    region.plan.cost x ≤ 200*(x.1+1)*(x.2.2.2.length+1) := by
  rw [work]
  have h := Nat.mul_le_mul_left (5*width x+29) (count_le x)
  change (5*width x+29)*count x+21 ≤ 200*(width x+1)*((bank x).length+1)
  calc
    _  ≤  (5*width x+29)*((bank x).length+5)+21 := Nat.add_le_add_right h _
    _  ≤  _ := by
      have hh := Nat.zero_le (width x*(bank x).length)
      nlinarith

end BlockFlow.MaxFlow.Public.Read
