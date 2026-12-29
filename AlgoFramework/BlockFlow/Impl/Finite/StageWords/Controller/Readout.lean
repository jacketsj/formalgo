import BlockFlow.Impl.Finite.StageWords.Controller.Split
import BlockFlow.Impl.Finite.StageWords.ReadoutLink
import BlockFlow.Impl.Finite.ReadoutWords.PhysicalMachine
import BlockFlow.Impl.Settings.Words.Plan
import Engine.ClonePlan

/-! Actual accepted solver readout preparation. Gather the
observed response and price words in their original numerical
coordinate order. The split incidence is computed by the
existing physical two-endpoint table constructor and the
actual returned family supplies the member CSR. -/

namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Readout
open Engine Engine.Library Engine.FixedGrid Engine.FixedGrid.Storage MachineKit.Control
open BlockFlow.Impl.Settings

abbrev Input := Boundary.Input × (List ℕ × List ℕ) × Words.Param × ℕ × Engine.FixedGrid.Storage.Dynamic

def L (x : Input) := x.2.1.1.length
def h (x : Input) := Words.h x.2.2.1
def α (x : Input) := Words.alpha x.2.2.1
def N (x : Input) := x.2.2.2.1
def n (x : Input) := Boundary.n x.1
def m (x : Input) := Boundary.m x.1
def heads (x : Input) := (List.range (m x)).map (fun i => (Coordinates.read x.1.1.1.1.2.2 i).2)
def loadDenom (x : Input) := (List.range (m x)).map
  (fun i => 4*Coordinates.read x.1.2.2.1.1 (2*m x+i))
def responses (x : Input) := (List.range (3*m x)).map
  (Coordinates.read x.2.2.2.2.1)
def priceCoords (x : Input) := (List.range (L x+m x)).map
  (fun i => (Coordinates.read x.2.2.2.2.2.1 i).1)

abbrev IncFrame := (List ℕ × List ℕ) × List ℕ
def split (x : Input) : IncFrame :=
  let z := Split.output x.1
  (NaturalIncidence.Endpoint.output z.1,z.2)

def prepare (x : Input) : ReadoutWords.Input :=
  let z := split x
  (((n x,m x,L x),x.2.1,z.1),((N x,(h x).1,(h x).2),x.1.2.2.1.1,responses x),
    (Boundary.S x.1,N x,α x*(h x).1,(h x).2),heads x,z.2,loadDenom x,
    x.1.2.2.1.2,priceCoords x)

def output (x : Input) := ReadoutWords.output (prepare x)

/-- Actual physical split incidence, retaining the common
split numerator array. -/
def splitPlan : Algorithm (fun x : Input => (split x,x)) :=
  let p := ((Split.plan.prepare (fun x : Input => x.1)).thenDo
    (NaturalIncidence.Endpoint.plan.first (List ℕ))).first Input
  (ClonePlan.plan Input).thenDo p

abbrev SplitFrame := IncFrame × Input
def headsPlan : Algorithm (fun z : SplitFrame => (z,heads z.2)) :=
  Algorithm.fillRows (fun z : SplitFrame => m z.2) (fun z i => (Coordinates.read z.2.1.1.1.1.2.2 i).2)
abbrev HeadFrame := SplitFrame × List ℕ
def loadPlan : Algorithm (fun z : HeadFrame => (z,loadDenom z.1.2)) :=
  Algorithm.fillRows (fun z : HeadFrame => m z.1.2)
    (fun z i => 4*Coordinates.read z.1.2.1.2.2.1.1 (2*m z.1.2+i))
abbrev LoadFrame := HeadFrame × List ℕ
def responsePlan : Algorithm (fun z : LoadFrame => (z,responses z.1.1.2)) :=
  Algorithm.fillRows (fun z : LoadFrame => 3*m z.1.1.2)
    (fun z i => Coordinates.read z.1.1.2.2.2.2.2.1 i)
abbrev ResponseFrame := LoadFrame × List Parts
def pricePlan : Algorithm (fun z : ResponseFrame => (z,priceCoords z.1.1.1.2)) :=
  Algorithm.fillRows (fun z : ResponseFrame => L z.1.1.1.2+m z.1.1.1.2)
    (fun z i => (Coordinates.read z.1.1.1.2.2.2.2.2.2.1 i).1)

def preparePlan : Algorithm prepare :=
  ((((splitPlan.thenDo headsPlan).thenDo loadPlan).thenDo responsePlan).thenDo pricePlan).map
    (fun z : ResponseFrame × List Parts =>
      let x := z.1.1.1.1.2
      let d := z.1.1.1.1.1
      (((n x,m x,L x),x.2.1,d.1),((N x,(h x).1,(h x).2),x.1.2.2.1.1,z.1.2),
        (Boundary.S x.1,N x,α x*(h x).1,(h x).2),z.1.1.1.2,d.2,z.1.1.2,
        x.1.2.2.1.2,z.2))

/-- Complete physical accepted readout with genuine data
preparation and the previously compiled sparse update. -/
def plan : Algorithm output := preparePlan.thenDo ReadoutWords.plan

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Readout
