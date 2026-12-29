import BlockFlow.Impl.Finite.StageWords.Data
import BlockFlow.Impl.Finite.StageWords.Controller.RefineLocalMachine
import Engine.Library.NaturalIncidenceEndpoint
import Engine.Tabulate
import MachineKit.VerifiedMoving
import MachineKit.VerifiedRegionWork

/-! Compiled rounded readout `VerifiedRegion` wrapping `ReadoutWords.{plan,code}` (WP2c Phase B). -/

set_option autoImplicit false
set_option synthInstance.maxSize 16384
set_option maxRecDepth 8192

namespace BlockFlow.Word.StageRegion.Impl.Readout

open Engine Engine.Library Engine.FixedGrid MachineKit.Control Formalgo Formalgo.Lib.IR
open BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Outer.StageWords

abbrev ReadoutStatic := (ℕ × ℕ × ℕ) × List (ℕ × ℕ)
abbrev ReadoutInput :=
  ReadoutStatic × PointWords × (List ℕ × List ℕ) ×
    (ℕ × ℕ × FractionWords × FractionWords) × List Parts × List Parts

def n (x : ReadoutInput) : ℕ := x.1.1.1
def m (x : ReadoutInput) : ℕ := x.1.1.2.1
def J (x : ReadoutInput) : ℕ := x.1.1.2.2
def edges (x : ReadoutInput) : List (ℕ × ℕ) := x.1.2
def point (x : ReadoutInput) : PointWords := x.2.1
def cuts (x : ReadoutInput) : List ℕ × List ℕ := x.2.2.1
def L (x : ReadoutInput) : ℕ := (cuts x).1.length
def S (x : ReadoutInput) : ℕ := x.2.2.2.1.1
def N (x : ReadoutInput) : ℕ := x.2.2.2.1.2.1
def alpha (x : ReadoutInput) : FractionWords := x.2.2.2.1.2.2.1
def h (x : ReadoutInput) : FractionWords := x.2.2.2.1.2.2.2
def primalWords (x : ReadoutInput) : List Parts := x.2.2.2.2.1
def priceWords (x : ReadoutInput) : List Parts := x.2.2.2.2.2

def splitEndpoint (x : ReadoutInput) (i : ℕ) : ℕ × ℕ :=
  if i < m x then
    ((Coordinates.read (edges x) i).1, n x + i)
  else
    let e := i - m x
    ((Coordinates.read (edges x) e).2, n x + e)

def splitEdges (x : ReadoutInput) : List (ℕ × ℕ) :=
  (List.range (2 * m x)).map (splitEndpoint x)

def splitGraphInput (x : ReadoutInput) : NaturalIncidence.Endpoint.Input :=
  (n x + m x, 2 * m x, splitEdges x)

def heads (x : ReadoutInput) : List ℕ :=
  (List.range (m x)).map fun e => (Coordinates.read (edges x) e).2

def splitNums (x : ReadoutInput) : List ℕ :=
  (List.range (2 * m x)).map (Coordinates.read (point x).1)

def loadDenoms (x : ReadoutInput) : List ℕ :=
  (List.range (J x)).map fun j => 4 * Coordinates.read (point x).1 (2 * m x + j)

def prepare (x : ReadoutInput) : ReadoutWords.Input :=
  (((n x, m x, L x), cuts x, NaturalIncidence.Endpoint.output (splitGraphInput x)),
   ((N x, (h x).1, (h x).2), (point x).1, primalWords x),
   (S x, N x, (alpha x).1 * (h x).1, (alpha x).2 * (h x).2),
   heads x, splitNums x, loadDenoms x, (point x).2, priceWords x)

def output (x : ReadoutInput) : PointWords := ReadoutWords.output (prepare x)

def prepareWork (x : ReadoutInput) : ℕ :=
  NaturalIncidence.Endpoint.work (n x + m x, 2 * m x, []) + 15 * m x + 3 * J x + 40

def work (x : ReadoutInput) : ℕ :=
  prepareWork x + ReadoutWords.work (prepare x)

/-! ### Four linear fills feeding `NaturalIncidence.Endpoint` -/

abbrev EdgeFrame := ReadoutInput × List (ℕ × ℕ)
abbrev HeadFrame := EdgeFrame × List ℕ
abbrev SplitNumFrame := HeadFrame × List ℕ

def edgeFill : Algorithm (fun x : ReadoutInput => (x, splitEdges x)) :=
  Algorithm.fillRows (fun x : ReadoutInput => 2 * m x) splitEndpoint

def headFill : Algorithm (fun z : EdgeFrame => (z, heads z.1)) :=
  Algorithm.fillRows (fun z : EdgeFrame => m z.1)
    (fun z e => (Coordinates.read (edges z.1) e).2)

def splitNumFill : Algorithm (fun z : HeadFrame => (z, splitNums z.1.1)) :=
  Algorithm.fillRows (fun z : HeadFrame => 2 * m z.1.1)
    (fun z i => Coordinates.read (point z.1.1).1 i)

def loadDenomFill : Algorithm (fun z : SplitNumFrame => (z, loadDenoms z.1.1.1)) :=
  Algorithm.fillRows (fun z : SplitNumFrame => J z.1.1.1)
    (fun z j => 4 * Coordinates.read (point z.1.1.1).1 (2 * m z.1.1.1 + j))

abbrev Tail :=
  (ℕ × ℕ × ℕ) × (List ℕ × List ℕ) ×
    PrimalWords.Input × (ℕ × ℕ × ℕ × ℕ) ×
    List ℕ × List ℕ × List ℕ × List Parts × List Parts

def fillsOut (x : ReadoutInput) : NaturalIncidence.Endpoint.Input × Tail :=
  (splitGraphInput x,
    ((n x, m x, L x), cuts x,
     ((N x, (h x).1, (h x).2), (point x).1, primalWords x),
     (S x, N x, (alpha x).1 * (h x).1, (alpha x).2 * (h x).2),
     heads x, splitNums x, loadDenoms x, (point x).2, priceWords x))

def fillsPlan : Algorithm fillsOut :=
  (((edgeFill.thenDo headFill).thenDo splitNumFill).thenDo loadDenomFill).map
    fun z : SplitNumFrame × List ℕ =>
      let x := z.1.1.1.1
      ((n x + m x, 2 * m x, z.1.1.1.2),
        ((n x, m x, L x), cuts x,
         ((N x, (h x).1, (h x).2), (point x).1, primalWords x),
         (S x, N x, (alpha x).1 * (h x).1, (alpha x).2 * (h x).2),
         z.1.1.2, z.1.2, z.2, (point x).2, priceWords x))

def fillsFee (x : ReadoutInput) : ℕ := 15 * m x + 3 * J x + 17

theorem fills_cost (x : ReadoutInput) : fillsPlan.cost x ≤ fillsFee x := by
  change ((2 * m x + 1) + (2 * (2 * m x) + 3)) + ((m x + 1) + (2 * m x + 3)) +
    ((2 * m x + 1) + (2 * (2 * m x) + 3)) + ((J x + 1) + (2 * J x + 3)) + 1 ≤ _
  unfold fillsFee
  omega

private local instance : Growth fillsFee := by
  unfold fillsFee m J; infer_instance

set_option maxHeartbeats 8000000 in
-- Compiling the four linear fills of readout preparation into a mobile region.
set_option synthInstance.maxHeartbeats 2000000 in
noncomputable def fillsCode := compile_moving_region(fillsPlan.kernel)

noncomputable def fillsRegion : VerifiedRegion fillsOut :=
  VerifiedRegion.ofBound fillsPlan fillsCode fillsFee fills_cost

/-! ### Reuse precompiled `NaturalIncidence.Endpoint` and `ReadoutWords` -/

theorem inc_plan_cost (x : NaturalIncidence.Endpoint.Input) :
    NaturalIncidence.Endpoint.plan.cost x ≤ NaturalIncidence.Endpoint.work x := by
  have h := NaturalIncidence.Endpoint.plan_cost x
  unfold NaturalIncidence.work Radix.work Radix.bits NaturalIncidence.bound
    NaturalIncidence.radix NaturalIncidence.len at h
  simpa only [NaturalIncidence.Endpoint.keyInput_length, NaturalIncidence.Endpoint.work,
    NaturalIncidence.Endpoint.keyInput, List.length_map, List.length_range] using h

noncomputable def incRegion : VerifiedRegion NaturalIncidence.Endpoint.output :=
  VerifiedRegion.ofBound NaturalIncidence.Endpoint.plan StageWords.EndpointRegion.code
    NaturalIncidence.Endpoint.work inc_plan_cost

noncomputable def packRegion : VerifiedRegion (fun z : (List ℕ × List ℕ) × Tail =>
    ((z.2.1, z.2.2.1, z.1), z.2.2.2)) :=
  verified_moving_action(fun z : (List ℕ × List ℕ) × Tail =>
    ((z.2.1, z.2.2.1, z.1), z.2.2.2))

noncomputable def prepareRegion : VerifiedRegion prepare :=
  ((fillsRegion.thenDo (incRegion.first Tail)).thenDo packRegion).congr (fun _ => rfl)

noncomputable def bodyRegion : VerifiedRegion ReadoutWords.output :=
  VerifiedRegion.ofBound ReadoutWords.plan ReadoutWords.code ReadoutWords.work
    ReadoutWords.work_le

noncomputable def region : VerifiedRegion output := prepareRegion.thenDo bodyRegion

theorem region_cost (x : ReadoutInput) : region.plan.cost x ≤ work x := by
  have hcost : region.plan.cost x =
      fillsFee x + NaturalIncidence.Endpoint.work (splitGraphInput x) + 1 +
        ReadoutWords.work (prepare x) := by
    simp only [region, prepareRegion, VerifiedRegion.thenDo_cost, VerifiedRegion.congr_cost,
      VerifiedRegion.first_cost, fillsRegion, incRegion, bodyRegion, packRegion,
      VerifiedRegion.ofBound_cost, VerifiedRegion.action_cost, fillsOut]
  have hi' : NaturalIncidence.Endpoint.work (splitGraphInput x) =
      NaturalIncidence.Endpoint.work (n x + m x, 2 * m x, []) := rfl
  rw [hcost, hi']
  unfold work prepareWork fillsFee
  omega

end BlockFlow.Word.StageRegion.Impl.Readout
