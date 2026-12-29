import BlockFlow.Impl.Finite.StageWords.Data
import Engine.FixedGridTrimLowerComplete
import Engine.Tabulate
import MachineKit.VerifiedMoving
import MachineKit.VerifiedRegionWork
import MachineKit.PackedInvariantRegion

/-! Compiled grouped lower-trim `VerifiedRegion` wrapping `Engine.FixedGridTrim.LowerComplete`
(WP2c Phase B). -/

set_option autoImplicit false
set_option synthInstance.maxSize 16384
set_option maxRecDepth 8192

namespace BlockFlow.Word.StageRegion.Impl.Trim

open Engine Engine.FixedGrid Engine.FixedGridTrim MachineKit.Control Formalgo Formalgo.Lib.IR
open BlockFlow.Impl.Finite.Outer.StageWords

abbrev TrimStatic := (ℕ × ℕ) × List ℕ × List ℕ × List ℕ × List ℕ
abbrev TrimInput := TrimStatic × (ℕ × ℕ) × PointWords
abbrev TrimOutput := TrimStatic × ℕ × PointWords

def m (x : TrimInput) : ℕ := x.1.1.1
def J (x : TrimInput) : ℕ := x.1.1.2
def coeff (x : TrimInput) : List ℕ := x.1.2.1
def group (x : TrimInput) : List ℕ := x.1.2.2.1
def sizes (x : TrimInput) : List ℕ := x.1.2.2.2.1
def members (x : TrimInput) : List ℕ := x.1.2.2.2.2
def S (x : TrimInput) : ℕ := x.2.1.1
def nb (x : TrimInput) : ℕ := x.2.1.2
def point (x : TrimInput) : PointWords := x.2.2

def loadRows (x : TrimInput) : List ℕ :=
  (List.range (J x)).map fun j => Coordinates.read (point x).1 (2 * m x + j)
def flowRows (x : TrimInput) : List (ℕ × ℕ) :=
  (List.range (m x)).map fun e => (Coordinates.read (coeff x) e, Coordinates.read (point x).1 e)
def sizeRows (x : TrimInput) : List ℕ :=
  (List.range (J x)).map fun j => Coordinates.read (sizes x) j
def memberRows (x : TrimInput) : List ℕ :=
  (List.range (members x).length).map fun k => Coordinates.read (members x) k
def groupRows (x : TrimInput) : List ℕ :=
  (List.range (m x)).map fun e => Coordinates.read (group x) e
def slackRows (x : TrimInput) : List ℕ :=
  (List.range (m x)).map fun e => Coordinates.read (point x).1 (m x + e)

def lowerInput (x : TrimInput) : LowerComplete.Input :=
  (((S x, nb x, loadRows x, flowRows x, sizeRows x, memberRows x), groupRows x), slackRows x)

def mergePrimal (m J : ℕ) (newFlow oldPrimal : List ℕ) : List ℕ :=
  (List.range (2 * m + J)).map fun i =>
    if i < m then Coordinates.read newFlow i else Coordinates.read oldPrimal i

def output (x : TrimInput) : TrimOutput :=
  let out := LowerComplete.trim (lowerInput x)
  if out.2.1.length = m x then
    (x.1, 1, mergePrimal (m x) (J x) out.2.1 (point x).1, (point x).2)
  else
    (x.1, 0, [], (point x).2)

def work (x : TrimInput) : ℕ :=
  (nb x + 1) * (2 * (members x).length + 13 * J x) +
    20 * m x + 24 * J x + 4 * (members x).length + 100

/-! ### Prepare phase: six linear fills retaining `(TrimStatic, PointWords)` -/

abbrev LoadFrame := TrimInput × List ℕ
abbrev FlowFrame := LoadFrame × List (ℕ × ℕ)
abbrev SizeFrame := FlowFrame × List ℕ
abbrev MemberFrame := SizeFrame × List ℕ
abbrev GroupFrame := MemberFrame × List ℕ

def loadPlan : Algorithm (fun x : TrimInput => (x, loadRows x)) :=
  Algorithm.fillRows J (fun x j => Coordinates.read (point x).1 (2 * m x + j))
def flowPlan : Algorithm (fun z : LoadFrame => (z, flowRows z.1)) :=
  Algorithm.fillRows (fun z : LoadFrame => m z.1)
    (fun z e => (Coordinates.read (coeff z.1) e, Coordinates.read (point z.1).1 e))
def sizePlan : Algorithm (fun z : FlowFrame => (z, sizeRows z.1.1)) :=
  Algorithm.fillRows (fun z : FlowFrame => J z.1.1)
    (fun z j => Coordinates.read (sizes z.1.1) j)
def memberPlan : Algorithm (fun z : SizeFrame => (z, memberRows z.1.1.1)) :=
  Algorithm.fillRows (fun z : SizeFrame => (members z.1.1.1).length)
    (fun z k => Coordinates.read (members z.1.1.1) k)
def groupPlan : Algorithm (fun z : MemberFrame => (z, groupRows z.1.1.1.1)) :=
  Algorithm.fillRows (fun z : MemberFrame => m z.1.1.1.1)
    (fun z e => Coordinates.read (group z.1.1.1.1) e)
def slackPlan : Algorithm (fun z : GroupFrame => (z, slackRows z.1.1.1.1.1)) :=
  Algorithm.fillRows (fun z : GroupFrame => m z.1.1.1.1.1)
    (fun z e => Coordinates.read (point z.1.1.1.1.1).1 (m z.1.1.1.1.1 + e))

def prepareOut (x : TrimInput) : LowerComplete.Input × TrimStatic × PointWords :=
  (lowerInput x, x.1, x.2.2)

def preparePlan : Algorithm prepareOut :=
  (((((loadPlan.thenDo flowPlan).thenDo sizePlan).thenDo memberPlan).thenDo groupPlan).thenDo
    slackPlan).map fun z : GroupFrame × List ℕ =>
      let x := z.1.1.1.1.1.1
      ((((S x, nb x, z.1.1.1.1.1.2, z.1.1.1.1.2, z.1.1.1.2, z.1.1.2), z.1.2), z.2),
        x.1, x.2.2)

def prepareFee (x : TrimInput) : ℕ :=
  9 * m x + 6 * J x + 3 * (members x).length + 25

theorem prepare_cost (x : TrimInput) : preparePlan.cost x ≤ prepareFee x := by
  change ((J x + 1) + (2 * J x + 3)) + ((m x + 1) + (2 * m x + 3)) +
    ((J x + 1) + (2 * J x + 3)) + (((members x).length + 1) + (2 * (members x).length + 3)) +
    ((m x + 1) + (2 * m x + 3)) + ((m x + 1) + (2 * m x + 3)) + 1 ≤ _
  unfold prepareFee
  omega

private local instance : Growth prepareFee := by
  unfold prepareFee m J members; infer_instance

set_option maxHeartbeats 8000000 in
-- Compiling the six-pass grouped trim preparation into a mobile region.
set_option synthInstance.maxHeartbeats 2000000 in
noncomputable def prepareCode := compile_moving_region(preparePlan.kernel)

noncomputable def prepareRegion : VerifiedRegion prepareOut :=
  VerifiedRegion.ofBound preparePlan prepareCode prepareFee prepare_cost

/-! ### LowerComplete region (reusing `LowerComplete.plan`) -/

private theorem len_le_metric {α : Type} [Formalgo.Code α ℕ] (xs : List α) :
    xs.length ≤ inputMetric xs :=
  le_inputMetric xs (n := xs.length) (by change xs.length ∈ xs.length :: _; simp)

private theorem lowerComplete_work_le (x : LowerComplete.Input) :
    LowerComplete.work x ≤ 40 * (inputMetric x + 2) ^ 2 := by
  let t := inputMetric x
  have hnb : x.1.1.2.1 ≤ t := by
    have h1 := Growth.MetricPath.le (u := fun y : LowerComplete.Input => y.1.1.2.1) x
    exact (le_inputMetric x.1.1.2.1 (n := x.1.1.2.1)
      (by change x.1.1.2.1 ∈ [x.1.1.2.1]; simp)).trans h1
  have hloads : x.1.1.2.2.1.length ≤ t :=
    (len_le_metric _).trans
      (Growth.MetricPath.le (u := fun y : LowerComplete.Input => y.1.1.2.2.1) x)
  have hflows : x.1.1.2.2.2.1.length ≤ t :=
    (len_le_metric _).trans
      (Growth.MetricPath.le (u := fun y : LowerComplete.Input => y.1.1.2.2.2.1) x)
  have hsizes : x.1.1.2.2.2.2.1.length ≤ t :=
    (len_le_metric _).trans
      (Growth.MetricPath.le (u := fun y : LowerComplete.Input => y.1.1.2.2.2.2.1) x)
  have hmem : x.1.1.2.2.2.2.2.length ≤ t :=
    (len_le_metric _).trans
      (Growth.MetricPath.le (u := fun y : LowerComplete.Input => y.1.1.2.2.2.2.2) x)
  have hsl : x.2.length ≤ t :=
    (len_le_metric _).trans (Growth.MetricPath.le (u := fun y : LowerComplete.Input => y.2) x)
  unfold LowerComplete.work Batch.packedWork
  have h1 : (x.1.1.2.1 + 1) * (2 * x.1.1.2.2.2.2.2.length + 13 * x.1.1.2.2.1.length) ≤
      (t + 1) * (2 * t + 13 * t) := by gcongr
  nlinarith

private local instance : Growth LowerComplete.work :=
  ⟨⟨40, 2, lowerComplete_work_le⟩⟩

noncomputable def lowerTree : InvariantProgram LowerComplete.plan.kernel :=
  packed_invariant_tree(LowerComplete.plan.kernel)

set_option maxHeartbeats 12000000 in
-- Compiling the packed FixedGridTrim.LowerComplete kernel into a reusable mobile region.
set_option synthInstance.maxHeartbeats 3000000 in
noncomputable def lowerCode := compile_invariant_region(lowerTree)

noncomputable def lowerRegion : VerifiedRegion LowerComplete.trim :=
  VerifiedRegion.ofBound LowerComplete.plan lowerCode LowerComplete.work
    LowerComplete.plan_cost_le

/-! ### Finish phase: shape guard and flow-only merge -/

abbrev FinishIn := LowerComplete.Output × TrimStatic × PointWords

def finishValid (z : FinishIn) : Prop := z.1.2.1.length = z.2.1.1.1
instance (z : FinishIn) : Decidable (finishValid z) :=
  inferInstanceAs (Decidable (z.1.2.1.length = z.2.1.1.1))

def finishEntry (z : FinishIn) (i : ℕ) : ℕ :=
  if i < z.2.1.1.1 then Coordinates.read z.1.2.1 i else Coordinates.read z.2.2.1 i

def finishOut (z : FinishIn) : TrimOutput :=
  if finishValid z then
    (z.2.1, 1, mergePrimal z.2.1.1.1 z.2.1.1.2 z.1.2.1 z.2.2.1, z.2.2.2)
  else
    (z.2.1, 0, [], z.2.2.2)

def finishGood : Algorithm (fun z : FinishIn =>
    (z.2.1, 1, mergePrimal z.2.1.1.1 z.2.1.1.2 z.1.2.1 z.2.2.1, z.2.2.2)) :=
  (Algorithm.fillRows (fun z : FinishIn => 2 * z.2.1.1.1 + z.2.1.1.2) finishEntry).map
    fun y => (y.1.2.1, 1, y.2, y.1.2.2.2)

def finishBad : Algorithm (fun z : FinishIn => (z.2.1, 0, ([] : List ℕ), z.2.2.2)) :=
  (Algorithm.appendRowsNat (fun _ : FinishIn => 0) (fun _ => 0)).map
    fun y => (y.1.2.1, 0, y.2, y.1.2.2.2)

def finishPlan : Algorithm finishOut :=
  Algorithm.branch finishValid finishGood finishBad

def finishFee (z : FinishIn) : ℕ := 6 * z.2.1.1.1 + 3 * z.2.1.1.2 + 6

theorem finish_cost (z : FinishIn) : finishPlan.cost z ≤ finishFee z := by
  change 1 + max ((2 * z.2.1.1.1 + z.2.1.1.2 + 1) + (2 * (2 * z.2.1.1.1 + z.2.1.1.2) + 3) + 1)
    (0 + 1 + 1) ≤ _
  unfold finishFee
  omega

private local instance : Growth finishFee := by
  unfold finishFee; infer_instance

set_option maxHeartbeats 8000000 in
-- Compiling the grouped trim finish guard and flow-only merge into a mobile region.
set_option synthInstance.maxHeartbeats 2000000 in
noncomputable def finishCode := compile_moving_region(finishPlan.kernel)

noncomputable def finishRegion : VerifiedRegion finishOut :=
  VerifiedRegion.ofBound finishPlan finishCode finishFee finish_cost

/-! ### Complete grouped trim region -/

noncomputable def region : VerifiedRegion output :=
  ((prepareRegion.thenDo (lowerRegion.first (TrimStatic × PointWords))).thenDo finishRegion).congr
    (fun _ => rfl)

theorem region_cost (x : TrimInput) : region.plan.cost x ≤ work x := by
  have hcost : region.plan.cost x =
      prepareFee x + LowerComplete.work (lowerInput x) +
        finishFee (LowerComplete.trim (lowerInput x), x.1, x.2.2) := by
    simp only [region, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.first_cost, prepareRegion, lowerRegion, finishRegion,
      VerifiedRegion.ofBound_cost, prepareOut]
  rw [hcost]
  have hlw : LowerComplete.work (lowerInput x) =
      (nb x + 1) * (2 * (members x).length + 13 * J x) + 4 * m x + 13 * J x + 23 := by
    unfold LowerComplete.work Batch.packedWork lowerInput loadRows flowRows sizeRows
      memberRows groupRows slackRows
    simp only [List.length_map, List.length_range]
    ring
  rw [hlw]
  unfold prepareFee finishFee work m J
  dsimp only
  omega

end BlockFlow.Word.StageRegion.Impl.Trim
