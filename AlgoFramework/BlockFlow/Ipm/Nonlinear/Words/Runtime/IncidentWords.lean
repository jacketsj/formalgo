import BlockFlow.Ipm.Nonlinear.Words.Runtime.Incident
import MachineKit.VerifiedWord
import Engine.IterationPlan
import Engine.Segments

/-! # Executable sparse incidence gathering
Immutable metadata, cumulative row ends and one flat payload describe
the selected block's column incidences. Each output is filled by a
private indexed fold over its actual sparse interval. The caller's
static and dynamic arrays and local answer are retained in place. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.IncidentWords
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open MachineKit.Control Formalgo Formalgo.Lib.IR MachineKit.Portable

/-- One (column key, incidence mass) per column, row prefix ends,
and a flat array of fixed-width sparse rows. -/
abbrev Table := List (Nat × Nat) × (List Nat × List Incident.Row)
abbrev Input := Nat × Mutable × List Parts × Table
abbrev RowCall := Input × Nat
abbrev Header := Nat × Nat × Parts

def tableOf (cols : List Incident.Column) : Table :=
  (cols.map (fun c=>(c.1,c.2.1)),Segments.encode (cols.map (fun c=>c.2.2)))

def segment (x : Input) : List Nat × List Incident.Row := x.2.2.2.2

def count (x : Input) : ℕ := x.2.2.2.1.length

def rowLength (x : RowCall) : ℕ :=
  min (Segments.size (segment x.1) x.2) ((segment x.1).2.length-Segments.start (segment x.1) x.2)

def row (x : RowCall) (j : ℕ) : Incident.Row :=
  Storage.read (segment x.1).2 (Segments.start (segment x.1) x.2+j)

def term (x : RowCall) (l : ℕ) : Parts :=
  let r := row x l
  rawMul r.2.2 (sub (Storage.read x.1.2.2.1 r.2.1) (Storage.read x.1.2.1.1.1 r.1))

/-- Accumulate the positive and negative parts of each exact signed
product and normalize once at the end, just as Dot.totals. -/
def accum (s d : Parts) : Parts := (s.1+d.1,s.2+d.2)

def step (x : RowCall) (s : Parts) (l : ℕ) : Parts := accum s (term x l)

def rawDot (x : RowCall) : Parts := (List.range (rowLength x)).foldl (step x) (0,0)

def header (x : RowCall) : Header :=
  let c := Storage.read x.1.2.2.2.1 x.2
  (c.1,c.2,(Storage.read x.1.2.1.1.2.1 c.1).1)

def finish (r : Parts) (h : Header) : PatchBatch.Item :=
  (h.1,h.2.1,FixedGrid.normalize r,h.2.2)

def cell (x : Input) (j : ℕ) : PatchBatch.Item :=
  finish (rawDot (x,j)) (header (x,j))

def output (x : Input) : List PatchBatch.Item :=
  (List.range (count x)).map (cell x)

def dotPlan : Algorithm rawDot :=
  (Algorithm.rangeFoldWith step).prepare (fun x : RowCall => (rowLength x,x,(0,0)))

def cellPlan : Algorithm (fun x : RowCall => cell x.1 x.2) :=
  ((dotPlan.first Header).prepare (fun x => (x,header x))).map (fun y=>finish y.1 y.2)

def retainedPlan : Algorithm (fun x : Input => (x,output x)) :=
  Algorithm.appendEntries count cell cellPlan

def volume (x : Input) : ℕ :=
  ((List.range (count x)).map (fun j=>rowLength (x,j))).sum

def work (x : Input) : ℕ := 2*volume x+13*count x+5

theorem dot_cost (x : RowCall) : dotPlan.cost x=2*rowLength x+5 := by
  change 1+(2*rowLength x+3+1)=_
  omega

theorem cell_cost (x : RowCall) : cellPlan.cost x=2*rowLength x+7 := by
  change 1+dotPlan.cost x+1=_
  rw [dot_cost]
  omega

-- Sketch: one result allocation and one indexed cell per column,
-- plus the actual row intervals visited by the local folds.
theorem retained_cost (x : Input) : retainedPlan.cost x≤work x := by
  change count x+1+(((List.range (count x)).map (fun j=>1+cellPlan.cost (x,j)+1+3)).sum+3)≤_
  simp_rw [cell_cost]
  have he : (fun j : ℕ=>1+(2*rowLength (x,j)+7)+1+3)=
      fun j=>2*rowLength (x,j)+12 := by funext j; omega
  rw [he]
  have hsum (js : List Nat) :
      (js.map (fun j=>2*rowLength (x,j)+12)).sum =
        2*(js.map (fun j=>rowLength (x,j))).sum+12*js.length := by
    induction js with
    | nil => simp
    | cons j js ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
      omega
  rw [hsum,List.length_range]
  unfold work volume
  omega

instance : Growth count := by unfold count; exact Growth.projectedLength _

instance : Growth rowLength := by
  letI : Growth (fun x : RowCall => (segment x.1).2.length) :=
    by unfold segment; exact Growth.projectedLength _
  apply Growth.of_le (g:=fun x : RowCall => (segment x.1).2.length)
  intro x
  exact (Nat.min_le_right _ _).trans (Nat.sub_le _ _)

instance : Growth volume := by
  letI : Growth (fun x : Input × Nat => rowLength (x.1,x.2)) := by
    change Growth rowLength
    infer_instance
  unfold volume
  exact Growth.rangeSum count (fun x j=>rowLength (x,j))

instance : Growth work := by unfold work; infer_instance

-- Sketch: the selected row interval's prefix sum is valid for a
-- represented column. The default/clipping rules therefore do not
-- remove any of its original sparse entries.
theorem rowLength_of (n : ℕ) (z : Mutable) (answer : List Parts)
    (cols : List Incident.Column) {j : ℕ} (hj : j<cols.length) :
    rowLength ((n,z,answer,tableOf cols),j)=cols[j].2.2.length := by
  let rs := cols.map fun c=>c.2.2
  have h : j<rs.length := by simp [rs,hj]
  have hfit := Segments.stop_le_payload h
  rw [Segments.stop_eq_start_add h] at hfit
  change min (Segments.size (Segments.encode rs) j)
    ((Segments.encode rs).2.length-Segments.start (Segments.encode rs) j)=_
  rw [Segments.size_encode h,min_eq_left (by omega : rs[j].length≤_)]
  simp [rs]

theorem row_of (n : ℕ) (z : Mutable) (answer : List Parts)
    (cols : List Incident.Column) {j : ℕ} (hj : j<cols.length)
    {l : ℕ} (hl : l<cols[j].2.2.length) :
    row ((n,z,answer,tableOf cols),j) l=cols[j].2.2[l] := by
  let rs := cols.map fun c=>c.2.2
  have h : j<rs.length := by simp [rs,hj]
  have hl' : l<rs[j].length := by simpa [rs] using hl
  have he := Segments.get_encode h hl'
  rw [Segments.get,Segments.size_encode h,if_pos hl'] at he
  change Storage.read (Segments.encode rs).2 (Segments.start (Segments.encode rs) j+l)=_
  simpa only [Storage.read,Coordinates.read,rs,List.getElem_map] using he

-- Sketch: the signed-part fold is the first projection of the
-- existing Dot.totals accumulator. It never calculates the unused
-- weight summary and has the same final normalization.
private theorem fold_parts (n : ℕ) (rs : List Dot.Row) (acc : Dot.Totals) :
    (rs.foldl (Dot.step n) acc).1=(rs.map Dot.rowDot).foldl accum acc.1 := by
  induction rs generalizing acc with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.foldl_cons,List.map_cons,ih]
    rfl

theorem rawDot_of (n : ℕ) (z : Mutable) (answer : List Parts)
    (cols : List Incident.Column) {j : ℕ} (hj : j<cols.length) :
    FixedGrid.normalize (rawDot ((n,z,answer,tableOf cols),j)) =
      (Incident.item n z answer cols[j]).2.2.1 := by
  let rows := cols[j].2.2
  let termOf := fun u : Incident.Row =>
    rawMul u.2.2 (sub (Storage.read answer u.2.1) (Storage.read z.1.1 u.1))
  have ht : (List.range (rowLength ((n,z,answer,tableOf cols),j))).map
      (term ((n,z,answer,tableOf cols),j))=rows.map termOf := by
    rw [rowLength_of n z answer cols hj]
    apply List.ext_getElem
    · simp [rows]
    · intro l hl hk
      have hl' : l<cols[j].2.2.length := by simpa using hl
      simp only [List.getElem_map,List.getElem_range,term]
      rw [row_of n z answer cols hj hl']
  unfold rawDot step
  rw [← List.foldl_map,ht]
  unfold Incident.item PatchBatch.change Dot.totals Dot.rawTotals
  dsimp only
  rw [fold_parts]
  simp only [List.map_map,Function.comp_def,Dot.rowDot]
  rfl

theorem header_of (n : ℕ) (z : Mutable) (answer : List Parts)
    (cols : List Incident.Column) {j : ℕ} (hj : j<cols.length) :
    header ((n,z,answer,tableOf cols),j)=
      (cols[j].1,cols[j].2.1,(Storage.read z.1.2.1 cols[j].1).1) := by
  unfold header tableOf
  simp [Storage.read,Coordinates.read,List.getElem?_eq_getElem hj]

theorem output_of (n : ℕ) (z : Mutable) (answer : List Parts)
    (cols : List Incident.Column) :
    output (n,z,answer,tableOf cols)=Incident.items n z answer cols := by
  have hc : count (n,z,answer,tableOf cols)=cols.length := by simp [count,tableOf]
  unfold output Incident.items
  rw [hc]
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    have hj : j<cols.length := by simpa using h1
    simp only [List.getElem_map,List.getElem_range,cell,finish]
    rw [rawDot_of n z answer cols hj,header_of n z answer cols hj]
    rfl

-- Sketch: under a represented compact column layout, the traversal
-- visits exactly the original sparse row payload, with no overlap.
theorem volume_of (n : ℕ) (z : Mutable) (answer : List Parts)
    (cols : List Incident.Column) :
    volume (n,z,answer,tableOf cols)=(cols.map (fun c=>c.2.2.length)).sum := by
  have hc : count (n,z,answer,tableOf cols)=cols.length := by simp [count,tableOf]
  unfold volume
  rw [hc]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    have hj : j<cols.length := by simpa using h1
    simp only [List.getElem_map,List.getElem_range]
    exact rowLength_of n z answer cols hj

-- All intermediate data belong to the selected row call or scalar
-- header. The outer fill retains the input once and emits one item
-- per supplied column.
set_option maxHeartbeats 6000000 in
noncomputable def region : VerifiedRegion (fun x : Input => (x,output x)) :=
  verified_bounded(retainedPlan,work,retained_cost)

theorem word : ∃ C : ℕ, (tdWordRAM wordArithmetic).SolvableWithin
    ⟨fun (x : Input) (y : Input × List PatchBatch.Item) => y=(x,output x)⟩
    (fun x => C*total work x) := region.word
#machine_check word

end BlockFlow.Ipm.Nonlinear.Words.Runtime.IncidentWords
