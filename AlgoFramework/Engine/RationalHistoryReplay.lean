import Engine.RationalReplayUpdateWord
import Engine.RationalReplayOutputBounds
import Engine.IndexedController
import MachineKit.Retain

/-! # Actual flat matching-history replay

The represented history is one fixed-stride row arena and
one occupied-count table, preallocated for the public round
bound. A replay starts from the supplied sign vector and
visits only the committed matching prefix of each earlier
round. Copies of the local degree and current sparse records
are explicitly charged; the immutable history is retained
outside the compiled update. This ensures the full replay
never scans all previous global graph data at an individual
record. -/

namespace Engine.RationalWords.HistoryReplay

open Engine MachineKit.Control

/-- Guard cap, floor grid, local vertices, record stride,
committed rounds, retained degree words, per-round counts,
and fixed-stride matching storage. -/
abbrev Env := Nat × Nat × Nat × Nat × Nat × List Words × List Nat × List ReplayDelta.Edge
abbrev Input := Env × List Nat
abbrev Acc := Nat × List Words
abbrev State := IndexedController.State Env Acc

def cap (p : Env) := p.1
def grid (p : Env) := p.2.1
def n (p : Env) := p.2.2.1
def stride (p : Env) := p.2.2.2.1
def rounds (p : Env) := p.2.2.2.2.1
def degree (p : Env) := p.2.2.2.2.2.1
def counts (p : Env) := p.2.2.2.2.2.2.1
def history (p : Env) := p.2.2.2.2.2.2.2

def sign (s : List Nat) (i : Nat) : Words := if Coordinates.read s i=0 then ((0,1),1) else ((1,0),1)
def initial (x : Input) : Acc := (1,(List.range (n x.1)).map (sign x.2))
def length (p : Env) (j : Nat) := min (stride p) (Coordinates.read (counts p) j)
def atRow (p : Env) (j i : Nat) : ReplayDelta.Edge := Coordinates.read (history p) (stride p*j+i)
def rows (p : Env) (j : Nat) := (List.range (length p j)).map (atRow p j)
def degreeCopy (p : Env) := (List.range (n p)).map (Coordinates.read (degree p))

def request (z : State) : ReplayUpdate.Input :=
  let p := z.1.1
  (cap p,grid p,n p,length p z.2,degreeCopy p,z.1.2.2,rows p z.2)

def step (p : Env) (s : Acc) (j : Nat) : Acc :=
  let y := ReplayUpdate.output (request ((p,s),j))
  (min s.1 y.1,y.2)

def next := IndexedController.next step
abbrev Copies := (State × List Words) × List ReplayDelta.Edge
abbrev Saved := Env × Nat × Nat

def copiesPlan : Algorithm (fun z : State => ((z,degreeCopy z.1.1),rows z.1.1 z.2)) :=
  (((Algorithm.fillRows (fun z : State => n z.1.1) (fun z => Coordinates.read (degree z.1.1))).map
    (fun z => (length z.1.1.1 z.1.2,z))).thenDo
    (Algorithm.fillRows (fun z : Nat × (State × List Words) => z.1) (fun z => atRow z.2.1.1.1 z.2.1.2))).map
      (fun z => (z.1.2,z.2))

def prepare (z : Copies) : ReplayUpdate.Input × Saved :=
  let s := z.1.1
  let p := s.1.1
  ((cap p,grid p,n p,length p s.2,z.1.2,s.1.2.2,z.2),p,s.1.2.1,s.2)

def finish (z : ReplayUpdate.Output × Saved) : State :=
  ((z.2.1,min z.2.2.1 z.1.1,z.1.2),z.2.2.2+1)

def callPlan : Algorithm next :=
  ((copiesPlan.thenDo (ReplayUpdate.plan.first Saved |>.prepare prepare)).map finish).congr (by intro z; rfl)

def updatePrice (p : Env) :=
  let g := Guard.work (cap p,0,zero,zero)
  let f := FloorGuard.work (cap p,grid p,zero)
  stride p*(5*g+29)+2*n p*(g+4)+n p*(f+4)+33

def price (z : State) := 3*n z.1.1+3*stride z.1.1+updatePrice z.1.1+12

-- Sketch: Each step explicitly copies only its n degrees
-- and at most one stride of current matching records. The
-- inner rounded update's per-record charge depends only
-- on the retained public guard and floor widths.
theorem call_cost (z : State) : callPlan.cost z≤price z := by
  let p := z.1.1
  let r := length p z.2
  have hr : r ≤ stride p := min_le_left _ _
  have h := ReplayUpdate.cost_stages (request z)
  change ReplayUpdate.plan.cost (request z) ≤ r*(5*Guard.work (cap p,0,zero,zero)+29)+2*n p*(Guard.work (cap p,0,zero,zero)+4)+28+n p*(FloorGuard.work (cap p,grid p,zero)+4)+5 at h
  have hm := Nat.mul_le_mul_right (5*Guard.work (cap p,0,zero,zero)+29) hr
  change (n p+1+(2*n p+3)+1)+(r+1+(2*r+3))+1+(1+ReplayUpdate.plan.cost (request z))+1≤_
  change _≤3*n p+3*stride p+(stride p*(5*Guard.work (cap p,0,zero,zero)+29)+2*n p*(Guard.work (cap p,0,zero,zero)+4)+n p*(FloorGuard.work (cap p,grid p,zero)+4)+33)+12
  omega

def body : Kernel State State := Kernel.call next price

theorem expansion : Kernel.Expansion body callPlan.kernel 1 where
  run x y k h := by
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨z,j,hz,rfl,hj⟩ := callPlan.correct x
    exact ⟨j,hz,by have := call_cost x; omega⟩

def replayCore : Algorithm (fun z : Env × Acc => (List.range (rounds z.1)).foldl (step z.1) z.2) :=
  IndexedController.plan id rounds step price Prod.snd

def plan : Algorithm (fun x : Input => (List.range (rounds x.1)).foldl (step x.1) (initial x)) :=
  (((Algorithm.fillRows (fun x : Input => n x.1) (fun x => sign x.2)).map (fun z => (z.1.1,1,z.2))).thenDo replayCore)

def output (x : Input) := (List.range (rounds x.1)).foldl (step x.1) (initial x)
def work (x : Input) := 3*n x.1+8+rounds x.1*(3*n x.1+3*stride x.1+updatePrice x.1+14)

-- Sketch: The initial sign fill and each indexed replay
-- have a public fee independent of preceding scalar values.
theorem solves : plan.kernel.Solves (fun x y => y=output x) work := by
  apply plan.correct.bound
  intro x
  change n x.1+1+(2*n x.1+3)+1+(((List.range (rounds x.1)).map (fun _ => 3*n x.1+3*stride x.1+updatePrice x.1+12+2)).sum+3)≤_
  simp only [List.map_const',List.sum_replicate,List.length_range,nsmul_eq_mul,Nat.cast_id]
  unfold work
  rw [show 3*n x.1+3*stride x.1+updatePrice x.1+12+2=3*n x.1+3*stride x.1+updatePrice x.1+14 by omega]
  omega

-- Sketch: Successive guarded updates retain the coordinate
-- array length throughout the actual history prefix.
theorem output_length (x : Input) : (output x).2.length=n x.1 := by
  have aux (s : Acc) (is : List Nat) : (is.foldl (step x.1) s).2.length=s.2.length := by
    induction is generalizing s with
    | nil => rfl
    | cons i is ih => rw [List.foldl_cons,ih]; exact ReplayUpdate.output_length _
  unfold output
  rw [aux]
  simp [initial]

end Engine.RationalWords.HistoryReplay
