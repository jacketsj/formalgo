import BlockFlow.Impl.Fair.RoutingBoundary
import BlockFlow.Impl.Fair.WeightTime

/-! # Physical layout of a directed call on an extended sparse family

The input contains the graph, box, capacities, demand and scalar
parameter. The three sparse views have only indices and offsets.
-/

namespace BlockFlow.Impl.Fair.RoutingWords
open Engine Engine.Library Engine.RationalWords BlockFlow.Gen BlockFlow.Spec WeightLoop
open CMGPrep.EndpointCells

variable {n m L : ℕ}

structure Data (n m L : ℕ) where
  graph : Digraph n m
  rows : RowData n m (L+1)
  box : BoxData ℚ m
  demand : Fin n → ℚ
  base : Fin m → ℚ
  eta : ℚ
  D : ℕ
  w : ℕ
  W : ℕ

namespace Data
variable (j : Data n m L)

def vs := UpdateWords.members j.rows
def es := addresses j.rows
def values := capacities j.box j.base
def inverse := InverseWords.value j.demand j.values j.vs j.es
def job : Job n m (L+1) :=
  ⟨j.graph,j.rows,j.rows.members,j.box,j.demand,j.inverse,j.eta/36,j.D,j.w,j.W⟩

def frame (k : Nat) : Frame :=
  (k,List.ofFn (BoxWords.edge j.graph j.box),
    (2^j.W,2^(gridWidth j.D (m * (2 * 2^j.w))),j.D,graphEdges j.graph,[]),
    Solve.segments (PotentialWords.memberships j.rows.members))

def tables : Tables :=
  (List.ofFn (encode ∘ j.demand),Solve.segments j.vs,Solve.segments j.es)

def input (k : Nat) : Input :=
  (encode j.eta,j.frame k,j.tables,List.ofFn (encode ∘ j.base))

-- Sketch: Extraction traverses each edge once per endpoint value.
-- Both passes retain edge order and use the original magnitude cap.
theorem widths_eq (k : Nat) : widths (j.frame k) = WidthWords.input j.box j.W := by
  have h : count (j.frame k) = m := List.length_ofFn
  rw [widths,h]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
  · apply List.ext_getElem
    · simp [WidthWords.input]
    · intro i hi hj
      have hi' : i < m := by simpa using hi
      simp [WidthWords.input,fwd,frame,Coordinates.read,hi',BoxWords.edge]
  · apply List.ext_getElem
    · simp [WidthWords.input]
    · intro i hi hj
      have hi' : i < m := by simpa using hi
      simp [WidthWords.input,back,frame,Coordinates.read,hi',BoxWords.edge]

theorem address_length (i : Fin (L+1)) :
    (j.es i).length = (Buckets.row j.rows.edges i).length := by
  simp [es,addresses]

theorem source_inverse :
    evalRat (inversesM j.rows 0 1 3 j.demand (localCaps j.box j.base L)) =
      some j.inverse :=
  InverseWords.eval_eq j.demand j.values j.es j.rows _ (lookup j.box j.base j.rows)

end Data

end BlockFlow.Impl.Fair.RoutingWords
