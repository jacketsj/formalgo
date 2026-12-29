import BlockFlow.MaxFlow.Seed.Result
import BlockFlow.MaxFlow.Locate.Stored

/-!
# Indexed decoding of the reduced seed table

The runtime builds a single array from the machine's output words.
The upper capacities, costs and starting numerators are then views
of the same indexed rows. No scan from the head of a list occurs
inside a vector read.
-/

namespace BlockFlow.MaxFlow.Seed

open Engine Engine.Library

open BlockFlow.Gen.BinaryRounding

/-- One stored cell per emitted row. A missing position has a total fallback. -/
def indexed (r : Result) :=
  let a := r.1.toArray
  fun i : Nat => a[i]?.getD (0, 0, 0, 0, 0)

-- Sketch: The same default row is used after conversion to an array.
theorem indexed_eq (r : Result) (i : Nat) : indexed r i = read r.1 i := by
  simp [indexed, read, List.getD]

variable (P : Input)

/-- Materialize both reduced endpoint arrays with the exit mask initially off. -/
def endpoints (f : Nat → Row) : Euler.Input P.n P.redEdges :=
  ⟨Vector.ofFn fun e => Input.vertex P.s (f e.val).1,
    Vector.ofFn fun e => Input.vertex P.s (f e.val).2.1, Vector.replicate P.redEdges false⟩

def upper (f : Nat → Row) : Vector ℤ P.redEdges :=
  Vector.ofFn fun e => (f e.val).2.2.1

def costs (f : Nat → Row) : Vector ℤ P.redEdges :=
  Vector.ofFn fun e => (f e.val).2.2.2.1

def numerators (f : Nat → Row) : Vector ℤ P.redEdges :=
  Vector.ofFn fun e => (f e.val).2.2.2.2

variable (F : Nat) (hcap : ∀ e, 0 < P.cap e) (r : Result) (hr : Ready P F hcap r)

-- Sketch: Each checked natural endpoint is already in range.
-- The indexed graph therefore agrees with the reduction scatter.
include hr in
theorem endpoints_eq : endpoints P (indexed r) = (P.redStoredPlan P.endpoints).value := by
  have ht : vectorFn (P.redStoredPlan P.endpoints).value.source = P.redGraph.tail :=
    congrArg Digraph.tail (P.redStoredPlan_graph _ P.endpoints_eq)
  have hh : vectorFn (P.redStoredPlan P.endpoints).value.target = P.redGraph.head :=
    congrArg Digraph.head (P.redStoredPlan_graph _ P.endpoints_eq)
  unfold endpoints
  change _ = Euler.Input.mk _ _ (Vector.replicate _ false)
  congr 1
  · apply Vector.ext
    intro i hi
    let e : Fin P.redEdges := ⟨i,hi⟩
    rw [Vector.getElem_ofFn, indexed_eq, (hr.rows e).tail, Input.vertex, dif_pos (Fin.isLt _)]
    exact (congrFun ht e).symm
  · apply Vector.ext
    intro i hi
    let e : Fin P.redEdges := ⟨i,hi⟩
    rw [Vector.getElem_ofFn, indexed_eq, (hr.rows e).head, Input.vertex, dif_pos (Fin.isLt _)]
    exact (congrFun hh e).symm

-- Sketch: Compare natural upper bounds after the common real cast.
include hr in
theorem upper_eq : upper P (indexed r) = (P.upperPlan P.capacities F).value := by
  apply Vector.ext
  intro i hi
  let e : Fin P.redEdges := ⟨i,hi⟩
  have hc := (hr.rows e).cap.trans (P.reduced_upper_int F hcap e)
  rw [upper, Vector.getElem_ofFn, indexed_eq]
  have hv := congrFun (P.upperPlan_value _ P.capacities_eq F) e
  exact (show ((read r.1 i).2.2.1 : ℤ) = P.redHi F e by exact_mod_cast hc).trans hv.symm

-- Sketch: Original rows have cost zero and auxiliary rows cost one.
include hr in
theorem costs_eq : costs P (indexed r) = P.redCostPlan.value := by
  have he (e : Fin P.redEdges) : P.decisionWeight e = (P.redCostInt e : ℝ) := by
    refine Fin.addCases ?_ ?_ e
    · intro i
      simp [Input.redCostInt, Input.decisionWeight, i.isLt.not_ge]
    · intro i
      simp [Input.redCostInt, Input.decisionWeight]
  apply Vector.ext
  intro i hi
  let e : Fin P.redEdges := ⟨i,hi⟩
  have hc := (hr.rows e).cost.trans (he e)
  rw [costs, Vector.getElem_ofFn, indexed_eq]
  exact (show ((read r.1 i).2.2.2.1 : ℤ) = P.redCostInt e by exact_mod_cast hc).trans
    (congrFun P.redCostPlan_value e).symm

-- Sketch: Both materializations have the same doubled mathematical
-- starting value at every index, so their integer entries agree.
include hr in
theorem numerators_eq :
    numerators P (indexed r) = (P.startPlan P.endpoints P.capacities F).value := by
  apply Vector.ext
  intro i hi
  let e : Fin P.redEdges := ⟨i,hi⟩
  have hv := P.startPlan_entry _ _ P.endpoints_eq P.capacities_eq F e
  rw [numerators, Vector.getElem_ofFn, indexed_eq]
  exact_mod_cast (hr.rows e).start.trans hv.symm

end BlockFlow.MaxFlow.Seed
