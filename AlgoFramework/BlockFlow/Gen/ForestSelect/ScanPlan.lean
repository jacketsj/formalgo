import BlockFlow.Gen.ForestSelect.Greedy
import BlockFlow.Gen.ForestRoute.Discovery.Work
import Engine.Library.UnionFind.Work

/-!
# Kruskal scan of an ordered edge list

The chosen edge mask and indexed union-by-size table start
empty. For each ordered edge, join its endpoint classes.
An edge is marked exactly when the join merges two distinct
classes. All scans and allocations are charged. Sorting is
a separate provider, so the scan itself needs only edge
identifiers and integer pointer/size operations.
-/

namespace BlockFlow.Gen.ForestSelect

open Engine Engine.Library BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.ForestRoute.Discovery Finset

variable {n m : ℕ}

/-- The running union table and selected-edge mask. -/
structure ScanState (n m : ℕ) where
  uf : UnionFind.State n
  mask : Vector Bool m

/-- Mathematical selected edge set of a stored mask. -/
def ScanState.selected (s : ScanState n m) : Finset (Fin m) :=
  univ.filter fun e => vectorFn s.mask e = true

/-- Initial state has only singleton classes and no selected edges. -/
def start (n m : ℕ) : ScanState n m :=
  ⟨UnionFind.start n, Vector.replicate m false⟩

/-- Record the result of an endpoint join, marking the edge if
and only if the join merged distinct classes. -/
def ScanState.finishJoin (s : ScanState n m) (e : Fin m) (o : UnionFind.JoinResult n) :
    ScanState n m :=
  ⟨o.state, if o.merged then s.mask.set e.val true else s.mask⟩

/-- The mathematical transition on the actual stored tables. -/
def step (x : Euler.Input n m) (s : ScanState n m) (e : Fin m) : ScanState n m :=
  s.finishJoin e (s.uf.join (x.graph.src e) (x.graph.dst e))

/-- Charge the input edge visit and endpoint reads, two
parent walks, the root update, selected mask test/write and
new state record. -/
def stepPlan (x : Euler.Input n m) (k : ℕ) (s : ScanState n m) (e : Fin m) :
    Charged (ScanState n m) :=
  (Charged.pay 3 (x.graph.src e, x.graph.dst e)).thenDo fun ends =>
    (UnionFind.joinPlan s.uf k ends.1 ends.2).thenDo fun o =>
      Charged.pay 3 (s.finishJoin e o)

/-- The charged scan transition is the actual union-by-size step. -/
-- Sketch: The certified logarithmic read count gives the exact join.
theorem stepPlan_value (x : Euler.Input n m) (s : ScanState n m) (e : Fin m) :
    (stepPlan x (UnionFind.findLimit n) s e).value = step x s e := by
  simp [stepPlan, step, UnionFind.joinPlan_value]

/-- Each scan transition costs two logarithmic walks and
a constant number of storage events. -/
-- Sketch: Substitute the join plan's exact cost.
@[simp] theorem stepPlan_cost (x : Euler.Input n m) (k : ℕ) (s : ScanState n m)
    (e : Fin m) : (stepPlan x k s e).cost = 6 * k + 18 := by
  simp [stepPlan]
  omega

/-- One charged scan over the supplied ordered edge list. -/
def scanFold (x : Euler.Input n m) (k : ℕ) :
    List (Fin m) → ScanState n m → Charged (ScanState n m)
  | [], s => Charged.free s
  | e :: es, s => (stepPlan x k s e).thenDo (scanFold x k es)

/-- The actual scan charge counts every supplied edge. -/
-- Sketch: Sum the per-edge join charge over the recursion.
theorem scanFold_cost (x : Euler.Input n m) (k : ℕ) (es : List (Fin m)) (s : ScanState n m) :
    (scanFold x k es s).cost = (6 * k + 18) * es.length := by
  induction es generalizing s with
  | nil => simp [scanFold]
  | cons e es ih => simp [scanFold, ih, Nat.mul_succ, Nat.add_comm]

/-- Prepare the initial singleton table and zero selected mask. -/
def startPlan (n m : ℕ) : Charged (ScanState n m) :=
  (UnionFind.startPlan n).thenDo fun uf =>
    (Charged.pay m (Vector.replicate m false)).thenDo fun mask =>
      Charged.pay 1 ⟨uf, mask⟩

/-- The charged initialization computes the singleton state. -/
-- Sketch: Substitute the charged table and mask allocations.
@[simp] theorem startPlan_value (n m : ℕ) : (startPlan n m).value = start n m := rfl

/-- The preparation has linear storage allocation cost. -/
-- Sketch: Add the two union table allocations and the edge mask.
@[simp] theorem startPlan_cost (n m : ℕ) :
    (startPlan n m).cost = 2 * n + m + 2 := by
  simp [startPlan]
  omega

/-- Execute Kruskal on the supplied ordered edge list and return
the original endpoint vectors with the selected forest mask. -/
def selectPlan (x : Euler.Input n m) (es : List (Fin m)) : Charged (Euler.Input n m) :=
  (UnionFind.limitPlan n).thenDo fun k =>
    (startPlan n m).thenDo fun initial =>
      (scanFold x k es initial).thenDo fun s =>
        Charged.pay 1 { x with enabled := s.mask }

/-- The scan work is linear in table size plus logarithmic per
supplied edge. Sorting fees are external to this scan. -/
def scanBudget (n m l : ℕ) : ℕ :=
  3 * UnionFind.findLimit n + 2 * n + m + 3 + (6 * UnionFind.findLimit n + 18) * l

/-- The actual ordered scan satisfies its size-explicit budget. -/
-- Sketch: Compose the limit computation, allocations, fold and
-- final mask record construction.
theorem selectPlan_cost (x : Euler.Input n m) (es : List (Fin m)) :
    (selectPlan x es).cost ≤ scanBudget n m es.length := by
  have h := UnionFind.limitPlan_cost n
  simp only [selectPlan, Charged.thenDo_cost, UnionFind.limitPlan_value, startPlan_cost,
    scanFold_cost, Charged.pay_cost, scanBudget]
  omega

/-- Selected mask membership is exactly its stored true entry. -/
-- Sketch: Unfold the finite filter.
@[simp] theorem ScanState.mem_selected (s : ScanState n m) (e : Fin m) :
    e ∈ s.selected ↔ vectorFn s.mask e = true := by
  simp [ScanState.selected]

/-- The initial selected set is empty. -/
-- Sketch: All mask entries are false.
@[simp] theorem start_selected (n m : ℕ) : (start n m).selected = ∅ := by
  ext e
  simp [start, vectorFn]

/-- The selected set of a join is unchanged on a skip and
gains exactly the current edge on a merge. -/
-- Sketch: In the merge case the selected mask gets one true
-- write; every other entry is unchanged.
theorem ScanState.finishJoin_selected (s : ScanState n m) (e : Fin m)
    (o : UnionFind.JoinResult n) :
    (s.finishJoin e o).selected = if o.merged then insert e s.selected else s.selected := by
  cases hm : o.merged
  · ext f
    simp [ScanState.finishJoin, hm]
  · ext f
    by_cases hf : f = e
    · subst f
      simp [ScanState.finishJoin, hm, vectorFn]
    · simp [ScanState.finishJoin, hm, vectorFn, Fin.val_inj, hf, Ne.symm hf]

/-- Kruskal returns the same graph endpoints. -/
-- Sketch: Only the mask field of the input is replaced.
theorem selectPlan_graph (x : Euler.Input n m) (es : List (Fin m)) :
    storedGraph (selectPlan x es).value = storedGraph x := rfl

/-- The result's enabled edge set is the final selected mask. -/
-- Sketch: The output record keeps exactly the selected bits.
theorem selectPlan_selected (x : Euler.Input n m) (es : List (Fin m)) :
    enabledSet (selectPlan x es).value =
      (scanFold x (UnionFind.findLimit n) es (start n m)).value.selected := by
  ext e
  simp [selectPlan, Euler.Input.use, vectorFn]

end BlockFlow.Gen.ForestSelect
