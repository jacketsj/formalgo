import Engine.Library.UnionFindWords.Kruskal
import BlockFlow.Gen.ForestRoute.PostorderInvariant
import BlockFlow.Gen.ForestSelect.Components
import BlockFlow.Gen.ForestRoute.Words.Correct

/-! The physical Kruskal scan returns the exact selected mask of the
existing charged scan on each supplied edge order. The source invariant
supplies validity of every successive union, so the physical size cap
never changes a successful source write. -/
namespace BlockFlow.Impl.Fair.ForestWords
open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestSelect
open BlockFlow.Gen.ForestRoute
open Engine.Library.UnionFindWords

variable {n m : Nat} (x : Euler.Input n m)

def maskWords (s : Vector Bool m) : List Nat :=
  List.ofFn (fun e : Fin m => if vectorFn s e then 1 else 0)
def scanWords (s : ScanState n m) : Kruskal.State := (pack s.uf,maskWords s.mask)
def scanInput (es : List (Fin m)) : Kruskal.Input := (ArcRowsWords.sourceInput x,es.map Fin.val)

private theorem mask_set (v : Vector Bool m) (e : Fin m) :
    (maskWords v).set e.val 1=maskWords (v.set e.val true) := by
  apply Coordinates.ext (n := m) (by simp [maskWords]) (by simp [maskWords])
  funext j
  rw [Coordinates.vector_set (by simp [maskWords])]
  have hread (z : Vector Bool m) : Coordinates.vector m (maskWords z) j =
      (if vectorFn z j then 1 else 0) := by
    simp [maskWords,Coordinates.vector,Coordinates.read,j.isLt]
  rw [hread,hread,vectorFn_set]
  by_cases h : j=e <;> simp [h]


private theorem edge_pack (e : Fin m) :
    NaturalIncidence.Endpoint.edge (ArcRowsWords.sourceInput x) e.val=
      ((x.graph.src e).val,(x.graph.dst e).val) := by
  simp [NaturalIncidence.Endpoint.edge,ArcRowsWords.sourceInput,NaturalIncidence.Endpoint.finiteInput,e.isLt]

private def edgeStep (g : Kruskal.Graph) (k : Nat) (s : Kruskal.State) (e : Nat) : Kruskal.State :=
  Kruskal.finish (join (k,g.1,s.1,NaturalIncidence.Endpoint.edge g e),s.2,e)

private theorem edgeStep_pack (s : ScanState n m) (h : UnionFind.Valid s.uf) (e : Fin m) :
    edgeStep (ArcRowsWords.sourceInput x) (UnionFind.findLimit n) (scanWords s) e.val =
      scanWords (step x s e) := by
  unfold edgeStep
  rw [edge_pack]
  change Kruskal.finish (join (UnionFind.findLimit n,n,pack s.uf,(x.graph.src e).val,(x.graph.dst e).val),
    maskWords s.mask,e.val)=_
  rw [join_pack h]
  unfold Kruskal.finish scanWords step ScanState.finishJoin
  dsimp only
  cases hmerge : (s.uf.join (x.graph.src e) (x.graph.dst e)).merged <;>
    simp [mask_set]

private theorem fold_pack (es : List (Fin m)) (s : ScanState n m) (h : UnionFind.Valid s.uf) :
    (es.map Fin.val).foldl (edgeStep (ArcRowsWords.sourceInput x) (UnionFind.findLimit n)) (scanWords s)=
      scanWords (scanFold x (UnionFind.findLimit n) es s).value := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons,List.foldl_cons,edgeStep_pack x s h e,scanFold,Charged.thenDo_value,stepPlan_value]
    exact ih _ (h.join _ _)

private theorem read_range (es : List Nat) :
    (List.range es.length).map (Coordinates.read es)=es := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [Coordinates.read,List.getElem?_eq_getElem hj]

private theorem selected_pack (es : List (Fin m)) :
    Kruskal.selected (scanInput x es)=scanWords (scanFold x (UnionFind.findLimit n) es (start n m)).value := by
  have hs : Kruskal.startState (scanInput x es)=scanWords (start n m) := by
    unfold Kruskal.startState scanWords BlockFlow.Gen.ForestSelect.start Kruskal.n Kruskal.m scanInput
    change (UnionFindWords.start n,List.replicate m 0)=
      (pack (UnionFind.start n),maskWords (Vector.replicate m false))
    rw [start_pack]
    congr 1
    unfold maskWords
    simp [vectorFn,List.ofFn_const]
  unfold Kruskal.selected
  rw [hs]
  change (List.range (es.map Fin.val).length).foldl
    (fun s i => edgeStep (ArcRowsWords.sourceInput x) (UnionFind.findLimit n)
      s (Coordinates.read (es.map Fin.val) i)) (scanWords (start n m))=_
  rw [← List.foldl_map,read_range]
  exact fold_pack x es _ (UnionFind.start_valid n)

/-- Ordered physical scan returns the exact original selected graph
and its enable bits, in the shared oriented-DFS input representation. -/
theorem kruskal_source (es : List (Fin m)) :
    Kruskal.output (scanInput x es) = Words.sourceGraph (selectPlan x es).value := by
  unfold Kruskal.output Words.sourceGraph
  rw [selected_pack]
  unfold selectPlan
  simp only [Charged.thenDo_value,UnionFind.limitPlan_value,startPlan_value,Charged.pay_value]
  rfl

end BlockFlow.Impl.Fair.ForestWords
