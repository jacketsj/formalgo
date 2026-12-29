import BlockFlow.Impl.Finite.StageWords.Controller.Static
import BlockFlow.Impl.Finite.StageWords.BoundaryCorrect
import BlockFlow.Impl.BuildWords.BuilderFrameRep
import Engine.FixedGridCanonical

/-! Exact stored threshold reduction from the public raw graph.
The shared capacity total and exact grid denominator determine
the auxiliary bounds and shifted vertex numerators. -/

namespace BlockFlow.Impl.Finite.Outer.StageWords.Static
open Engine Engine.Library Engine.FixedGrid BlockFlow.Gen.BinaryRounding
open BlockFlow.MaxFlow
open BlockFlow.Impl.BuildWords.BuilderFrame (range_map_ofFn)

variable (P : BlockFlow.MaxFlow.Input)

def sourceInput (ell S μ F : ℕ) : Input := (Check.graph P,ell,S,μ,P.capSum,F)

@[simp] theorem source_n (ell S μ F : ℕ) : n (sourceInput P ell S μ F)=P.n := rfl
@[simp] theorem source_oldM (ell S μ F : ℕ) : oldM (sourceInput P ell S μ F)=P.m := by
  simp [oldM,sourceInput,Check.graph]
@[simp] theorem source_m (ell S μ F : ℕ) : m (sourceInput P ell S μ F)=P.redEdges := by
  unfold m
  rw [source_n,source_oldM]
  unfold BlockFlow.MaxFlow.Input.redEdges
  omega

@[simp] theorem source_oldEdge (ell S μ F : ℕ) (e : Fin P.m) :
    oldEdge (sourceInput P ell S μ F) e.val=((P.G.tail e).val,(P.G.head e).val,P.cap e) := by
  simp [oldEdge,sourceInput,Check.graph,Coordinates.read,e.isLt]

-- Sketch: Split the ordered edge enumeration into original
-- records and the two stars and bypass records.
theorem source_endpoints (ell S μ F : ℕ) (e : Fin P.redEdges) :
    endpoints (sourceInput P ell S μ F) e.val=((P.redGraph.tail e).val,(P.redGraph.head e).val) := by
  have he : P.redEdges=P.m+(2*P.n+2) := rfl
  refine Fin.addCases ?_ ?_ e
  · intro j
    unfold endpoints
    rw [source_oldM,Fin.val_castAdd,if_pos j.isLt,source_oldEdge]
    simp [BlockFlow.MaxFlow.Input.redGraph]
  · intro k
    unfold endpoints
    rw [source_oldM,if_neg (by simp : ¬(Fin.natAdd P.m k).val < P.m)]
    simp only [Fin.val_natAdd,Nat.add_sub_cancel_left,BlockFlow.MaxFlow.Input.redGraph,
      Fin.addCases_right,auxEndpoints,source_n,sourceInput,s,t,n,Check.graph,
      BlockFlow.MaxFlow.Input.auxTail,BlockFlow.MaxFlow.Input.auxHead]
    split_ifs <;> rfl

-- Sketch: The two input graph projections are already represented
-- by the source grid. Every generated raw endpoint is its
-- corresponding original-numbered reduced incidence.
theorem source_edges (b : P.Setup) (F S : ℕ) (hb : BlockFlow.MaxFlow.Input.Setup.Rep P F b) :
    (n (sourceInput P b.ell S b.data.denom F),m (sourceInput P b.ell S b.data.denom F),
      edges (sourceInput P b.ell S b.data.denom F))=ArcRowsWords.sourceInput b.data.graph := by
  rw [source_n,source_m]
  unfold edges
  rw [source_m]
  change (P.n,P.redEdges,_)=(P.n,P.redEdges,List.ofFn
    (fun e : Fin P.redEdges => (b.data.graph.source[e.val].val,b.data.graph.target[e.val].val)))
  congr 2
  apply range_map_ofFn
  intro e
  rw [source_endpoints]
  have ht := congrFun (congrArg BlockFlow.Digraph.tail hb.grid.graph) e
  have hh := congrFun (congrArg BlockFlow.Digraph.head hb.grid.graph) e
  change b.data.graph.source[e.val]=_ at ht
  change b.data.graph.target[e.val]=_ at hh
  rw [ht,hh]

-- Sketch: Compare the two terminal tests, and encode the exact
-- integral numerator at the common positive source denominator.
theorem source_demand (b : P.Setup) (F S : ℕ) (hb : BlockFlow.MaxFlow.Input.Setup.Rep P F b) :
    demand (sourceInput P b.ell S b.data.denom F)=
      List.ofFn (fun v : Fin P.n => integerParts b.data.demand[v.val]) := by
  unfold demand
  rw [source_n]
  apply range_map_ofFn
  intro v
  have h := congrFun hb.grid.demand v
  change b.data.demand[v.val]=_ at h
  rw [h,←show (b.data.denom:ℤ)=(2:ℤ)^(100*b.ell) by exact_mod_cast hb.grid.denom]
  unfold demandEntry BlockFlow.MaxFlow.Input.demandInt
  change (if v.val=P.t.val then (b.data.denom*F,0)
    else if v.val=P.s.val then (0,b.data.denom*F) else (0,0))=_
  have hp (a : ℕ) : integerParts (a:ℤ)=(a,0) := by
    simpa [integer] using (canonical_integerParts (a,0) (Or.inr rfl))
  have hn (a : ℕ) : integerParts (-(a:ℤ))=(0,a) := by
    simpa [integer] using (canonical_integerParts (0,a) (Or.inl rfl))
  by_cases ht : v=P.t
  · subst v
    simp only [eq_self,if_true,←Nat.cast_mul,hp]
  · have ht' : v.val≠P.t.val := fun h => ht (Fin.ext h)
    rw [if_neg ht',if_neg ht]
    by_cases hs : v=P.s
    · subst v; rw [if_pos rfl,if_pos rfl,mul_neg,←Nat.cast_mul,hn]
    · have hs' : v.val≠P.s.val := fun h => hs (Fin.ext h)
      simp [hs,hs',integerParts]

-- Sketch: Source static bounds are the original capacity
-- array followed by one common auxiliary capacity.
theorem source_upper (b : P.Setup) (F S : ℕ) (hb : BlockFlow.MaxFlow.Input.Setup.Rep P F b) :
    upper (sourceInput P b.ell S b.data.denom F)=
      List.ofFn (fun e : Fin P.redEdges => integerParts b.data.upper[e.val]) := by
  unfold upper
  rw [source_m]
  apply range_map_ofFn
  intro e
  have h := congrFun hb.grid.upper e
  change b.data.upper[e.val]=_ at h
  rw [h]
  refine Fin.addCases ?_ ?_ e
  · intro j
    unfold upperEntry
    rw [source_oldM,Fin.val_castAdd,if_pos j.isLt,source_oldEdge]
    simp only [BlockFlow.MaxFlow.Input.redHi,Fin.addCases_left]
    symm
    simpa [integer] using (canonical_integerParts (P.cap j,0) (Or.inr rfl))
  · intro k
    unfold upperEntry
    rw [source_oldM,if_neg (by simp : ¬(Fin.natAdd P.m k).val < P.m)]
    simp only [BlockFlow.MaxFlow.Input.redHi,Fin.addCases_right]
    change (P.Ubig F,0)=integerParts (P.Ubig F:ℤ)
    symm
    simpa [integer] using (canonical_integerParts (P.Ubig F,0) (Or.inr rfl))

-- Sketch: All lower numerators are zero in the reduced instance.
theorem source_lower (b : P.Setup) (F S : ℕ) (hb : BlockFlow.MaxFlow.Input.Setup.Rep P F b) :
    lower (sourceInput P b.ell S b.data.denom F)=
      List.ofFn (fun e : Fin P.redEdges => integerParts b.data.lower[e.val]) := by
  apply List.ext_getElem
  · simp only [lower,List.length_replicate,source_m,List.length_ofFn]
  · intro i hi hj
    let e : Fin P.redEdges := ⟨i,by simpa only [List.length_ofFn] using hj⟩
    have h := congrFun hb.grid.lower e
    change b.data.lower[e.val]=0 at h
    simp only [lower,List.getElem_replicate,List.getElem_ofFn]
    change (0,0)=integerParts b.data.lower[e.val]
    simp [h,integerParts]

-- Sketch: Original edges carry zero objective cost and every
-- appended auxiliary record carries one.
theorem source_cost (b : P.Setup) (F S : ℕ) (hb : BlockFlow.MaxFlow.Input.Setup.Rep P F b) :
    cost (sourceInput P b.ell S b.data.denom F)=
      List.ofFn (fun e : Fin P.redEdges => integerParts b.data.cost[e.val]) := by
  unfold cost
  rw [source_m]
  apply range_map_ofFn
  intro e
  have h := congrFun hb.grid.cost e
  change b.data.cost[e.val]=_ at h
  rw [h]
  refine Fin.addCases ?_ ?_ e
  · intro j
    simp [costEntry,BlockFlow.MaxFlow.Input.redCostInt,integerParts,j.isLt]
  · intro j
    simp [costEntry,BlockFlow.MaxFlow.Input.redCostInt,integerParts]

/-- The packed static reduction exactly realizes any represented
source setup at the same shared public scales. -/
-- Sketch: Substitute the endpoint, demand, bounds and objective
-- array identities into the identical retained scalar frame.
theorem source_output (b : P.Setup) (F S : ℕ) (hb : BlockFlow.MaxFlow.Input.Setup.Rep P F b) :
    output (sourceInput P b.ell S b.data.denom F)=Boundary.sourceEnv P b.data b.ell S := by
  unfold output Boundary.sourceEnv
  rw [source_edges P b F S hb,source_demand P b F S hb,source_lower P b F S hb,
    source_upper P b F S hb,source_cost P b F S hb,source_oldM]
  rfl

end BlockFlow.Impl.Finite.Outer.StageWords.Static
