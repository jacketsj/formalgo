import BlockFlow.Gen.ForestRoute.Words.Correct
import Engine.Library.ForestWords.Route
import Engine.FixedGridInteger
import BlockFlow.Gen.ForestRoute.Range

/-! Exact primitive common-denominator routing. The physical
state carries signed natural parts, and the public clipping
cap bounds arbitrary raw executions. On represented inputs it
is at least twice the full initial absolute residual mass, so
the source's exact postorder arithmetic never reaches it. -/

namespace BlockFlow.Gen.ForestRoute.Words
open Engine Engine.Library Engine.FixedGrid BlockFlow.Gen.BinaryRounding
open Engine.Library.ForestWords

variable {n m : ℕ}


/-- Parent table, original endpoint words and explicit public
signed-magnitude cap of the routing arithmetic. -/
def routeEnv (x : Euler.Input n m) (p : Postorder n m) (cap : ℕ) : Engine.Library.ForestWords.Route.Env :=
  (ArcRowsWords.sourceInput x,(postorderWords p).1,cap)

def routeInput (x : Euler.Input n m) (p : Postorder n m) (d : Vector ℤ n) (cap : ℕ) : Engine.Library.ForestWords.Route.Input :=
  ((postorderWords p).2,routeEnv x p cap,List.ofFn (fun i : Fin n => integerParts d[i.val]))

private theorem parent_read (p : Postorder n m) (v : Fin n) :
    Coordinates.read (postorderWords p).1 v.val=parentCode (p.parent v) := by
  simp [postorderWords,Coordinates.read,v.isLt]

-- Sketch: Canonical parts have one zero part, so absolute
-- signed magnitude bounds both of their natural entries.
theorem clip_exact (cap : ℕ) (p : Parts) (hc : canonical p) (h : |integer p| ≤ (cap:ℤ)) :
    Engine.Library.ForestWords.Route.clip cap p=p := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  unfold integer at hl hu
  have hp : p.1≤cap := by rcases hc with hh | hh <;> omega
  have hq : p.2≤cap := by rcases hc with hh | hh <;> omega
  exact Prod.ext (Nat.min_eq_left hp) (Nat.min_eq_left hq)

/-- Exact pointwise representation of both mutable arithmetic arrays. -/
structure RouteRep (z : Engine.Library.ForestWords.Route.State) (s : RouteState n m) : Prop where
  residual : IntVectorRep z.1 s.residual
  correction : IntVectorRep z.2 s.correction

-- Sketch: Two residual updates occur at the source parent and
-- child. Their sum may have size at most twice the old absolute
-- mass, so the public cap preserves the canonical sum exactly.
theorem RouteRep.step {z : Engine.Library.ForestWords.Route.State} {s : RouteState n m} (h : RouteRep z s)
    (x : Euler.Input n m) (p : Postorder n m) (v : Fin n) (cap : ℕ) (hb : 2*absMass s.residual≤(cap:ℤ)) :
    RouteRep (Engine.Library.ForestWords.Route.step (routeEnv x p cap) z v.val) (routeStep x p v s) := by
  unfold Engine.Library.ForestWords.Route.step routeEnv routeStep
  rw [parent_read]
  cases ha : p.parent v with
  | none => exact h
  | some a =>
    let u := x.graph.head a
    let q := Coordinates.read z.1 v.val
    let y := FixedGrid.add (Coordinates.read z.1 u.val) q
    have hq := h.residual.entry v
    change integer q=s.residual[v.val] at hq
    have hy : integer y=vectorFn s.residual u+vectorFn s.residual v := by
      rw [integer_add,h.residual.entry u,hq]
      rfl
    have hm : |integer y|≤(cap:ℤ) := by
      rw [hy]
      have h₁ := absMass_entry s.residual u
      have h₂ := absMass_entry s.residual v
      exact (abs_add_le _ _).trans (by omega)
    have hc : canonical y := normalize_canonical _
    have hclip := clip_exact cap y hc hm
    have hh : (if ArcRowsWords.code a%2=0 then
        (NaturalIncidence.Endpoint.edge (ArcRowsWords.sourceInput x) a.1.val).2 else
        (NaturalIncidence.Endpoint.edge (ArcRowsWords.sourceInput x) a.1.val).1)=u.val := by
      have hh := source_head x a
      unfold Engine.Library.ForestWords.head at hh
      rw [ArcRowsWords.code_edge] at hh
      exact hh
    simp only [ha,parentCode,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel,ArcRowsWords.code_edge,hh]
    change RouteRep (((z.1.set u.val (Engine.Library.ForestWords.Route.clip cap y)).set v.val (0,0)),
      z.2.set a.1.val (if ArcRowsWords.code a%2=0 then FixedGrid.negate q else q)) _
    rw [hclip]
    refine ⟨(h.residual.set u y _ hy).set v (0,0) 0 rfl,?_⟩
    apply h.correction.set a.1
    simp only [ArcRowsWords.code_forward]
    cases hb : a.2 <;> simp [hb,integer_negate,hq,vectorFn]

-- Sketch: The source residual-mass invariant is monotone over
-- every postorder visit. Reuse the same cap and exact local
-- representation throughout the actual raw fold.
theorem routeFold_rep (x : Euler.Input n m) (p : Postorder n m) (vs : List (Fin n))
    (z : Engine.Library.ForestWords.Route.State) (s : RouteState n m) (h : RouteRep z s) (cap : ℕ)
    (hb : 2*absMass s.residual≤(cap:ℤ)) :
    RouteRep ((vs.map Fin.val).foldl (Engine.Library.ForestWords.Route.step (routeEnv x p cap)) z)
      (routeFold x p vs s).value := by
  induction vs generalizing z s with
  | nil => exact h
  | cons v vs ih =>
    change RouteRep ((vs.map Fin.val).foldl (Engine.Library.ForestWords.Route.step (routeEnv x p cap))
      (Engine.Library.ForestWords.Route.step (routeEnv x p cap) z v.val)) (routeFold x p vs (routeStep x p v s)).value
    have hm := routeStep_mass x p v s
    exact ih _ _ (h.step x p v cap hb) (by omega)

/-- The physical postorder route agrees with the exact source
for every represented set of parent pointers and vertex order,
given the public absolute residual bound. -/
-- Sketch: The input residual is exactly encoded and the output
-- correction allocation is zero-initialized. Apply fold simulation.
theorem route_output (x : Euler.Input n m) (p : Postorder n m) (d : Vector ℤ n) (cap : ℕ)
    (hb : 2*absMass d≤(cap:ℤ)) :
    IntVectorRep (Engine.Library.ForestWords.Route.output (routeInput x p d cap)) (routePlan x p d).value := by
  let s : RouteState n m := ⟨d,Vector.replicate m 0⟩
  have h : RouteRep (Engine.Library.ForestWords.Route.start (routeInput x p d cap)) s :=
    ⟨IntVectorRep.ofVector d,IntVectorRep.zeros m⟩
  exact (routeFold_rep x p p.vertices _ s h cap hb).correction

end BlockFlow.Gen.ForestRoute.Words
