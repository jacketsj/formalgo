import Engine.Library.RationalForestRoute
import BlockFlow.Gen.ForestRoute.Words.Correct
import BlockFlow.Impl.Fair.TraceForest
import BlockFlow.Impl.Finite.RationalServiceBound
import BlockFlow.Impl.BuildRat.Measured

/-! Exact correspondence of the guarded physical rational route.
The original scalar postorder invariant bounds the absolute residual
mass on a common denominator. Each guarded sum is therefore covered
by the stated cap, and the original child sign is encoded exactly. -/
namespace BlockFlow.Impl.Fair.ForestWords.Route
open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute
open BlockFlow.Impl.Fair
open BlockFlow.Impl.Finite.RationalService (width_fits)
open Engine.Library.RationalForestRoute

variable {n m D d w C : Nat} (x : Euler.Input n m) (p : Postorder n m)

def vectorWords {k : Nat} (v : Vector ℚ k) : List Words :=
  List.ofFn (fun i => encode (vectorFn v i))
def accWords (s : ScalarRouteState ℚ n m) : Acc :=
  (1,vectorWords s.residual,vectorWords s.correction)
def sourceInput (b : Fin n → ℚ) (C : Nat) : Input :=
  ((ArcRowsWords.sourceInput x,BlockFlow.Gen.ForestRoute.Words.postorderWords p),C,
    List.ofFn (fun i => encode (b i)))

@[simp] theorem vectorWords_read {k : Nat} (v : Vector ℚ k) (i : Fin k) :
    Coordinates.read (vectorWords v) i.val=encode (vectorFn v i) := by
  simp [vectorWords,Coordinates.read,i.isLt]

theorem vectorWords_set {k : Nat} (v : Vector ℚ k) (i : Fin k) (a : ℚ) :
    (vectorWords v).set i.val (encode a)=vectorWords (v.set i.val a) := by
  apply Coordinates.ext (n := k) (by simp [vectorWords]) (by simp [vectorWords])
  funext j
  have hread (z : Vector ℚ k) : Coordinates.vector k (vectorWords z) j =
      encode (vectorFn z j) := vectorWords_read z j
  rw [Coordinates.vector_set (by simp [vectorWords]),hread,hread,vectorFn_set]
  by_cases h : j=i <;> simp [h]

/-- Vary only the immutable order list in the proof of the indexed
traversal; the physical program uses the original entire list. -/
private def env (vs : List Nat) (C : Nat) : Env :=
  ((ArcRowsWords.sourceInput x,(BlockFlow.Gen.ForestRoute.Words.postorderWords p).1,vs),C)
private def vertexStep (C : Nat) (a : Acc) (v : Nat) : Acc :=
  step (env x p [v] C) a 0

private theorem vertexStep_agrees (vs : List Nat) (a : Acc) (i : Nat) :
    step (env x p vs C) a i=vertexStep x p C a (Coordinates.read vs i) := by
  simp [step,vertexStep,accept,request,childValue,head,edge,arc,parentCode,vertex,env,
    Coordinates.read]

private theorem state_vertex (v : Fin n) (a : Acc) :
    vertex (((env x p [v.val] C,a),0) : State)=v.val := rfl
private theorem state_parent (v : Fin n) (a : Acc) :
    parentCode (((env x p [v.val] C,a),0) : State)=
      BlockFlow.Gen.ForestRoute.Words.parentCode (p.parent v) := by
  unfold parentCode
  rw [state_vertex]
  simp [env,BlockFlow.Gen.ForestRoute.Words.postorderWords,Coordinates.read,v.isLt]

private theorem step_source (v : Fin n) (s : ScalarRouteState ℚ n m)
    (h : Trace.Forest D w s) (hd : GridSize d D) (hcap : 2^(d+w+2) ≤ C) :
    ∃ z, evalRat (scalarRouteStepM x p 0 v s)=some z ∧
      vertexStep x p C (accWords s) v.val=accWords z.value ∧ Trace.Forest D w z.value := by
  let z : State := ((env x p [v.val] C,accWords s),0)
  have hv : vertex z=v.val := state_vertex x p v _
  have hp : parentCode z=BlockFlow.Gen.ForestRoute.Words.parentCode (p.parent v) := state_parent x p v _
  cases ha : p.parent v with
  | none =>
    refine ⟨Charged.pay 2 s,?_,?_,h⟩
    · simp [scalarRouteStepM,ha]
    · change (if parentCode z=0 then accWords s else accept z (Guard.run (request z)))=_
      rw [hp,ha]
      rfl
  | some a =>
    let u := x.graph.head a
    let q := vectorFn s.residual v
    let r := vectorFn s.residual u+q
    let t := if a.2 then -q else q
    let out : ScalarRouteState ℚ n m :=
      ⟨(s.residual.set u.val r).set v.val 0,s.correction.set a.1.val t⟩
    let z' := Charged.pay 12 out
    have heval : evalRat (scalarRouteStepM x p 0 v s)=some z' := by
      unfold scalarRouteStepM
      rw [ha]
      cases hsign : a.2 <;> simp [BuildRat.eval_map,evalRat_bind,evalRat_ask,replyRat,hsign,z',out,t,u,r,q]
    have hforest : Trace.Forest D w out :=
      (Trace.routeStep x p v h hd (W := d+w+1) le_rfl).post z' heval
    refine ⟨z',heval,?_,hforest⟩
    have harc : arc z=ArcRowsWords.code a := by
      unfold arc
      rw [hp,ha]
      simp [BlockFlow.Gen.ForestRoute.Words.parentCode]
    have he : edge z=a.1.val := by rw [edge,harc,ArcRowsWords.code_edge]
    have hhead : head z=u.val := by
      have hh := BlockFlow.Gen.ForestRoute.Words.source_head x a
      unfold Engine.Library.ForestWords.head at hh
      rw [ArcRowsWords.code_edge] at hh
      unfold head
      rw [he,harc]
      exact hh
    have hchild : childValue z=encode q := by
      unfold childValue
      rw [hv]
      exact vectorWords_read _ v
    have hrequest : request z=(C,1,encode (vectorFn s.residual u),encode q) := by
      unfold request
      rw [hhead,hchild]
      change (C,1,Coordinates.read (vectorWords s.residual) u.val,encode q)=_
      rw [vectorWords_read]
    have hw : 2^(d+w+1) ≤ C :=
      (Nat.pow_le_pow_right (by decide) (by omega)).trans hcap
    have hu := Guard.within_of_fits (width_fits ((h.cell u).width hd)) hw
    have hq := Guard.within_of_fits (width_fits ((h.cell v).width hd)) hw
    have hr := Guard.within_of_fits (width_fits (((h.cell u).add (h.cell v)).width hd)) hcap
    have hreply : Guard.run (request z)=(1,encode r,0) := by
      rw [hrequest,Guard.run_exact hu hq]
      · simp [Service.reply,Service.scalar,add_encode,r]
      · simpa [Service.reply,Service.scalar,add_encode,q] using hr
    have hn : parentCode z≠0 := by rw [hp,ha]; simp [BlockFlow.Gen.ForestRoute.Words.parentCode]
    change (if parentCode z=0 then accWords s else accept z (Guard.run (request z)))=_
    rw [if_neg hn,hreply]
    unfold accept
    rw [hhead,hv,he,harc,hchild]
    simp only [ArcRowsWords.code_forward]
    change (min 1 1,((vectorWords s.residual).set u.val (encode r)).set v.val zero,
      (vectorWords s.correction).set a.1.val (if a.2=true then negateWord (encode q) else encode q)) =
      accWords out
    rw [show zero=encode 0 from rfl,vectorWords_set,vectorWords_set,negateWord_encode]
    cases hs : a.2 <;> simp [hs,t,out,accWords,vectorWords_set]

private theorem fold_source (vs : List (Fin n)) (s : ScalarRouteState ℚ n m)
    (h : Trace.Forest D w s) (hd : GridSize d D) (hcap : 2^(d+w+2) ≤ C) :
    ∃ z, evalRat (scalarRouteFoldM x p 0 vs s)=some z ∧
      (vs.map Fin.val).foldl (vertexStep x p C) (accWords s)=accWords z.value ∧ Trace.Forest D w z.value := by
  induction vs generalizing s with
  | nil => exact ⟨Charged.free s,rfl,rfl,h⟩
  | cons v vs ih =>
    obtain ⟨a,ha,he,hpost⟩ := step_source x p v s h hd hcap
    obtain ⟨b,hb,hf,hfinal⟩ := ih a.value hpost
    refine ⟨a.thenDo (fun _ => b),?_,?_,hfinal⟩
    · simp [scalarRouteFoldM,BuildRat.eval_map,ha,hb]
    · simp only [List.map_cons,List.foldl_cons,he,hf,Charged.thenDo_value]

private theorem read_range (vs : List Nat) :
    (List.range vs.length).map (Coordinates.read vs)=vs := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [Coordinates.read,List.getElem?_eq_getElem hj]

private theorem scan_source (b : Fin n → ℚ) (s : ScalarRouteState ℚ n m)
    (hs : s=⟨Vector.ofFn b,Vector.replicate m 0⟩) :
    scan (startFrame (sourceInput x p b C))=
      (p.vertices.map Fin.val).foldl (vertexStep x p C) (accWords s) := by
  have hinit : startFrame (sourceInput x p b C)=
      (env x p (p.vertices.map Fin.val) C,accWords s) := by
    rw [hs]
    unfold startFrame sourceInput env accWords vectorWords
    simp [BlockFlow.Gen.ForestRoute.Words.postorderWords,vectorFn,List.ofFn_const,
      ArcRowsWords.sourceInput,NaturalIncidence.Endpoint.finiteInput,show zero=encode 0 from rfl]
  rw [hinit]
  unfold scan count
  change (List.range (p.vertices.map Fin.val).length).foldl
      (fun a i => step (env x p (p.vertices.map Fin.val) C) a i) (accWords s)=_
  simp only [vertexStep_agrees]
  rw [← List.foldl_map,read_range]

/-- Exact complete physical route given the actual initial residual
mass and the common grid width. The source postorder may contain
coincident parent and child, so the intermediate sum is funded by
one further magnitude bit. -/
theorem output_source_mass (b : Fin n → ℚ)
    (h : Grid.VectorOn D (Vector.ofFn b)) (hm : Trace.mass (Vector.ofFn b) ≤ (2:ℚ)^w)
    (hd : GridSize d D) (hcap : 2^(d+w+2) ≤ C) :
    ∃ z, evalRat (scalarRouteM x p b)=some z ∧
      output (sourceInput x p b C) =
        ((ArcRowsWords.sourceInput x,BlockFlow.Gen.ForestRoute.Words.postorderWords p),1,vectorWords z.value) ∧
      Trace.Cells D w (Method.readVector z.value) := by
  let s : ScalarRouteState ℚ n m := ⟨Vector.ofFn b,Vector.replicate m 0⟩
  have hz : Trace.Cells D w (Method.readVector s.correction) := by
    intro i
    simpa [s,Method.readVector] using (GridValue.zero (w := w) (D := D))
  have hstate : Trace.Forest D w s := ⟨h,hm,hz⟩
  obtain ⟨a,ha,he,hpost⟩ := fold_source x p p.vertices s hstate hd hcap
  let z := (vectorPlan (fun v => Charged.pay 1 (b v)) 0).thenDo fun _ =>
    (Charged.pay m (Vector.replicate m 0)).thenDo fun _ => a.map ScalarRouteState.correction
  refine ⟨z,?_,?_,hpost.corr⟩
  · simp only [scalarRouteM,evalRat_bind,evalRat_ask,replyRat,Option.bind_some,vectorPlan_value,Charged.pay_value]
    change Option.bind (evalRat (scalarRouteFoldM x p 0 p.vertices s)) _=_
    rw [ha]
    rfl
  · unfold output
    rw [scan_source x p b s rfl,he]
    rfl

/-- Uniform input cell magnitudes and the actual vertex count imply
the required mass bound. The output retains the original denominator. -/
theorem output_source (b : Fin n → ℚ) {l : Nat}
    (h : Trace.Cells D w b) (hd : GridSize d D) (hn : n ≤ 2^l) (hcap : 2^(d+(l+w)+2) ≤ C) :
    ∃ z, evalRat (scalarRouteM x p b)=some z ∧
      output (sourceInput x p b C) =
        ((ArcRowsWords.sourceInput x,BlockFlow.Gen.ForestRoute.Words.postorderWords p),1,vectorWords z.value) ∧
      Trace.Cells D (l+w) (Method.readVector z.value) := by
  have hgrid : Grid.VectorOn D (Vector.ofFn b) := by
    intro i
    simpa [Method.readVector] using (h i).grid
  have hm : Trace.mass (Vector.ofFn b) ≤ (2:ℚ)^(l+w) := by
    calc
      _  ≤  ∑ _ : Fin n, (2 : ℚ)^w := by
        apply Finset.sum_le_sum
        intro i _
        simpa [vectorFn] using (h i).mag
      _ = n * (2 : ℚ)^w := by simp
      _  ≤  _ := by
        rw [pow_add]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
  exact output_source_mass x p b hgrid hm hd hcap

end BlockFlow.Impl.Fair.ForestWords.Route
