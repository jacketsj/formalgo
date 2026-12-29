import BlockFlow.Impl.Finite.StageWords.Controller.BuilderFrame
import BlockFlow.Impl.Finite.StageWords.Controller.BuilderRowsCorrect
import BlockFlow.Impl.Finite.StageWords.Controller.IncidenceCorrect
import BlockFlow.Impl.Finite.OuterBuilderRecords

/-! Exact complete sparse physical builder frame. All three
normalized scalar arrays, original incidence transpose,
singleton members and identity coordinates are precisely
the actual rational source builder's packed input. -/

namespace BlockFlow.Impl.Finite.Outer.StageWords.Frame
open Engine Engine.Library Engine.RationalWords BlockFlow.Impl BlockFlow.Impl.Settings
open BlockFlow.Impl.BuildWords BlockFlow.Gen.BinaryRounding
open BlockFlow.Impl.Finite.Serialization

variable (P : BlockFlow.MaxFlow.Input)
variable (b : P.Setup) (S a : ℕ) (c : P.FiniteCursor)
    (q : PointData P.n P.redEdges P.redEdges) {L : ℕ}
    (rows : Vector (List (Fin (P.n+P.redEdges))) L)

def familyRows : List (List ℕ) := List.ofFn (fun k : Fin L => (Buckets.row rows k).map Fin.val)
def sourceInput (C : ℕ) : Input :=
  let p := (settingsPlan a (P.familyShape b c L)).value.param
  (BuilderRows.sourceInput P b S c q,(C,p.alpha,encodeFraction p.h),Segments.encode (familyRows P rows))

-- Sketch: Source group members are increasing fibers of the
-- identity map; each fiber consists of its own one index.
theorem source_member (e : Fin P.redEdges) :
    (P.familyInput b S a c q rows).members e=[e] := by
  unfold BlockFlow.MaxFlow.Input.familyInput BlockFlow.MaxFlow.Input.rationalInput
    BlockFlow.MaxFlow.Input.rationalIndexPlan
  rw [Layout.indexPlan_value]
  change Buckets.row (Fibers.rows id) e=_
  rw [Fibers.row_eq]
  let xs := (List.finRange P.redEdges).filter (fun i => decide (id i=e))
  have hm : e∈xs := by simp [xs]
  have hnd : xs.Nodup := (List.nodup_finRange _).filter _
  have he (j : Fin P.redEdges) (hj : j∈xs) : j=e := by simpa [xs] using hj
  change xs=[e]
  cases h : xs with
  | nil => simp [h] at hm
  | cons j js =>
    have hj : j=e := he j (by simp [h])
    subst j
    have hn : e∉js := (List.nodup_cons.mp (h ▸ hnd)).1
    cases ht : js with
    | nil => rfl
    | cons j js' =>
      have hj : j=e := he j (by simp [h,ht])
      subst j
      simp [ht] at hn

private theorem singletonEnds (b : ℕ) (xs : List ℕ) :
    Segments.endsFrom b (xs.map (fun i => [i]))=(List.range xs.length).map (fun i => b+i+1) := by
  induction xs generalizing b with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons,Segments.endsFrom,List.length_cons,List.length_nil,Nat.zero_add]
    rw [ih,List.range_succ_eq_map,List.map_cons,List.map_map]
    congr 2 <;> funext i <;> simp [Function.comp_def] <;> omega

private theorem singletonPayload (xs : List ℕ) : (xs.map (fun i => [i])).flatten=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

-- Sketch: The identity singleton row has one consecutive end
-- offset per actual reduced edge, and its payload is its index.
theorem source_members (C : ℕ) :
    (memberEnds (sourceInput P b S a c q rows C),memberIds (sourceInput P b S a c q rows C))=
      LoadBatch.segments (P.familyInput b S a c q rows) := by
  unfold LoadBatch.segments LoadBatch.keyRows
  have h : List.ofFn (fun j : Fin P.redEdges =>
      ((P.familyInput b S a c q rows).members j).map Fin.val)=
      (List.range P.redEdges).map (fun i => [i]) := by
    apply List.ext_getElem
    · simp only [List.length_ofFn,List.length_map,List.length_range]
    · intro i hi hj
      simp only [List.getElem_ofFn,List.getElem_map,List.getElem_range]
      rw [source_member P b S a c q rows]
      rfl
  rw [h]
  unfold memberEnds memberIds Segments.encode
  change ((List.range P.redEdges).map (fun i => i+1),List.range P.redEdges)=_
  rw [singletonEnds,singletonPayload]
  simp

-- Sketch: Both static layouts are the exact ordered distinct
-- inverse endpoint memberships of the same reduced graph.
theorem source_inc (C : ℕ) :
    inc (sourceInput P b S a c q rows C)=BalanceBatch.segments (P.familyInput b S a c q rows) := by
  let G := storedGraph b.data.graph
  change Incidence.output (NaturalIncidence.Endpoint.finiteInput G.tail G.head)=_
  rw [Incidence.output_source]
  unfold BalanceBatch.segments BalanceBatch.keyRows
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    let v : Fin P.n := ⟨i,by simpa only [List.length_ofFn] using hj⟩
    simp only [List.getElem_ofFn]
    change (Buckets.row (Buckets.transpose (fun e => [G.tail e,G.head e])) v).map Fin.val =
      ((P.familyInput b S a c q rows).inc v).map Fin.val
    unfold BlockFlow.MaxFlow.Input.familyInput BlockFlow.MaxFlow.Input.rationalInput
      BlockFlow.MaxFlow.Input.rationalIndexPlan
    rw [Layout.indexPlan_value]
    rfl

private theorem encode_nat (v : ℕ) : encode (v:ℚ)=((v,0),1) := by
  simp [RationalWords.encode,MachineKit.Signed.domain_encode,MachineKit.Signed.pos,MachineKit.Signed.neg]

-- Sketch: The prepared public h and stored tau are exactly
-- normalized; alpha is already an integral rational word.
theorem source_scalars_raw (C : ℕ) (p : ParameterData) (cs : Incidence.CSR) :
    scalars (BuilderRows.sourceInput P b S c q,(C,p.alpha,encodeFraction p.h),cs)=
      (C,encode (p.alpha:ℚ),encode (fractionRat p.h),encode (fractionRat c.stage.tau)) := by
  unfold scalars
  dsimp only
  rw [BuilderRows.frac_encoded]
  have ht : (BuilderRows.sourceInput P b S c q).2.2.2.1=encodeFraction c.stage.tau := rfl
  rw [ht,BuilderRows.frac_encoded,encode_nat]

theorem source_scalars (C : ℕ) :
    scalars (sourceInput P b S a c q rows C)=
      (C,encode (P.familyInput b S a c q rows).alpha,encode (P.familyInput b S a c q rows).h,
        encode (P.familyInput b S a c q rows).tau) :=
  source_scalars_raw P b S c q C (settingsPlan a (P.familyShape b c L)).value.param
    (Segments.encode (familyRows P rows))

-- Sketch: Reindex the original singleton block inverse;
-- the physical coordinate position equals its block number.
theorem source_coordinates (C : ℕ) :
    coordinates (sourceInput P b S a c q rows C)=
      List.ofFn (fun k : Fin (P.redEdges+(P.redEdges+P.redEdges)) =>
        (l3a_coordOfBlock (P.familyInput b S a c q rows) k).val) := by
  have h := coordOfBlock_id (P.familyInput b S a c q rows) (P.familyInput_blockInv b S a c q rows)
  unfold coordinates
  apply List.ext_getElem
  · simp only [List.length_range,List.length_ofFn]
    change 3*P.redEdges=_
    omega
  · intro i hi hj
    simp only [List.getElem_range,List.getElem_ofFn]
    let k : Fin (P.redEdges+(P.redEdges+P.redEdges)) := ⟨i,by simpa only [List.length_ofFn] using hj⟩
    exact congrArg Fin.val (congrFun h k).symm

/-- Entire actual builder input equals the source packed frame
with its identical cut order and exact normalized coefficients. -/
-- Sketch: Combine static geometry, both source scalar settings,
-- three actual row-array maps and the ordered CSR identities.
theorem source_output (C : ℕ) :
    output (sourceInput P b S a c q rows C)=
      BuilderFrame.pack (P.familyInput b S a c q rows) C := by
  unfold output BuilderFrame.pack
  have hd : dims (sourceInput P b S a c q rows C)=(P.n,P.redEdges,P.redEdges,L,P.redEdges) := by
    unfold dims sourceInput familyRows
    simp only [Segments.encode_count,List.length_ofFn]
    rfl
  rw [hd,source_scalars,source_inc,source_members,source_coordinates]
  have hv := BuilderFrame.range_map_ofFn (fun v : Fin P.n => BuilderRows.vertex_source P b S a c q rows v)
  have he := BuilderFrame.range_map_ofFn (fun e : Fin P.redEdges => BuilderRows.edge_source P b S a c q rows e)
  have hg := BuilderFrame.range_map_ofFn (fun e : Fin P.redEdges => BuilderRows.group_source P b S a c q rows e)
  change (_,_,(_,_,Segments.encode (familyRows P rows),_),_,_,_)=_
  simp only [BuilderRows.vertices,BuilderRows.edges,BuilderRows.groups,
    show Boundary.n (sourceInput P b S a c q rows C).1=P.n by rfl,
    show Boundary.m (sourceInput P b S a c q rows C).1=P.redEdges by rfl,
    show (sourceInput P b S a c q rows C).1=BuilderRows.sourceInput P b S c q by rfl]
  simp only [show Boundary.n (BuilderRows.sourceInput P b S c q)=P.n by rfl,
    show Boundary.m (BuilderRows.sourceInput P b S c q)=P.redEdges by rfl]
  rw [hv,he,hg]
  rfl

end BlockFlow.Impl.Finite.Outer.StageWords.Frame
