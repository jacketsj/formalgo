import BlockFlow.Impl.Finite.StageWords.Controller.SeedFlow
import BlockFlow.Impl.Finite.StageWords.Controller.StaticCorrect
import BlockFlow.Gen.ForestRoute.Words.ResidualCorrect

/-! Exact seed construction from the original packed graph.
The primitive signed residual represents the actual source
residual. The remaining operations encode the source
two stars and bypass and the actual doubled objective. -/

namespace BlockFlow.Impl.Finite.Outer.StageWords.SeedFlow
open Engine Engine.Library Engine.FixedGrid BlockFlow.Gen.BinaryRounding
open BlockFlow.MaxFlow BlockFlow.Gen.ForestRoute
open BlockFlow.Impl.BuildWords.BuilderFrame (range_map_ofFn)

variable (P : BlockFlow.MaxFlow.Input)

def sourceInput (F : ℕ) : Input := (Check.graph P,F)

@[simp] theorem source_n (F : ℕ) : n (sourceInput P F)=P.n := rfl
@[simp] theorem source_oldM (F : ℕ) : oldM (sourceInput P F)=P.m := by simp [oldM,sourceInput,Check.graph]
@[simp] theorem source_m (F : ℕ) : m (sourceInput P F)=P.redEdges := by
  unfold m
  rw [source_n,source_oldM]
  unfold BlockFlow.MaxFlow.Input.redEdges
  omega

private theorem edge_source (F : ℕ) (e : Fin P.m) :
    edge (sourceInput P F) e.val=((P.G.tail e).val,(P.G.head e).val,P.cap e) := by
  simp [edge,sourceInput,Check.graph,Coordinates.read,e.isLt]

private theorem intParts_nat (a : ℕ) : integerParts (a:ℤ)=(a,0) := by
  simpa [integer] using (canonical_integerParts (a,0) (Or.inr rfl))

/-- The two actual input fills and zero initialization give the
original common-denominator signed residual input. -/
-- Sketch: Stored graph and capacity representations agree
-- at each original edge, and all vertex demands start at zero.
theorem source_residualInput (orig : Euler.Input P.n P.m) (ho : storedGraph orig=P.G)
    (cap : Vector ℕ P.m) (hc : vectorFn cap=P.cap) (F : ℕ) :
    residualInput (sourceInput P F)=
      Words.residualInput orig (cap.map Int.ofNat) (Vector.replicate P.n 0) := by
  unfold residualInput Words.residualInput Words.residualEnv
  rw [source_n,source_oldM]
  have he : origEdges (sourceInput P F)=List.ofFn
      (fun e : Fin P.m => ((orig.source[e.val]).val,(orig.target[e.val]).val)) := by
    unfold origEdges
    rw [source_oldM]
    apply range_map_ofFn
    intro e
    rw [edge_source]
    have ht := congrFun (congrArg BlockFlow.Digraph.tail ho) e
    have hh := congrFun (congrArg BlockFlow.Digraph.head ho) e
    change orig.source[e.val]=_ at ht
    change orig.target[e.val]=_ at hh
    rw [ht,hh]
  have hcap : caps (sourceInput P F)=List.ofFn (fun e : Fin P.m => integerParts (cap.map Int.ofNat)[e.val]) := by
    unfold caps
    rw [source_oldM]
    apply range_map_ofFn
    intro e
    rw [edge_source]
    simp only [Vector.getElem_map,intParts_nat]
    rw [←congrFun hc e]
    rfl
  rw [he,hcap]
  congr 2
  apply List.ext_getElem
  · simp
  · intros; simp [integerParts]

/-- The actual physical signed residual represents the integer
source doubled starting residual. -/
-- Sketch: Apply the existing complete endpoint scatter theorem.
theorem source_residual (orig : Euler.Input P.n P.m) (ho : storedGraph orig=P.G)
    (cap : Vector ℕ P.m) (hc : vectorFn cap=P.cap) (F : ℕ) :
    IntVectorRep (residual (sourceInput P F)) (P.initialResidual orig cap).value := by
  unfold residual
  rw [source_residualInput P orig ho cap hc]
  exact Words.residual_output orig (cap.map Int.ofNat) (Vector.replicate P.n 0)

variable {P}
private theorem toNat_positive (p : Parts) : (Seed.positive p:ℤ)=max (integer p) 0 := by
  unfold Seed.positive integer
  omega

-- Sketch: The physical positive part is the natural
-- representation of the exact source positive part.
theorem source_sourceNum (F : ℕ) {r : List Parts} {z : Vector ℤ P.n}
    (h : IntVectorRep r z) (v : Fin P.n) :
    (sourceNum (sourceInput P F,r) v.val:ℤ)=P.sourceNum z v := by
  unfold sourceNum BlockFlow.MaxFlow.Input.sourceNum
  change (((if v.val=P.s.val ∨ v.val=P.t.val then 2 else Seed.positive (Coordinates.read r v.val)+2):ℕ):ℤ)=_
  have hs : v.val=P.s.val ↔ v=P.s := ⟨Fin.ext,fun h => congrArg Fin.val h⟩
  have ht : v.val=P.t.val ↔ v=P.t := ⟨Fin.ext,fun h => congrArg Fin.val h⟩
  simp only [hs,ht]
  split_ifs
  · rfl
  · push_cast
    rw [toNat_positive,h.entry]
    rfl

theorem source_sinkNum (F : ℕ) {r : List Parts} {z : Vector ℤ P.n}
    (h : IntVectorRep r z) (v : Fin P.n) :
    (sinkNum (sourceInput P F,r) v.val:ℤ)=P.sinkNum z v := by
  unfold sinkNum BlockFlow.MaxFlow.Input.sinkNum
  change (((if v.val=P.s.val ∨ v.val=P.t.val then 2 else Seed.positive (FixedGrid.negate (Coordinates.read r v.val))+2):ℕ):ℤ)=_
  have hs : v.val=P.s.val ↔ v=P.s := ⟨Fin.ext,fun h => congrArg Fin.val h⟩
  have ht : v.val=P.t.val ↔ v=P.t := ⟨Fin.ext,fun h => congrArg Fin.val h⟩
  simp only [hs,ht]
  split_ifs
  · rfl
  · push_cast
    rw [toNat_positive,integer_negate,h.entry]
    rfl

private theorem fold_sum (xs : List ℕ) (f : ℕ → ℕ) :
    xs.foldl (fun u i => u+f i) 0=(xs.map f).sum := by
  rw [List.sum_eq_foldl,List.foldl_map]

-- Sketch: The shared vertex scan omits the sink itself and
-- uses the existing signed value in the negative doubled residual.
theorem source_preNum (F : ℕ) {r : List Parts} {z : Vector ℤ P.n}
    (h : IntVectorRep r z) :
    integer (preNum (sourceInput P F,r))=P.preNum z := by
  unfold preNum BlockFlow.MaxFlow.Input.preNum sumSink sumStep
  rw [integer_add,integer_negate]
  change -integer (Coordinates.read r P.t.val)+integer (_,0)=_
  rw [h.entry P.t]
  change -z[P.t.val]+integer (_,0)=_
  simp only [integer,Nat.cast_zero,sub_zero,source_n]
  rw [fold_sum]
  push_cast
  have hr : (List.range P.n)=(List.finRange P.n).map Fin.val := by
    apply List.ext_getElem
    · simp
    · intros; simp
  have hm :
      ((List.range P.n).map (fun v => Int.ofNat (if v=P.t.val then 0 else sinkNum (sourceInput P F,r) v)))=
      (List.finRange P.n).map (fun v => if v≠P.t then P.sinkNum z v else 0) := by
    rw [hr,List.map_map]
    apply List.map_congr_left
    intro v hv
    change Int.ofNat (if v.val=P.t.val then 0 else sinkNum (sourceInput P F,r) v.val)=_
    simp only [show v.val=P.t.val ↔ v=P.t from ⟨Fin.ext,fun h => congrArg Fin.val h⟩]
    by_cases ht : v=P.t
    · simp [ht]
    · simp [ht,source_sinkNum F h]
  simp only [List.map_map,Function.comp_def]
  change -z[P.t.val]+(((List.range P.n).map (fun v => Int.ofNat (if v=P.t.val then 0 else sinkNum (sourceInput P F,r) v))).sum+2)=_
  rw [hm]
  change -z[P.t.val]+(_+2)=-z[P.t.val]+_+2
  ring

-- Sketch: Both auxiliary star intervals read the same
-- residual, and the final two values use the shared pre-bypass
-- quantity with its precise sign.
theorem source_auxNum (F : ℕ) {r : List Parts} {z : Vector ℤ P.n}
    (h : IntVectorRep r z) (k : Fin (2*P.n+2)) :
    (auxNum ((sourceInput P F,r),preNum (sourceInput P F,r)) k.val:ℤ)=
      P.auxNum F z (P.preNum z) k := by
  unfold auxNum BlockFlow.MaxFlow.Input.auxNum
  simp only [source_n]
  split_ifs with hk hk' hk''
  · exact source_sourceNum F h ⟨k.val,hk⟩
  · exact source_sinkNum F h ⟨k.val-P.n,by omega⟩
  · push_cast
    rw [toNat_positive,integer_sub,source_preNum F h]
    simp [integer,sourceInput]
  · push_cast
    rw [toNat_positive,integer_sub,source_preNum F h]
    simp [integer,sourceInput]

/-- Actual seed words match every doubled source entry. -/
-- Sketch: Use identical original entries and the already
-- proved auxiliary formula on the represented residual.
theorem source_seed (orig : Euler.Input P.n P.m) (ho : storedGraph orig=P.G)
    (cap : Vector ℕ P.m) (hc : vectorFn cap=P.cap) (F : ℕ) :
    (output (sourceInput P F)).1=List.ofFn
      (fun e : Fin P.redEdges => integerParts (P.startPlan orig cap F).value[e.val]) := by
  let x := sourceInput P F
  let r := residual x
  let z := (P.initialResidual orig cap).value
  have hz : IntVectorRep r z := source_residual P orig ho cap hc F
  change seed ((x,r),preNum (x,r))=_
  unfold seed
  rw [show m x=P.redEdges from source_m P F]
  apply range_map_ofFn
  intro e
  have hstart (e : Fin P.redEdges) :
      (P.startPlan orig cap F).value[e.val]=Fin.addCases
        (fun j => ((vectorFn cap j:ℕ):ℤ)) (P.auxNum F z (P.preNum z)) e := by
    simp only [BlockFlow.MaxFlow.Input.startPlan,Charged.thenDo_value,Charged.pay_value,
      vectorPlan_value,Vector.getElem_ofFn,BlockFlow.MaxFlow.Input.startNum,Fin.eta]
    rfl
  rw [hstart]
  refine Fin.addCases ?_ ?_ e
  · intro j
    unfold seedEntry
    rw [show oldM x=P.m from source_oldM P F,Fin.val_castAdd,if_pos j.isLt,
      show edge x j.val=_ from edge_source P F j,Fin.addCases_left,←congrFun hc j]
    exact (intParts_nat _).symm
  · intro k
    unfold seedEntry
    rw [show oldM x=P.m from source_oldM P F,if_neg (by simp : ¬(Fin.natAdd P.m k).val<P.m),
      Fin.val_natAdd,Nat.add_sub_cancel_left,Fin.addCases_right]
    have h := source_auxNum F hz k
    change (auxNum ((x,r),preNum (x,r)) k.val,0)=integerParts (P.auxNum F z (P.preNum z) k)
    rw [←h,intParts_nat]

/-- The actual integer scan computes the source doubled
objective as its nonnegative natural value. -/
-- Sketch: The source vector consists of the same canonical
-- nonnegative raw words. Sum precisely the auxiliary cells.
theorem source_cost (orig : Euler.Input P.n P.m) (ho : storedGraph orig=P.G)
    (cap : Vector ℕ P.m) (hc : vectorFn cap=P.cap) (F : ℕ) :
    (output (sourceInput P F)).2=(P.startCost (P.startPlan orig cap F).value).value.toNat := by
  let x := sourceInput P F
  let f := (P.startPlan orig cap F).value
  let fs := (output x).1
  have hs : fs=List.ofFn (fun e : Fin P.redEdges => integerParts f[e.val]) :=
    source_seed orig ho cap hc F
  have hp (i : Fin P.redEdges) : 0 ≤ f[i.val] := by
    have hread : integer (Coordinates.read fs i.val)=f[i.val] := by
      rw [hs]
      simp only [Coordinates.read,List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some,Fin.eta,integer_integerParts]
    have hraw : (Coordinates.read fs i.val).2=0 := by
      change (Coordinates.read (seed ((x,residual x),preNum (x,residual x))) i.val).2=0
      unfold seed
      have hm : i.val < m x := by rw [show m x=P.redEdges from source_m P F]; exact i.isLt
      simp [Coordinates.read,List.getElem?_eq_getElem (by simpa using hm : i.val < ((List.range (m x)).map
        (seedEntry ((x,residual x),preNum (x,residual x)))).length),seedEntry]
    rw [←hread,integer,hraw]
    omega
  change costSum (oldM x,fs)=(P.startCost f).value.toNat
  unfold costSum costStep BlockFlow.MaxFlow.Input.startCost
  rw [show oldM x=P.m from source_oldM P F]
  have hf : fs.length=P.redEdges := by simp only [hs,List.length_ofFn]
  simp only [hf,Charged.pay_value]
  rw [fold_sum]
  have hmap : (List.range P.redEdges).map (fun e => if P.m≤e then (Coordinates.read fs e).1 else 0)=
      (List.finRange P.redEdges).map (fun e => if P.m≤e.val then f[e.val].toNat else 0) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      let e : Fin P.redEdges := ⟨i,by simpa using hj⟩
      simp only [List.getElem_map,List.getElem_range,List.getElem_finRange]
      change (if P.m≤e.val then (Coordinates.read fs e.val).1 else 0)=_
      rw [hs]
      simp only [Coordinates.read,List.getElem?_ofFn,dif_pos e.isLt,Option.getD_some,Fin.eta,
        integerParts,if_pos (hp e)]
      rfl
  rw [hmap]
  have hsum : ((List.finRange P.redEdges).map (fun e => if P.m≤e.val then f[e.val].toNat else 0)).sum =
      (((List.finRange P.redEdges).map (fun e => if P.m≤e.val then vectorFn f e else 0)).sum).toNat := by
    apply Int.ofNat.inj
    simp only [Int.ofNat_eq_coe]
    have hnon : 0≤((List.finRange P.redEdges).map (fun e => if P.m≤e.val then vectorFn f e else 0)).sum := by
      apply List.sum_nonneg
      intro y hy
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp hy
      split_ifs
      · exact hp e
      · omega
    rw [Int.toNat_of_nonneg hnon]
    push_cast
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro e he
    by_cases he' : P.m≤e.val
    · simp [he',hp e,Int.toNat_of_nonneg (hp e),vectorFn]
    · simp [he']
  exact hsum

end BlockFlow.Impl.Finite.Outer.StageWords.SeedFlow
