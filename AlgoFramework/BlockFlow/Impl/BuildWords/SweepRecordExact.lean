import BlockFlow.Impl.BuildWords.RecordSpecs
import BlockFlow.Impl.Build.SweepsWork

/-! The original builder sweep is exactly the ordered insertion stream
and the independently normalized offsets. The two proof-only
observations use one shared table and preserve all occurrence ties. -/

namespace BlockFlow.Impl.BuildWords.RecordSpecs
open Engine BlockFlow.Spec

variable {n m J L K : Nat} (x : IpmIn ℚ n m J L K)
variable (bal : Fin n→ℚ) (cap : Fin m→ℚ) (loads : Fin J→ℚ)

private theorem offset_cut (k : Fin L) :
    ColumnBatch.offset x bal cap loads (l3a_pCut k) =
      CutEvents.cutNumerator x bal cap k / CutEvents.cutMass x k / x.h := by
  simp [ColumnBatch.offset,ColumnBatch.denominator,ColumnBatch.base,ColumnBatch.num,
    ColumnBatch.scale,ColumnBatch.mass,ColumnBatch.numerator,
    CutCrossingRep.crossingEvents,CutEvents.cutMass,CutEvents.cutNumerator,l3a_pCut]

private theorem offset_load (j : Fin J) :
    ColumnBatch.offset x bal cap loads (l3a_pLoad j)=loads j/(4*x.load j)/x.h := by
  simp [ColumnBatch.offset,ColumnBatch.denominator,ColumnBatch.base,ColumnBatch.num,
    ColumnBatch.scale,l3a_pLoad,mul_comm]

theorem cut_exact (k : Fin L) (s : Build.Entries ℚ m J L K) :
    RatPost (Build.cut x bal cap k 0 (Build.member x k) s) (fun z =>
      z.1=ColumnBatch.offset x bal cap loads (l3a_pCut k) ∧
      z.2=(cutEntries x k).foldl Entry.push s) := by
  refine (CutEvents.cut_result x bal cap k s).mono ?_
  intro z hz
  refine ⟨hz.1.trans (offset_cut x bal cap loads k).symm,?_⟩
  rw [hz.2,cutEntries,List.foldl_map]
  rfl

theorem cuts_exact (ks : List (Fin L)) (s : Build.State ℚ m J L K) :
    RatPost (Build.cuts x bal cap 0 ks (Vector.replicate (n+m) false) s)
      (fun z => z.1=(ks.flatMap (cutEntries x)).foldl Entry.push s.1 ∧
        ∀ j, Method.readVector z.2 j =
          if ∃ k∈ks, l3a_pCut k=j then ColumnBatch.offset x bal cap loads j
          else Method.readVector s.2 j) := by
  induction ks generalizing s with
  | nil => apply RatPost.pure; simp
  | cons k ks ih =>
    have he : Method.readVector (RowMarks.paint true (x.cuts k)
        (Vector.replicate (n+m) false)) = Build.member x k := by
      funext i
      simp [Method.readVector,RowMarks.get_paint,Build.member]
    simp only [Build.cuts,he,RowMarks.clear_paint]
    refine (cut_exact x bal cap loads k s.1).bind ?_
    intro a ha
    refine (ih (a.2,s.2.set (l3a_pCut (J := J) k).val a.1)).mono ?_
    intro z hz
    refine ⟨by rw [hz.1,ha.2,List.flatMap_cons,List.foldl_append],?_⟩
    intro j
    rw [hz.2 j]
    by_cases hh : ∃ u∈ks,l3a_pCut u=j
    · have h' : ∃ u∈k::ks,l3a_pCut u=j := by
        obtain ⟨u,hu,he⟩ := hh
        exact ⟨u,List.mem_cons_of_mem _ hu,he⟩
      simp only [hh,h',if_true]
    · by_cases hj : l3a_pCut k=j
      · have h' : ∃ u∈k::ks,l3a_pCut u=j := ⟨k,by simp,hj⟩
        simp [hh,Method.readVector_set,ha.1,hj]
      · have h' : ¬∃ u∈k::ks,l3a_pCut u=j := by
          rintro ⟨u,hu,huEq⟩
          rcases List.mem_cons.mp hu with rfl|hu
          · exact hj huEq
          · exact hh ⟨u,hu,huEq⟩
        simp [hh,Method.readVector_set,hj,Ne.symm hj]

theorem flow_exact (hcoeff : ∀ e, x.coeff e=1)
    (s : Build.Entries ℚ m J L K) (e : Fin m) :
    RatPost (Build.flowLoad x 0 4 s e) (fun z => z=(flowEntry x e).push s) := by
  unfold Build.flowLoad
  refine RatPost.atValue (p := l3a_mul _ _) (4*x.load (x.group e)) rfl ?_
  refine RatPost.atValue (p := l3a_mul _ _) (x.flow e*x.coeff e) rfl ?_
  rw [hcoeff e,mul_one]
  refine RatPost.atValue (p := l3a_div _ _) (x.flow e/(4*x.load (x.group e))) rfl ?_
  refine RatPost.atValue (p := l3a_sub _ _) (0-x.flow e/(4*x.load (x.group e))) rfl ?_
  rw [zero_sub,← neg_div]
  refine RatPost.atValue (p := l3a_abs _) |-x.flow e/(4*x.load (x.group e))| rfl ?_
  exact RatPost.pure rfl

theorem flows_exact (hcoeff : ∀ e, x.coeff e=1) (es : List (Fin m))
    (s : Build.Entries ℚ m J L K) :
    RatPost (es.foldlM (Build.flowLoad x 0 4) s)
      (fun z => z=(es.map (flowEntry x)).foldl Entry.push s) := by
  induction es generalizing s with
  | nil => exact RatPost.pure rfl
  | cons e es ih =>
    rw [List.foldlM_cons]
    refine (flow_exact x hcoeff s e).bind ?_
    intro a ha
    rw [ha]
    exact ih _

theorem load_exact (s : Build.State ℚ m J L K) (j : Fin J) :
    RatPost (Build.load x 4 (1/4) loads s j) (fun z =>
      z.1=(loadEntry x j).push s.1 ∧
        z.2=s.2.set (l3a_pLoad (L := L) j).val
          (ColumnBatch.offset x bal cap loads (l3a_pLoad j))) := by
  unfold Build.load
  refine RatPost.atValue (p := l3a_abs _) |(1/4:ℚ)| rfl ?_
  refine RatPost.atValue (p := l3a_mul _ _) (4*x.load j) rfl ?_
  refine RatPost.atValue (p := l3a_div _ _) (loads j/(4*x.load j)) rfl ?_
  refine RatPost.atValue (p := l3a_div _ _) (loads j/(4*x.load j)/x.h) rfl ?_
  rw [← offset_load x bal cap loads j]
  exact RatPost.pure ⟨rfl,rfl⟩

theorem loads_exact (js : List (Fin J)) (s : Build.State ℚ m J L K) :
    RatPost (js.foldlM (Build.load x 4 (1/4) loads) s) (fun z =>
      z.1=(js.map (loadEntry x)).foldl Entry.push s.1 ∧
        ∀ i, Method.readVector z.2 i =
          if ∃ j∈js,l3a_pLoad j=i then ColumnBatch.offset x bal cap loads i
          else Method.readVector s.2 i) := by
  induction js generalizing s with
  | nil => apply RatPost.pure; simp
  | cons j js ih =>
    rw [List.foldlM_cons]
    refine (load_exact x bal cap loads s j).bind ?_
    intro a ha
    refine (ih a).mono ?_
    intro z hz
    refine ⟨by rw [hz.1,ha.1,List.map_cons,List.foldl_cons],?_⟩
    intro i
    rw [hz.2 i,ha.2]
    by_cases hh : ∃ u∈js,l3a_pLoad u=i
    · have h' : ∃ u∈j::js,l3a_pLoad u=i := by
        obtain ⟨u,hu,he⟩ := hh
        exact ⟨u,List.mem_cons_of_mem _ hu,he⟩
      simp only [hh,h',if_true]
    · by_cases hj : l3a_pLoad j=i
      · have h' : ∃ u∈j::js,l3a_pLoad u=i := ⟨j,by simp,hj⟩
        simp [hh,Method.readVector_set,hj]
      · have h' : ¬∃ u∈j::js,l3a_pLoad u=i := by
          rintro ⟨u,hu,huEq⟩
          rcases List.mem_cons.mp hu with rfl|hu
          · exact hj huEq
          · exact hh ⟨u,hu,huEq⟩
        simp [hh,Method.readVector_set,hj,Ne.symm hj]

/-- The original three sweeps create exactly the physical record
stream, and every offset is the corresponding normalized value. -/
theorem sweeps_exact (hcoeff : ∀ e, x.coeff e=1) :
    RatPost (Build.sweeps x 0 4 (1/4) bal cap loads) (fun z =>
      z.1=(entries x).foldl Entry.push Build.Tables.empty ∧
      Method.readVector z.2=ColumnBatch.offset x bal cap loads) := by
  unfold Build.sweeps
  refine (cuts_exact x bal cap loads (List.finRange L) _).bind ?_
  intro s hs
  refine (flows_exact x hcoeff (List.finRange m) s.1).bind ?_
  intro a ha
  refine (loads_exact x bal cap loads (List.finRange J) (a,s.2)).mono ?_
  intro z hz
  refine ⟨?_,?_⟩
  · rw [hz.1,ha,hs.1,entries,List.ofFn_eq_map,List.ofFn_eq_map,
      List.foldl_append,List.foldl_append]
  · funext i
    rw [hz.2 i]
    refine Fin.addCases (fun k => ?_) (fun j => ?_) i
    · have hn : ¬∃ j∈List.finRange J,l3a_pLoad j=Fin.castAdd J k := by
        rintro ⟨j,_,he⟩
        have h := congrArg Fin.val he
        simp [l3a_pLoad] at h
        omega
      simp only [hn,if_false]
      rw [hs.2]
      have h' : ∃ u∈List.finRange L,l3a_pCut u=Fin.castAdd J k :=
        ⟨k,by simp,by simp [l3a_pCut]⟩
      rw [if_pos h']
    · have h' : ∃ u∈List.finRange J,l3a_pLoad u=Fin.natAdd L j :=
        ⟨j,by simp,by simp [l3a_pLoad]⟩
      rw [if_pos h']

end BlockFlow.Impl.BuildWords.RecordSpecs
