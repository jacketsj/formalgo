import Engine.RationalReplayUpdateBudget
import BlockFlow.Impl.Projection.ReplayRecordLink
import BlockFlow.Impl.Projection.RationalZipLink
import BlockFlow.Impl.Projection.RationalFloorFoldLink
import BlockFlow.Impl.CMGPrep.EndpointGraphWord

/-! # A complete physical rounded matching replay

The six retained graph stages are linked to the exact original
normalizedUpdateM. Guard success follows from the common-grid
prefix bound and the supplied scalar widths of the actual
differences, quotients, and rounded results.
-/

namespace BlockFlow.Impl.Projection.ReplayWords

open Engine Engine.RationalWords BlockFlow.Approx BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Impl.CMGPrep.EndpointCells

variable {n : Nat}

def updateSource (w F : Nat) (d p : Fin n → ℚ) (es : List (Edge ℚ n)) : ReplayUpdate.Input :=
  (2^w,F,n,es.length,List.ofFn (encode ∘ d),List.ofFn (encode ∘ p),es.map edgeWords)

-- Sketch: A record can increase the shared-grid magnitude by
-- at most twice the contribution bound. The complete prefix
-- invariant follows by induction on the remaining records.
theorem records_bound {A J M : Nat} (rs : List Record) (xs : List ℚ)
    (hxs : Bounded A J xs) (hr : ∀ r ∈ rs, RecordBound A M r) :
    Bounded A (J+rs.length*(2*M)) (rs.foldl applyRecord xs) := by
  induction rs generalizing J xs with
  | nil => simpa using hxs
  | cons r rs ih =>
    have h := applyRecord_bound (hr r (by simp)) hxs
    have hb := ih _ h (fun x hx => hr x (List.mem_cons_of_mem _ hx))
    have heq : J+(r::rs).length*(2*M) = (J+M+M)+rs.length*(2*M) := by
      simp only [List.length_cons]
      ring
    rw [List.foldl_cons,heq]
    exact hb

private theorem list_read (b : Vector ℚ n) : List.ofFn (Method.readVector b) = b.toList := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [Method.readVector]

-- Sketch: Use the exact allocated delta rows and the base
-- product zip; pack the successful deltas, execute the checked
-- endpoint prefix fold, and normalize and floor each cell.
set_option maxHeartbeats 1000000 in
theorem update_exact {A J M K F : Nat} (d p : Fin n → ℚ) (es : List (Edge ℚ n))
    (hA : 0 < A) (hK : J+es.length*(2*M) ≤ K)
    (hbase : ∀ i, GridBound A J (p i*d i))
    (hdelta : ∀ e ∈ es, GridBound A M (delta p e))
    (hp : ∀ i, RatWidth (gridWidth A K-1) (p i))
    (hd : ∀ i, RatWidth (gridWidth A K) (d i))
    (he : ∀ e ∈ es, RatWidth (gridWidth A K-1) e.amount ∧
      RatWidth (gridWidth A K-1) (p e.head-p e.tail) ∧
      RatWidth (gridWidth A K-1) (delta p e))
    (hfinish : ∀ (v : Fin n) (a : ℚ), GridBound A (J+es.length*(2*M)) a →
      RatWidth (gridWidth A K) (a/d v) ∧ RatWidth (gridWidth A K) (gridFloorRat F (a/d v))) :
    ∃ out, evalRat (normalizedUpdateM (fun a => pure (gridFloorRat F a)) d p es) = some out ∧
      ReplayUpdate.output (updateSource (gridWidth A K) F d p es) =
        (1,List.ofFn (encode ∘ out)) := by
  let w := gridWidth A K
  let C := 2^w
  let x := updateSource w F d p es
  let ds := es.map (fun e => (1,encode (delta p e)))
  let ew := es.map edgeWords
  let rs := es.map (deltaRecord p)
  let base := fun i : Fin n => p i*d i
  have hw : 1 ≤ w := by unfold w gridWidth; omega
  have hdelta' := allocated_exact (w-1) p es hp he
  rw [show w-1+1 = w by omega] at hdelta'
  have hdStage : ReplayUpdate.deltaStage x =
      ((env C p es,ds),F,n,List.ofFn (encode ∘ d)) := by
    apply Prod.ext
    · exact Prod.ext rfl hdelta'
    · rfl
  have hbaseWidth : ∀ i, RatWidth w (zipValue 3 (p i) (d i)) := fun i => by
    exact gridWidth_of ((hbase i).mono dvd_rfl (by omega : J ≤ K)) hA
  have hbaseZip := zipOutput_exact (tag := 3) (Or.inl rfl) p d
    (fun i => (hp i).mono (by omega)) hd hbaseWidth
  have hbStage : ReplayUpdate.baseStage (ReplayUpdate.deltaStage x) =
      (((C,n,3,List.ofFn (encode ∘ d)),1,List.ofFn (encode ∘ base)),F,es.length,ew,ds) := by
    rw [hdStage]
    apply Prod.ext
    · change ZipFold.output (zipInput C 3 p d) = ((C,n,3,List.ofFn (encode ∘ d)),1,List.ofFn (encode ∘ base))
      exact Prod.ext rfl hbaseZip
    · rfl
  have hpStage : ReplayUpdate.packStage (ReplayUpdate.baseStage (ReplayUpdate.deltaStage x)) =
      ((rs.map pack,1),C,F,n,es.length,List.ofFn (encode ∘ d),1,List.ofFn (encode ∘ base)) := by
    rw [hbStage]
    exact Prod.ext (packed_deltas p es) rfl
  obtain ⟨b,hacc,heval⟩ := update_sim F d p es
  let acc := Method.readVector b
  have haList : Bounded A J (List.ofFn base) := by
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact hbase i
  have hrs : ∀ r ∈ rs, RecordBound A M r := by
    intro r hr
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    exact ⟨Or.inl rfl,Or.inr rfl,hdelta e he⟩
  have hlen : rs.length = es.length := by simp [rs]
  have haccBound := records_bound rs (List.ofFn base) haList hrs
  rw [hlen,hacc] at haccBound
  have haccGrid (i : Fin n) : GridBound A (J+es.length*(2*M)) (acc i) := by
    apply haccBound
    change b[i.val] ∈ b.toList
    simpa using (List.getElem_mem (l := b.toList) (i := i.val) (by simpa using i.isLt))
  have hEndpoint := output_exact hA rs (List.ofFn base) haList hrs (K := K) (by rw [hlen]; exact hK)
  rw [hacc,← list_read b,List.map_ofFn] at hEndpoint
  unfold CMGPrep.EndpointCells.input at hEndpoint
  rw [List.map_ofFn] at hEndpoint
  have heStage : ReplayUpdate.endpointStage (ReplayUpdate.packStage
      (ReplayUpdate.baseStage (ReplayUpdate.deltaStage x))) =
      (((C,es.length,rs.map pack),1,List.ofFn (encode ∘ acc)),F,n,List.ofFn (encode ∘ d)) := by
    rw [hpStage]
    apply Prod.ext
    · rw [← hlen]
      change EndpointFold.output ((C,rs.length,rs.map pack),1,List.ofFn (encode ∘ base)) = _
      exact hEndpoint
    · rfl
  let quot := fun i : Fin n => acc i/d i
  have haccWidth (i : Fin n) : RatWidth w (acc i) :=
    gridWidth_of ((haccGrid i).mono dvd_rfl hK) hA
  have hquotWidth (i : Fin n) : RatWidth w (zipValue 4 (acc i) (d i)) :=
    (hfinish i _ (haccGrid i)).1
  have hdivZip := zipOutput_exact (tag := 4) (Or.inr rfl) acc d haccWidth hd hquotWidth
  have hdivStage : ReplayUpdate.divStage (ReplayUpdate.endpointStage
      (ReplayUpdate.packStage (ReplayUpdate.baseStage (ReplayUpdate.deltaStage x)))) =
      (((C,n,4,List.ofFn (encode ∘ d)),1,List.ofFn (encode ∘ quot)),F) := by
    rw [heStage]
    exact Prod.ext (Prod.ext rfl hdivZip) rfl
  have hfloor := floorOutput_exact (w := w) (D := F) quot
    (fun i => (hfinish i _ (haccGrid i)).1) (fun i => (hfinish i _ (haccGrid i)).2)
  refine ⟨fun i => gridFloorRat F (quot i),heval,?_⟩
  change ReplayUpdate.output x = _
  rw [ReplayUpdate.output,hdivStage]
  exact hfloor

end BlockFlow.Impl.Projection.ReplayWords
