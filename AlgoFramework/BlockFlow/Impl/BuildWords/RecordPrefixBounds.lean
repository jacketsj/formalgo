import BlockFlow.Impl.BuildWords.RecordPrefixSpec
import BlockFlow.Impl.BuildWords.SweepRecordExact
import BlockFlow.Impl.BuildRat.BuilderAllTrace

/-! The physical reset scan has the same common denominator envelope
as the original builder's sorted-column prefix queries. No
independent assumption on the finished payload is required. -/

namespace BlockFlow.Impl.BuildWords.RecordStorage
open Engine Engine.Library Engine.RationalWords BlockFlow.Gen BlockFlow.Spec
open BlockFlow.Impl.Finite.RationalService (width_fits)
open RecordSpecs

private theorem partial_width {C V d : Nat} (hd : 0<d) (hdC : d≤2^C)
    (a : ℚ) (count : Nat) (hc : count≤2^V)
    (ha : Denom d a) (hm : |a|≤((count*2^C:Nat):ℚ)) :
    RatWidth (BuildRat.prefixColumnWidth C V) a := by
  have hmag : |a|≤(2^(C+V):Nat) := hm.trans (by
    exact_mod_cast (show count*2^C≤2^(C+V) from by
      rw [Nat.add_comm C V,Nat.pow_add]
      exact Nat.mul_le_mul_right _ hc))
  exact (ha.width hd hmag hdC le_rfl).mono (by unfold BuildRat.prefixColumnWidth;omega)

private theorem rowPrefix_bound {C V d : Nat} (hd : 0<d) (hdC : d≤2^C)
    (a : ℚ) (xs : List ℚ) (count : Nat) (hlen : count+xs.length≤2^V)
    (ha : Denom d a) (hm : |a|≤((count*2^C:Nat):ℚ))
    (hs : ∀ z∈xs,Denom d z ∧ |z|≤(2^C:Nat)) :
    ∀ b∈ResetPrefixScan.rowPrefix a xs,RatWidth (BuildRat.prefixColumnWidth C V) b := by
  induction xs generalizing a count with
  | nil =>
    intro b hb
    simp [ResetPrefixScan.rowPrefix] at hb
    subst b
    exact partial_width (V := V) hd hdC _ count (by omega) ha hm
  | cons e es ih =>
    intro b hb
    rw [ResetPrefixScan.rowPrefix,List.mem_cons] at hb
    rcases hb with rfl|hb
    · exact partial_width (V := V) hd hdC _ count (by omega) ha hm
    · have he := hs e (by simp)
      have hnext : |a+e|≤(((count+1)*2^C:Nat):ℚ) := by
        apply (abs_add_le _ _).trans
        rw [Nat.add_mul,Nat.cast_add,Nat.one_mul]
        exact add_le_add hm he.2
      exact ih (a+e) (count+1) (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hlen)
        (ha.add he.1) hnext (fun z hz => hs z (List.mem_cons_of_mem _ hz)) b hb

variable {n m J L K P D W V : Nat} {x : IpmIn ℚ n m J L K}
variable {bal : Fin n→ℚ} {cap : Fin m→ℚ} {loads : Fin J→ℚ}

/-- Explicit public cap for every physical prefix operation. -/
def prefixWidth (W V : Nat) := BuildRat.prefixColumnWidth (BuildRat.sweepTraceWidth W V) V

theorem prefixes_safe (h : BuildRat.SourceWidth x P D W)
    (hr : BuildRat.ResidualCaps x P D W bal cap loads) (hcap : Build.capacity x≤2^V)
    {C : Nat} (hc : 2^(prefixWidth W V)≤C) :
    ResetPrefixScan.Safe C (ResetPrefixScan.events (valueRows (entries x))) := by
  obtain ⟨s,hs⟩ := (BuildRat.sweepsWork_trace h hr hcap).total
  have hcaps := BuildRat.sweepsWork_columns h hr hcap s hs
  have hsv := congrArg (Option.map Charged.value) hs
  rw [← BuildRat.eval_map,Build.sweepsWork_erase] at hsv
  have he := sweeps_exact x bal cap loads h.coeff_one s.value hsv
  have hview : s.value.1.view = (RecordSpecs.row (entries x),RecordSpecs.column (entries x)) := by
    rw [he.1,fold_empty]
  apply ResetPrefixScan.safe_rows
  · intro r hr b hb
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨d,hd,hD,_,hcol⟩ := BuildRat.sortedColumn_caps s.value hcaps.1 hcaps.2 j
    have hsort : (sortedEntries (entries x) j).map Entry.column =
        Buckets.row (Build.finishStoragePlan s.value).value.sorted j := by
      rw [sorted_column,Build.finishStoragePlan_value,Buckets.sortRows_eq,Buckets.close_read]
      change _ = (s.value.1.view.2 j).mergeSort (Buckets.before Prod.fst)
      rw [hview]
      rfl
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    have hitem := hcol a.column (by rw [← hsort]; exact List.mem_map.mpr ⟨a,ha,rfl⟩)
    exact Guard.within_of_fits (width_fits ((hitem.1.width hd hitem.2 hD le_rfl).mono
      (show _≤prefixWidth W V by unfold prefixWidth BuildRat.prefixColumnWidth;omega))) hc
  · intro r hr b hb
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨d,hd,hD,hlen,hcol⟩ := BuildRat.sortedColumn_caps s.value hcaps.1 hcaps.2 j
    have hsort : (sortedEntries (entries x) j).map Entry.column =
        Buckets.row (Build.finishStoragePlan s.value).value.sorted j := by
      rw [sorted_column,Build.finishStoragePlan_value,Buckets.sortRows_eq,Buckets.close_read]
      change _ = (s.value.1.view.2 j).mergeSort (Buckets.before Prod.fst)
      rw [hview]
      rfl
    have hv : sourceValues (entries x) j =
        (Buckets.row (Build.finishStoragePlan s.value).value.sorted j).map Prod.snd := by
      rw [← hsort,List.map_map]
      rfl
    have hw := rowPrefix_bound hd hD 0 (sourceValues (entries x) j) 0
      (by simpa [hv] using hlen) (Denom.zero d) (by simp)
      (fun a ha => by
        rw [hv] at ha
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
        exact hcol v hv) b hb
    exact Guard.within_of_fits (width_fits hw) hc

end BlockFlow.Impl.BuildWords.RecordStorage
