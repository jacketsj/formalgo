import BlockFlow.Impl.BuildWords.PayloadProjectionRep
import BlockFlow.Impl.BuildRat.PrefixWidthTrace

/-! The original builder output's rational serializer fields are
exactly the raw projection specification. The unused f0, lower-bound
and penalty fields remain those of the original builder. -/

namespace BlockFlow.Impl.BuildWords.PayloadProjection
open Engine Engine.RationalWords BlockFlow.Spec
open BlockFlow.Impl.Finite.Serialization RecordSpecs
variable {n m J L K : Nat}
variable (x : IpmIn ℚ n m J L K)
variable (rs : List (Entry m J L K))
variable (g : Fin (L+J)→ℚ)
variable (f : Fin (m+(m+J))→ℚ×ℚ×ℚ)

def sourceCols (j : Fin (L+J)) : List (Fin (m+(m+K)) × ℚ) :=
  (RecordStorage.sortedEntries rs j).map Entry.column

theorem ofRat_encode (r : ℚ) : PayloadWords.ofRat r=RationalWords.encode r := rfl

theorem pack_source (f0 : Fin (m+(m+K))→ℚ) (lo : ℚ) :
    let z := l3a_mkOut x 0 lo f f0 g (RecordSpecs.row rs) (sourceCols rs)
      (RecordStorage.sourcePrefixes rs)
    PayloadWords.pack z.1 z.2=raw rs g f (l3a_coordOfBlock x) := by
  let z := l3a_mkOut x 0 lo f f0 g (RecordSpecs.row rs) (sourceCols rs)
      (RecordStorage.sourcePrefixes rs)
  change PayloadWords.pack z.1 z.2=_
  have hcols (j : Fin (L+J)) :
      (List.ofFn (fun i : Fin (z.1.colLen j) => (z.1.colBlk j i).val)) =
        (RecordStorage.sortedEntries rs j).map (fun r => r.block.val) := by
    unfold z l3a_mkOut sourceCols
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [Entry.column]
  have hrows (i : Fin (m+(m+K))) :
      PayloadWords.rowRaw z.1 i =
        (RecordSpecs.row rs (l3a_coordOfBlock x i)).map (fun r => (r.1.val,RationalWords.encode r.2.1)) := by
    unfold PayloadWords.rowRaw z l3a_mkOut
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [ofRat_encode]
  have hpre (j : Fin (L+J)) :
      List.ofFn (PayloadWords.prefixPair z.1 j)=
        (List.range (RecordStorage.sourceValues rs j).length).map (fun i =>
          (RationalWords.encode (Coordinates.read (RecordStorage.sourcePrefixes rs j) (i+1)),
            RationalWords.encode (Coordinates.read (RecordStorage.sourcePrefixes rs j) i))) := by
    unfold z l3a_mkOut PayloadWords.prefixPair
    apply List.ext_getElem
    · simp [sourceCols,RecordStorage.sourceValues]
    · intro i hi hj
      simp [ofRat_encode,Coordinates.read,List.getD_eq_getElem?_getD,show (default:ℚ)=0 from rfl]
  unfold PayloadWords.pack raw rawBlocks rawRows rawPrefixes
  have hR : PayloadWords.rowRaw z.1=(fun i =>
      (RecordSpecs.row rs (l3a_coordOfBlock x i)).map (fun r => (r.1.val,RationalWords.encode r.2.1))) :=
    funext hrows
  simp only [hcols,hR,hpre,List.map_ofFn,List.length_map,Function.comp_def,ofRat_encode]
  simp [z,l3a_mkOut,sourceCols]
  funext b
  rfl

/-- The reference prefix method returns the usual initial value and
each successive rational sum. -/
private theorem prefix_post {q : Nat} (a : ℚ) (xs : List (Fin q × ℚ)) :
    RatPost (Build.prefixRecordsM a xs) (fun z =>
      z.value=ResetPrefixScan.rowPrefix a (xs.map Prod.snd)) := by
  induction xs generalizing a with
  | nil => exact RatPost.pure rfl
  | cons e es ih =>
    unfold Build.prefixRecordsM
    refine RatPost.atValue (p := l3a_add _ _) (a+e.2) rfl ?_
    refine (ih (a+e.2)).bind ?_
    intro t ht
    exact RatPost.pure (by simp only [ResetPrefixScan.rowPrefix,List.map_cons,ht])

private theorem eval_prefix {q : Nat} (a : ℚ) (xs : List (Fin q × ℚ)) :
    evalRat (Build.prefixList a (xs.map Prod.snd))=some (ResetPrefixScan.rowPrefix a (xs.map Prod.snd)) := by
  obtain ⟨z,hz⟩ := BuildRat.prefixRecords_total a xs
  have he := prefix_post a xs z hz
  rw [← Build.prefixRecordsM_erase,BuildRat.eval_map,hz]
  exact congrArg some he

/-- Observe the original finish after its sparse sweeps. All raw
output fields are exact even if the source fields describe an
inaccurate iterate. -/
theorem finish_raw (f0 : Fin (m+(m+K))→ℚ) (s : Build.State ℚ m J L K)
    (hs : s.1.view=(RecordSpecs.row rs,RecordSpecs.column rs))
    (hg : Method.readVector s.2=g) :
    RatPost (Build.finish x 0 (-1) f f0 s) (fun z =>
      PayloadWords.pack z.1 z.2=raw rs g f (l3a_coordOfBlock x)) := by
  rw [Build.finish_eq]
  unfold Build.reference Build.observe
  rw [hs,hg]
  have hcols : (fun j => (RecordSpecs.column rs j).mergeSort (fun a b => a.1≤b.1))=sourceCols rs :=
    funext (fun j => (RecordStorage.sorted_column rs j).symm)
  change RatPost (do
    let pre ← l3a_buildFinArray (fun j => Build.prefixList 0 (((RecordSpecs.column rs j).mergeSort
      (fun a b => a.1≤b.1)).map Prod.snd)) (fun _ => []) (List.finRange (L+J))
    let lo ← l3a_div (-1) x.h
    pure (l3a_mkOut x 0 lo f f0 g (RecordSpecs.row rs)
      (fun j => (RecordSpecs.column rs j).mergeSort (fun a b => a.1≤b.1)) pre)) _
  have hqueries : (fun j => Build.prefixList 0 (((RecordSpecs.column rs j).mergeSort
      (fun a b => a.1≤b.1)).map Prod.snd)) =
      (fun j => Build.prefixList 0 ((sourceCols rs j).map Prod.snd)) := by
    funext j
    rw [← congrFun hcols j]
  rw [hqueries,hcols]
  have hpre (j : Fin (L+J)) : evalRat (Build.prefixList 0 ((sourceCols rs j).map Prod.snd)) =
      some (RecordStorage.sourcePrefixes rs j) := by
    rw [eval_prefix]
    simp [sourceCols,RecordStorage.sourcePrefixes,RecordStorage.sourceValues,Entry.column,List.map_map,Function.comp_def]
  have he : evalRat (l3a_buildFinArray (fun j => Build.prefixList 0 ((sourceCols rs j).map Prod.snd))
      (fun _ => []) (List.finRange (L+J)))=some (RecordStorage.sourcePrefixes rs) := by
    rw [← Build.gather_eq]
    exact evalRat_gather hpre
  refine RatPost.atValue _ he ?_
  refine RatPost.atValue (p := l3a_div _ _) ((-1)/x.h) rfl ?_
  exact RatPost.pure (pack_source x rs g f f0 _)

end BlockFlow.Impl.BuildWords.PayloadProjection
