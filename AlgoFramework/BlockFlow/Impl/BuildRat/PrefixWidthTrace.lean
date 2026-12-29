import BlockFlow.Impl.BuildRat.ResidualCaps
import BlockFlow.Spec.RationalTraceMap
import BlockFlow.Impl.Build.FinishWork

/-! The actual prefix trace can be bounded from the returned prefix
array, which contains every intermediate accumulator. Subtracting
adjacent prefixes recovers the original added coefficient. This
avoids repeatedly multiplying the common column denominator. -/

namespace BlockFlow.Impl.BuildRat
open Engine BlockFlow.Spec BlockFlow.Gen

variable {q p : Nat}

private theorem prefixHead (a : ℚ) (xs : List (Fin q × ℚ)) :
    RatPost (Build.prefixRecordsM a xs) (fun z => a ∈ z.value) := by
  cases xs with
  | nil => exact RatPost.pure (by simp [Charged.pay])
  | cons e es =>
    rw [Build.prefixRecordsM]
    exact RatPost.next (fun _ => RatPost.next (fun _ => RatPost.pure (by simp)))

theorem prefixRecords_total (a : ℚ) (xs : List (Fin q × ℚ)) :
    ∃ z, evalRat (Build.prefixRecordsM a xs) = some z := by
  induction xs generalizing a with
  | nil => exact ⟨_,rfl⟩
  | cons e es ih =>
    obtain ⟨z,hz⟩ := ih (a+e.2)
    refine ⟨⟨a :: z.value, z.cost + 3⟩,?_⟩
    simp only [Build.prefixRecordsM,evalRat_bind,l3a_add,evalRat_ask,replyRat,Option.bind_some,hz,evalRat_pure]

/-- Every actual sum operand is bounded by the recorded previous
prefix and next prefix. The coefficient uses at most the fixed-depth
width of their difference. -/
theorem prefixRecords_trace {C : Nat} (a : ℚ) (xs : List (Fin q × ℚ))
    {z : Charged (List ℚ)} (he : evalRat (Build.prefixRecordsM a xs) = some z)
    (h : ∀ r ∈ z.value, RatWidth C r) : RatWidthTrace (4*C+2) (Build.prefixRecordsM a xs) := by
  induction xs generalizing a z with
  | nil => exact RatTrace.pure _
  | cons e es ih =>
    obtain ⟨t,ht⟩ := prefixRecords_total (a+e.2) es
    have hz : z.value = a :: t.value := by
      simp only [Build.prefixRecordsM,evalRat_bind,l3a_add,evalRat_ask,replyRat,Option.bind_some,ht,evalRat_pure] at he
      exact congrArg Charged.value (Option.some.inj he).symm
    have ha := h a (by rw [hz]; simp)
    have hnext := h (a+e.2) (by rw [hz]; exact List.mem_cons_of_mem _ (prefixHead _ _ t ht))
    have hv : RatWidth (4*C+2) e.2 := by
      have hh := hnext.sub ha
      have heq : a+e.2-a = e.2 := by ring
      rw [heq] at hh
      exact hh.mono (by omega)
    have ht' := ih (a+e.2) ht (fun r hr => h r (by rw [hz]; exact List.mem_cons_of_mem _ hr))
    rw [Build.prefixRecordsM]
    refine (RatTrace.ask (P := OpWidth (4*C+2)) (q := .add a e.2) ⟨ha.mono (by omega),hv⟩ rfl).atValue rfl ?_
    exact ht'.atValue ht (RatTrace.pure _)

theorem prefixes_trace {C : Nat} (zero : ℚ) (sorted : Vector (List (Fin q × ℚ)) p)
    {pre : Charged (Fin p → List ℚ)} (he : evalRat (Build.prefixesM zero sorted) = some pre)
    (h : ∀ j r, r ∈ pre.value j → RatWidth C r) : RatWidthTrace (4*C+2) (Build.prefixesM zero sorted) := by
  choose z hz using fun j : Fin p => prefixRecords_total zero (Buckets.row sorted j)
  have he' : Charged.value <$> Build.prefixesM zero sorted =
      Method.gather (fun j => Charged.value <$> Build.prefixRecordsM zero (Buckets.row sorted j)) := by
    rw [Build.prefixesM,Method.gatherWork_erase,Method.gather]
    rfl
  have hevals : evalRat (Method.gather (fun j => Charged.value <$> Build.prefixRecordsM zero (Buckets.row sorted j))) =
      some (fun j => (z j).value) := evalRat_gather (fun j => by rw [BuildRat.eval_map,hz]; rfl)
  have hpre : pre.value = fun j => (z j).value := by
    have hm := congrArg (Option.map Charged.value) he
    rw [← BuildRat.eval_map,he',hevals] at hm
    exact (Option.some.inj hm).symm
  unfold Build.prefixesM
  apply RatTrace.gatherWork
  intro j
  apply prefixRecords_trace zero _ (hz j)
  intro r hr
  exact h j r (by rw [hpre]; exact hr)

open BlockFlow.Impl.Finite.Serialization.PayloadWords

variable {n m J L K : Nat}

/-- The actual measured builder finish returns all column prefix words.
A width contract on that result bounds every earlier prefix addition,
without imposing a new common-denominator condition on the caller. -/
theorem finishWork_trace {x : IpmIn ℚ n m J L K} {zero negOne : ℚ}
    {coefs : Fin (m+(m+J)) → ℚ×ℚ×ℚ} {f0 : Fin (m+(m+K)) → ℚ}
    {s : Build.State ℚ m J L K} {C S : Nat}
    {z : Charged (SysData ℚ (m+(m+J)) (L+J) (m+(m+K)) × FCoefs ℚ (m+(m+J)))}
    (he : evalRat (Build.finishWork x zero negOne coefs f0 s) = some z)
    (hp : PackWidth z.value.1 z.value.2 S C) (hneg : RatWidth C negOne) (hh : RatWidth C x.h) :
    RatWidthTrace (4*C+2) (Build.finishWork x zero negOne coefs f0 s) := by
  let storage := Build.finishStoragePlan s
  unfold Build.finishWork at he ⊢
  dsimp only at he ⊢
  rw [evalRat_bind] at he
  obtain ⟨pre,hpre,htail⟩ := Option.bind_eq_some_iff.mp he
  have hlen := BuildRat.eval_post (Build.prefixesM_lengths zero storage.value.sorted) hpre
  simp only [evalRat_bind,l3a_div,evalRat_ask,replyRat,Option.bind_some,evalRat_pure] at htail
  have hz := congrArg Charged.value (Option.some.inj htail).symm
  have hcols : IndexRows.view storage.value.cols =
      Buckets.row storage.value.sorted := by
    unfold storage
    rw [Build.finishStoragePlan_value,IndexRows.view_pack]
  have hdata : z.value.1 = (l3a_mkOut x zero (negOne/x.h) coefs f0 (Method.readVector s.2)
      (IndexRows.view storage.value.rows) (Buckets.row storage.value.sorted) pre.value).1 := by
    have heq := congrArg Prod.fst hz
    change z.value.1 = (Build.output x zero (negOne/x.h) coefs f0 (Method.readVector s.2)
      storage.value.rows storage.value.cols (IndexRows.packPlan pre.value).value).1 at heq
    rw [Build.output_eq,hcols,IndexRows.packPlan_value,IndexRows.view_pack] at heq
    exact heq
  rw [hdata] at hp
  have hwidth (j : Fin (L+J)) (r : ℚ) (hr : r ∈ pre.value j) : RatWidth C r := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    have hi' : i < (Buckets.row storage.value.sorted j).length+1 := by simpa [hlen] using hi
    have hw := hp.prefixes j ⟨i,hi'⟩
    change RatWidth C ((pre.value j).getD i zero) at hw
    simpa [List.getD, List.getElem?_eq_getElem hi] using hw
  have htrace := prefixes_trace zero storage.value.sorted hpre hwidth
  refine htrace.atValue hpre ?_
  exact (RatTrace.ask (P := OpWidth (4*C+2)) (q := .div negOne x.h)
    ⟨hneg.mono (by omega),hh.mono (by omega)⟩ rfl).atValue rfl (RatTrace.pure _)

end BlockFlow.Impl.BuildRat
