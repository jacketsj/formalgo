import BlockFlow.Impl.Projection.HistoryReplayExact
import Engine.RationalHistoryGuard
import Engine.RationalHistoryStoreExact

/-! A guarded commit represents exactly one more source matching when
its occupied records already fit the public guard. Earlier replay rows
remain verbatim, and the new row has precisely the source sparse clip.
-/
namespace BlockFlow.Impl.Projection.HistoryWords
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx
open HistoryReplay

variable {n : Nat}

-- Sketch: Every field is already no larger than the declared cap.
-- The componentwise guard therefore preserves the canonical record.
theorem clip_const (C : Nat) (e : Edge ℚ n) (hu : e.tail.val≤C) (hv : e.head.val≤C)
    (hnum : (encode e.amount).1.1≤C ∧ (encode e.amount).1.2≤C ∧ (encode e.amount).2≤C) :
    clip C (ReplayWords.edgeWords e)=ReplayWords.edgeWords e := by
  simp [clip,ReplayWords.edgeWords,min_eq_right hu,min_eq_right hv,min_eq_right hnum.1,min_eq_right hnum.2.1,min_eq_right hnum.2.2]

-- Sketch: Apply the exact old/new interval observations to the
-- physically guarded prefix, then identify it with the source take.
theorem guarded_rep {p : Env} {d : Fin n → ℚ} {hs : List (List (Edge ℚ n))} (h : Rep p d hs)
    (es : List (Edge ℚ n)) (hcap : ∀ e∈es, clip (cap p) (ReplayWords.edgeWords e)=ReplayWords.edgeWords e)
    (hroom : stride p*rounds p+min (stride p) es.length≤(history p).length)
    (hslot : rounds p<(counts p).length) :
    Rep (guarded (p,es.map ReplayWords.edgeWords)) d (hs++[es.take (stride p)]) := by
  let x : CommitInput := (p,es.map ReplayWords.edgeWords)
  have hg : guardRows x=(es.take (stride p)).map ReplayWords.edgeWords := by
    rw [guardRows_exact x (fun a ha => by obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha; exact hcap e he)]
    simp [x,List.map_take]
  let y : CommitInput := (p,guardRows x)
  have hlen : (guardRows x).length≤ stride p := by simp [hg]
  have hroom' : stride y.1*rounds y.1+commitLength y≤(history y.1).length := by
    change stride p*rounds p+min (stride p) (guardRows x).length≤(history p).length
    rw [hg,List.length_map,List.length_take]
    omega
  refine ⟨h.vertices,h.degree,?_,?_⟩
  · change rounds p+1=(hs++[es.take (stride p)]).length
    simp [h.count]
  · intro j hj
    by_cases hold : j<hs.length
    · change rows (commit y) j=((hs++[es.take (stride p)])[j]).map ReplayWords.edgeWords
      rw [commit_old y hroom' j (by simpa [y,h.count] using hold),List.getElem_append_left hold,h.records j hold]
    · have hj' : j=hs.length := by simp at hj; omega
      subst j
      change rows (commit y) hs.length=((hs++[es.take (stride p)])[hs.length]).map ReplayWords.edgeWords
      have he := commit_new y hroom' hslot
      change rows (commit y) (rounds p)=(guardRows x).take (stride p) at he
      rw [h.count] at he
      rw [he]
      rw [List.take_of_length_le hlen,hg]
      simp [h.count]
end BlockFlow.Impl.Projection.HistoryWords
