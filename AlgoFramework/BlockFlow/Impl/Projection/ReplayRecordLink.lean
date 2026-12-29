import BlockFlow.Impl.Projection.ReplayDeltaAllocated
import BlockFlow.Impl.CMGPrep.EndpointGraph
import BlockFlow.Spec.EvalRatGather
import Engine.RationalReplayPack

/-! # Endpoint record replay linked to the represented update

The precomputed delta for a matching edge depends only on the old
projection. Moving its calculation before the mutable accumulator
scan preserves each exact normalizedStep. The packed endpoint
records therefore yield the same intermediate rational vector.
-/

namespace BlockFlow.Impl.Projection.ReplayWords

open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx
open BlockFlow.Impl.CMGPrep.EndpointCells

variable {n : Nat}

def deltaRecord (p : Fin n → ℚ) (e : Edge ℚ n) : Record :=
  (e.tail.val,e.head.val,1,2,delta p e)

-- Sketch: The two precomputed delta writes are exactly the
-- final two arithmetic steps of the original normalized update.
theorem step_sim (p : Fin n → ℚ) (a : Vector ℚ n) (e : Edge ℚ n) :
    ∃ b, evalRat (normalizedStep p a e) = some b ∧
      applyRecord a.toList (deltaRecord p e) = b.toList := by
  let b := a.set e.tail.val (a[e.tail.val]+delta p e)
  let b' := b.set e.head.val (b[e.head.val]-delta p e)
  refine ⟨b',?_,?_⟩
  · simp only [normalizedStep,evalRat_bind,evalRat_ask,replyRat,Option.bind_some,
      evalRat_pure,b,b',delta]
  · unfold applyRecord firstUpdate secondUpdate deltaRecord
    rw [update_vector,update_vector]
    rfl

-- Sketch: Traverse equal edge orders and preserve the vector's
-- list view through the two endpoint updates per edge.
theorem fold_sim (p : Fin n → ℚ) (es : List (Edge ℚ n)) (a : Vector ℚ n) :
    ∃ b, evalRat (es.foldlM (normalizedStep p) a) = some b ∧
      (es.map (deltaRecord p)).foldl applyRecord a.toList = b.toList := by
  induction es generalizing a with
  | nil => exact ⟨a,rfl,rfl⟩
  | cons e es ih =>
    obtain ⟨b,hb,hs⟩ := step_sim p a e
    obtain ⟨out,ho,hs'⟩ := ih b
    refine ⟨out,?_,?_⟩
    · rw [List.foldlM_cons,evalRat_bind,hb]
      exact ho
    · simp only [List.map_cons,List.foldl_cons,hs]
      exact hs'

-- Sketch: The base vector is the exact pointwise degree times
-- old coordinate. After the endpoint fold, dividing its entries
-- by their degrees and flooring is the original method.
theorem update_sim (D : Nat) (d p : Fin n → ℚ) (es : List (Edge ℚ n)) :
    ∃ b : Vector ℚ n,
      (es.map (deltaRecord p)).foldl applyRecord (List.ofFn (fun i => p i*d i)) = b.toList ∧
      evalRat (normalizedUpdateM (fun a => pure (gridFloorRat D a)) d p es) =
        some (fun i => gridFloorRat D (b[i.val]/d i)) := by
  let a := Vector.ofFn (fun i => p i*d i)
  obtain ⟨b,hb,hs⟩ := fold_sim p es a
  have hbase : evalRat (Method.gather (fun u => Method.ask (R := OpRet ℚ) (.mul (d u) (p u)))) =
      some (fun u => p u*d u) := evalRat_gather fun u => by
    change some (d u*p u) = some (p u*d u)
    rw [mul_comm]
  refine ⟨b,?_,?_⟩
  · simpa [a,Vector.toList_ofFn] using hs
  · unfold normalizedUpdateM
    rw [evalRat_bind,hbase]
    simp only [Option.bind_some,evalRat_bind]
    change (evalRat (es.foldlM (normalizedStep p) a)).bind _ = _
    rw [hb]
    apply evalRat_gather
    intro i
    change evalRat (Method.ask (R := OpRet ℚ) (.div b[i.val] (d i)) >>=
      fun x => pure (gridFloorRat D x)) = _
    rw [evalRat_bind,evalRat_ask,replyRat]
    rfl

-- Sketch: Every computed success flag equals one and its
-- packed record carries the matching's original endpoint pair.
theorem packed_deltas (p : Fin n → ℚ) (es : List (Edge ℚ n)) :
    ReplayPack.output (es.length,es.map edgeWords,es.map (fun e => (1,encode (delta p e)))) =
      ((es.map (deltaRecord p)).map pack,1) := by
  apply Prod.ext
  · apply List.ext_getElem
    · simp [ReplayPack.output,ReplayPack.records]
    · intro i hi hj
      have h : i < es.length := by simpa [ReplayPack.output,ReplayPack.records] using hi
      have hm : i < (es.map edgeWords).length := by simpa using h
      have hm' : i < (es.map (fun e => (1,encode (delta p e)))).length := by simpa using h
      simp [ReplayPack.output,ReplayPack.records,ReplayPack.entry,List.getElem?_eq_getElem hm,
        List.getElem?_eq_getElem hm',deltaRecord,pack,edgeWords]
  · change (es.map (fun e => (1,encode (delta p e)))).foldl (fun a row => min a row.1) 1 = _
    induction es with
    | nil => rfl
    | cons e es ih => simpa using ih

end BlockFlow.Impl.Projection.ReplayWords
