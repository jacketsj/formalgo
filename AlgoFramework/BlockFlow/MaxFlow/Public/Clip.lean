import BlockFlow.MaxFlow.Public.ReadParse
import BlockFlow.MaxFlow.Public.Measure
import BlockFlow.MaxFlow.Public.Cut
import BlockFlow.MaxFlow.Return.Spec

/-! # Clipping the returned words

The public output limit contains every accepted flow value and
edge coordinate. Clipping the sparse marks preserves nonzero
entries, and clipping an out-of-range label cannot create an
original vertex label. Thus the decoded certificate is unchanged.
-/
namespace BlockFlow.MaxFlow.Public

-- Sketch: On missing coordinates both the old reading and the
-- clipped reading are zero.
private theorem clip_getD (c : ℕ) (xs : List ℕ) (i : ℕ) :
    (xs.map (min c)).getD i 0 = min c (xs.getD i 0) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases xs[i]? <;> simp

-- Sketch: A positive cap preserves the mark test. The cap is at
-- least n, so a selected original label, which is less than n,
-- is preserved in both directions.
private theorem clip_side (P : Input) (c : ℕ) (hc : P.n ≤ c) (hp : 0 < c)
    (marks labels : List ℕ) :
    Return.side P (marks.map (min c)) (labels.map (min c)) = Return.side P marks labels := by
  ext v
  simp only [Return.side, Finset.mem_filter, Finset.mem_univ, true_and, clip_getD]
  have hv := v.isLt
  constructor
  · rintro ⟨i, hm, hl⟩
    refine ⟨⟨i.val, by simpa using i.isLt⟩, ?_, ?_⟩
    · change marks.getD i.val 0 ≠ 0
      omega
    · change labels.getD i.val 0 = v.val
      omega
  · rintro ⟨i, hm, hl⟩
    refine ⟨⟨i.val, by simp⟩, ?_, ?_⟩
    · change min c (marks.getD i.val 0) ≠ 0
      omega
    · change min c (labels.getD i.val 0) = v.val
      omega

-- Sketch: The acceptance flag is one exactly on the same inputs.
-- For an accepted proposal, use its certified capacity and value
-- bounds, then apply the sparse mark/label interpretation lemma.
theorem clip_result (P : Input) (z : ℕ × List ℕ) :
    let y := Return.run (Check.graph P,z)
    Return.result P (Read.clipped (limit P) y) = Return.result P y := by
  let y := Return.run (Check.graph P,z)
  change Return.result P (Read.clipped (limit P) y) = Return.result P y
  have hc : 2 ≤ limit P := by unfold limit; omega
  have hn : P.n ≤ limit P := by unfold limit; omega
  have hsum : P.capSum ≤ limit P := by unfold limit; omega
  have hmax : P.capMax ≤ limit P := by unfold limit; omega
  have hflag : (Read.clipped (limit P) y).1 = 1 ↔ y.1 = 1 := by
    change min (limit P) y.1 = 1 ↔ y.1 = 1
    omega
  unfold Return.result
  by_cases h : y.1 = 1
  · rw [if_pos (hflag.mpr h), if_pos h]
    have hs : P.MaxFlowSolved (Return.answer P y) := Return.sound P z h
    have hval := P.value_le_capSum hs.1.1
    rw [hs.2.1] at hval
    have hv : y.2.1 ≤ limit P := by
      have hb : (Return.answer P y).value ≤ P.capSum := by exact_mod_cast hval
      exact hb.trans hsum
    have hf (e : Fin P.m) : y.2.2.1.getD e.val 0 ≤ limit P :=
      (hs.1.1.1 e).trans ((P.cap_le_capMax e).trans hmax)
    have hf' : (fun e : Fin P.m => (y.2.2.1.map (min (limit P))).getD e.val 0) =
        (fun e : Fin P.m => y.2.2.1.getD e.val 0) := by
      funext e
      rw [clip_getD, min_eq_right (hf e)]
    change some (Input.MaxFlowResult.mk (min (limit P) y.2.1)
      (fun e => (y.2.2.1.map (min (limit P))).getD e.val 0)
      (Return.side P (y.2.2.2.1.map (min (limit P))) (y.2.2.2.2.map (min (limit P))))) =
      some (Input.MaxFlowResult.mk y.2.1 (fun e => y.2.2.1.getD e.val 0)
      (Return.side P y.2.2.2.1 y.2.2.2.2))
    rw [min_eq_right hv, hf', clip_side P (limit P) hn (by omega)]
  · rw [if_neg (fun h' => h (hflag.mp h')), if_neg h]

-- Sketch: Each of the three arrays is mapped entry by entry, so
-- its original allocated length is preserved.
theorem clip_shape (P : Input) (y : Return.Output) (h : Return.Shape P y) :
    Return.Shape P (Read.clipped (limit P) y) := by
  simpa [Return.Shape, Read.clipped] using h

end BlockFlow.MaxFlow.Public
