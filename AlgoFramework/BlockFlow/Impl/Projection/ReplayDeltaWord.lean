import Engine.RationalReplayDelta
import BlockFlow.Impl.Projection.RationalStepBound
import BlockFlow.Impl.Finite.RationalService

/-! # Exact word deltas from the old normalized projection

A row's guarded arithmetic receives only the two old normalized
coordinates and the edge amount. The output is the canonical
encoding of the original normalizedStep delta. Its intermediate
magnitude uses the established common-grid proof.
-/

namespace BlockFlow.Impl.Projection.ReplayWords

open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen

variable {n : Nat}

def delta (p : Fin n → ℚ) (e : Edge ℚ n) : ℚ :=
  (e.amount/2)*(p e.head-p e.tail)

def edgeWords (e : Edge ℚ n) : ReplayDelta.Edge :=
  (e.tail.val,e.head.val,encode e.amount)

def env (C : Nat) (p : Fin n → ℚ) (es : List (Edge ℚ n)) :
    RowBatch.Env (List Words) ReplayDelta.Edge :=
  (C,List.ofFn (encode ∘ p),es.length,es.map edgeWords)

def input (C : Nat) (p : Fin n → ℚ) (es : List (Edge ℚ n)) : ReplayDelta.Input :=
  (env C p es,List.replicate es.length (1,zero))

private theorem read_coord (p : Fin n → ℚ) (v : Fin n) :
    ReplayDelta.read (List.ofFn (encode ∘ p)) v.val = encode (p v) := by
  simp [ReplayDelta.read,List.getElem?_ofFn,v.isLt]

private theorem within_width {w : Nat} {a : ℚ} (h : RatWidth w a) :
    Guard.within (2^(w+1)) (encode a) :=
  Guard.within_of_fits (Finite.RationalService.width_fits h)
    (Nat.pow_le_pow_right (by decide) (by omega))

-- Sketch: The raw half-amount doubles only its denominator,
-- requiring one extra input bit before canonical reduction.
theorem halfRaw_within {w : Nat} {a : ℚ} (h : RatWidth w a) :
    Guard.within (2^(w+1)) (ReplayDelta.halfRaw (encode a)) := by
  apply Guard.within_of_fits (w := w+1) _ le_rfl
  have hfit := Finite.RationalService.width_fits h
  refine ⟨hfit.num.trans (Nat.pow_le_pow_right (by decide) (by omega)),?_⟩
  change 2*(encode a).2 ≤ 2^(w+1)
  rw [pow_succ,Nat.mul_comm]
  exact Nat.mul_le_mul_right 2 hfit.den

-- Sketch: The inner two-term reduction has exact prefixes zero,
-- head coordinate, and head-minus-tail. Its final guarded
-- product uses the raw half-amount and returns the desired delta.
theorem row_exact {w : Nat} (p : Fin n → ℚ) (es : List (Edge ℚ n)) (i : Nat)
    (hi : i < es.length)
    (hhead : RatWidth w (p es[i].head)) (htail : RatWidth w (p es[i].tail))
    (hsub : RatWidth w (p es[i].head-p es[i].tail))
    (ha : RatWidth w es[i].amount) (hdelta : RatWidth w (delta p es[i])) :
    RowBatch.rowResult ReplayDelta.size ReplayDelta.term ReplayDelta.view ReplayDelta.post
      (env (2^(w+1)) p es) i = (1,encode (delta p es[i])) := by
  let e := es[i]
  let C := 2^(w+1)
  let v := ReplayDelta.view (List.ofFn (encode ∘ p)) (edgeWords e)
  let ref (j : Nat) : Words :=
    if j = 0 then zero else if j = 1 then encode (p e.head) else encode (p e.head-p e.tail)
  have hrow : RowBatch.header (env C p es) i = edgeWords e := by
    have hm : i < (es.map edgeWords).length := by simpa using hi
    simp [RowBatch.header,env,Coordinates.read,List.getElem?_eq_getElem hm,e]
  have hterm0 : ReplayDelta.term v 0 = (1,encode (p e.head)) := by
    simp [v,ReplayDelta.term,ReplayDelta.view,edgeWords,read_coord]
  have hterm1 : ReplayDelta.term v 1 = (2,encode (p e.tail)) := by
    simp [v,ReplayDelta.term,ReplayDelta.view,edgeWords,read_coord]
  have hprefix (j : Nat) (hj : j ≤ ReplayDelta.size v) : Guard.within C (ref j) := by
    unfold ReplayDelta.size at hj
    interval_cases j
    · exact Guard.zero_within _
    · simpa [ref,C] using within_width hhead
    · simpa [ref,C] using within_width hsub
  have hterms (j : Nat) (hj : j < ReplayDelta.size v) :
      Guard.within C (ReplayDelta.term v j).2 := by
    unfold ReplayDelta.size at hj
    interval_cases j
    · rw [hterm0]; exact within_width hhead
    · rw [hterm1]; exact within_width htail
  have hreplies (j : Nat) (hj : j < ReplayDelta.size v) :
      Service.reply ((ReplayDelta.term v j).1,ref j,(ReplayDelta.term v j).2) =
        Service.scalar (ref (j+1)) := by
    unfold ReplayDelta.size at hj
    interval_cases j
    · rw [hterm0]
      change Service.scalar (add (zero,encode (p e.head))) =
        Service.scalar (encode (p e.head))
      rw [show zero = encode (0:ℚ) from rfl,add_encode,zero_add]
    · rw [hterm1]
      change Service.scalar (sub (encode (p e.head),encode (p e.tail))) =
        Service.scalar (encode (p e.head-p e.tail))
      rw [sub_encode]
  have hfold := IndexFold.output_exact ReplayDelta.size ReplayDelta.term ((C,v),(1,zero))
    ref rfl hprefix hterms hreplies
  have hfold' : IndexFold.output ReplayDelta.size ReplayDelta.term ((C,v),(1,zero)) =
      (1,encode (p e.head-p e.tail)) := hfold
  unfold RowBatch.rowResult RowBatch.rowInput
  rw [hrow]
  let r := IndexFold.output ReplayDelta.size ReplayDelta.term ((C,v),(1,zero))
  change (min r.1 (Guard.run (C,ReplayDelta.post (edgeWords e) r.2)).1,
    (Guard.run (C,ReplayDelta.post (edgeWords e) r.2)).2.1) = _
  have hrr : r = (1,encode (p e.head-p e.tail)) := hfold'
  rw [hrr]
  simp only [ReplayDelta.post,edgeWords]
  have hs : Service.reply (3,encode (p e.head-p e.tail),ReplayDelta.halfRaw (encode e.amount)) =
      Service.scalar (encode (delta p e)) := by
    unfold Service.reply
    simp only [show (3:Nat) ≠ 0 by decide,show (3:Nat) ≠ 1 by decide,
      show (3:Nat) ≠ 2 by decide,if_false,if_true]
    rw [ReplayDelta.mul_half_encode,delta,mul_comm]
  have hg := Guard.run_exact
    (x := (C,3,encode (p e.head-p e.tail),ReplayDelta.halfRaw (encode e.amount)))
    (within_width hsub) (halfRaw_within ha) (by rw [hs]; exact within_width hdelta)
  rw [hg,hs]
  rfl

end BlockFlow.Impl.Projection.ReplayWords
