import BlockFlow.Impl.BuildWords.CapacityBatch
import BlockFlow.Impl.BuildRat.SourceWidth
import BlockFlow.Impl.Finite.RationalService

/-! The fixed-length batch has the exact capacity residual values of
the original rational builder. A sufficiently wide public cap covers
both sums and the terminal difference. -/

namespace BlockFlow.Impl.BuildWords.CapacityBatch
open Engine Engine.RationalWords BlockFlow.Gen BlockFlow.Spec
open BlockFlow.Impl.Finite.RationalService (width_fits)

variable {n m J L K : Nat}
variable (x : IpmIn ℚ n m J L K)

def rowHeader (e : Fin m) : Header := (encode (x.flow e), encode (x.slack e), encode (x.cap e))
def pack (C : Nat) : Env := (C,0,m,List.ofFn (rowHeader x))

def exactResidual (e : Fin m) : ℚ := x.flow e + x.slack e - x.cap e

theorem eval_residual (e : Fin m) : evalRat (l3a_resCap x e) = some (exactResidual x e) := by
  simp [l3a_resCap,l3a_add,l3a_sub,replyRat,exactResidual]

private theorem row_read (C : Nat) (e : Fin m) :
    RowBatch.header (pack x C) e.val = rowHeader x e := by
  simp [RowBatch.header,pack,Coordinates.read,e.isLt]

theorem row_exact {P D W C : Nat} (h : BuildRat.SourceWidth x P D W) (e : Fin m)
    (hc : 2^(10*W+6) ≤ C) :
    RowBatch.rowResult size term view post (pack x C) e.val =
      (1,encode (exactResidual x e)) := by
  let p := view (pack x C).2.1 (RowBatch.header (pack x C) e.val)
  let ref (i : Nat) : Words := if i = 0 then zero else if i = 1 then encode (x.flow e)
    else encode (x.flow e+x.slack e)
  have hW : 2^W ≤ C := (Nat.pow_le_pow_right (by decide) (by omega)).trans hc
  have hS : 2^(4*W+2) ≤ C := (Nat.pow_le_pow_right (by decide) (by omega)).trans hc
  have hw := (h.flow_width e).add (h.slack_width e)
  have hs : RatWidth (4*W+2) (x.flow e+x.slack e) := hw.mono (by omega)
  have ha := Guard.within_of_fits (width_fits (h.flow_width e)) hW
  have hb := Guard.within_of_fits (width_fits (h.slack_width e)) hW
  have hz := Guard.within_of_fits (width_fits hs) hS
  have hp (i : Nat) : Guard.within C (ref i) := by
    unfold ref
    split
    · exact Guard.zero_within C
    · split <;> assumption
  have ht (i : Nat) (hi : i < size p) : Guard.within C (term p i).2 := by
    dsimp only [p]
    rw [row_read x]
    unfold term view rowHeader
    split <;> assumption
  have hreply (i : Nat) (hi : i < size p) :
      Service.reply ((term p i).1,ref i,(term p i).2) = Service.scalar (ref (i+1)) := by
    have hi' : i < 2 := hi
    interval_cases i <;> simp [p,row_read,term,view,rowHeader,ref,Service.reply,
      show zero = encode 0 from rfl,add_encode]
  have hf := IndexFold.output_exact size term ((C,p),(1,zero)) ref rfl (fun i _ => hp i) ht hreply
  have hf' : IndexFold.output size term ((C,p),(1,zero)) = (1,encode (x.flow e+x.slack e)) := by
    rw [hf]; rfl
  have hbnd : RatWidth (10*W+6) (exactResidual x e) := by
    exact (hs.sub (h.cap_width e)).mono (by omega)
  have hy := Guard.within_of_fits (width_fits hbnd) hc
  have hc' := Guard.within_of_fits (width_fits (h.cap_width e)) hW
  have hr : Service.reply (2,encode (x.flow e+x.slack e),encode (x.cap e)) =
      Service.scalar (encode (exactResidual x e)) := by simp [Service.reply,sub_encode,exactResidual]
  have hg : Guard.run (C,2,encode (x.flow e+x.slack e),encode (x.cap e)) =
      Service.scalar (encode (exactResidual x e)) := by
    rw [Guard.run_exact hz hc' (by rw [hr]; exact hy),hr]
  unfold RowBatch.rowResult
  change (min (IndexFold.output size term ((C,p),(1,zero))).1
      (Guard.run (C,post (RowBatch.header (pack x C) e.val)
        (IndexFold.output size term ((C,p),(1,zero))).2)).1,
      (Guard.run (C,post (RowBatch.header (pack x C) e.val)
        (IndexFold.output size term ((C,p),(1,zero))).2)).2.1) = _
  rw [hf',row_read x]
  change (min 1 (Guard.run (C,2,encode (x.flow e+x.slack e),encode (x.cap e))).1,
    (Guard.run (C,2,encode (x.flow e+x.slack e),encode (x.cap e))).2.1) = _
  rw [hg]
  rfl

theorem build_exact {P D W C : Nat} (h : BuildRat.SourceWidth x P D W)
    (hc : 2^(10*W+6) ≤ C) :
    (build (pack x C)).2 = List.ofFn (fun e : Fin m => (1,encode (exactResidual x e))) := by
  unfold build RowBatch.build
  rw [RowBatch.output_rows _ _ _ _ _ (by simp [RowBatch.allocated])]
  apply List.ext_getElem
  · simp [RowBatch.allocated,pack]
  · intro i h₁ h₂
    let e : Fin m := ⟨i,by simpa using h₂⟩
    simpa [RowBatch.allocated,pack,e] using row_exact x h e hc

end BlockFlow.Impl.BuildWords.CapacityBatch
