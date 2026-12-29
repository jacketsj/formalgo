import BlockFlow.Impl.BuildWords.LoadBatch
import BlockFlow.Impl.BuildRat.ResidualWidthTrace
import Engine.Segments

/-! Group residuals use one immutable flow table and stored membership
segments. The common primal denominator bounds every partial sum.
The finite result is exactly the original rational builder result when
the source has integral unit load coefficients. -/

namespace BlockFlow.Impl.BuildWords.LoadBatch
open Engine Engine.RationalWords BlockFlow.Gen BlockFlow.Spec
open BlockFlow.Impl.Finite.RationalService (width_fits)

variable {n m J L K : Nat}
variable (x : IpmIn ℚ n m J L K)

def keyRows : List (List Nat) := List.ofFn (fun j : Fin J => (x.members j).map Fin.val)
def segments : List Nat × List Nat := Segments.encode (keyRows x)
def flowTable : List Words := List.ofFn (fun e : Fin m => encode (x.flow e))
def rowHeader (j : Fin J) : Header :=
  (Segments.start (segments x) j.val, (x.members j).length, encode (x.load j))
def pack (C : Nat) : Env := (C,(flowTable x,(segments x).2),J,List.ofFn (rowHeader x))

private theorem row_read (C : Nat) (j : Fin J) :
    RowBatch.header (pack x C) j.val = rowHeader x j := by
  simp [RowBatch.header,pack,Coordinates.read,j.isLt]

private theorem row_keys (j : Fin J) : (keyRows x)[j.val]'(by simp [keyRows,j.isLt]) =
    (x.members j).map Fin.val := by simp [keyRows]

private theorem row_size (C : Nat) (j : Fin J) :
    size (view (pack x C).2.1 (RowBatch.header (pack x C) j.val)) = (x.members j).length := by
  rw [row_read x]
  have hlt : j.val < (keyRows x).length := by simp [keyRows]
  have hstop := Segments.stop_le_payload (xs := keyRows x) hlt
  have he := Segments.stop_eq_start_add (xs := keyRows x) hlt
  rw [row_keys,List.length_map] at he
  change Segments.stop (segments x) j.val ≤ (segments x).2.length at hstop
  change Segments.stop (segments x) j.val = Segments.start (segments x) j.val + _ at he
  change min (x.members j).length ((segments x).2.length - Segments.start (segments x) j.val) = _
  exact min_eq_left (by omega)

private theorem term_eq (C : Nat) (j : Fin J) (i : Nat) (hi : i < (x.members j).length) :
    term (view (pack x C).2.1 (RowBatch.header (pack x C) j.val)) i =
      (1, encode (x.flow ((x.members j).reverse[i]'(by simpa using hi)))) := by
  let k := (x.members j).length-1-i
  have hk : k < (x.members j).length := by unfold k; omega
  have hlt : j.val < (keyRows x).length := by simp [keyRows]
  have hsize : Segments.size (segments x) j.val = (x.members j).length := by
    rw [segments,Segments.size_encode hlt,row_keys]
    simp
  have hg := Segments.get_encode (xs := keyRows x) hlt (j := k) (by simpa [row_keys] using hk)
  simp only [row_keys,List.getElem_map] at hg
  unfold Segments.get at hg
  change (if k < Segments.size (segments x) j.val then
    ((segments x).2[Segments.start (segments x) j.val + k]?).getD default else default) = _ at hg
  rw [hsize,if_pos hk] at hg
  rw [List.getElem_reverse]
  unfold term
  rw [row_size x, row_read x]
  change (1, Coordinates.read (flowTable x) (Coordinates.read (segments x).2
    (Segments.start (segments x) j.val + k))) = (1, encode (x.flow (x.members j)[k]))
  rw [show Coordinates.read (segments x).2 (Segments.start (segments x) j.val+k) =
    (x.members j)[k].val from hg]
  simp [flowTable, Coordinates.read, ((x.members j)[k]).isLt]

def partialSum (es : List (Fin m)) (i : Nat) : ℚ := (es.reverse.take i |>.map x.flow).sum

private theorem sum_width {P D W : Nat} (h : BuildRat.SourceWidth x P D W)
    (es : List (Fin m)) (hlen : es.length ≤ 2^W) (i : Nat) :
    RatWidth (3*W+1) (partialSum x es i) := by
  have hsize : (es.reverse.take i |>.map x.flow).length ≤ 2^W := by
    simp only [List.length_map,List.length_take,List.length_reverse]
    exact (min_le_right _ _).trans hlen
  have hp := list_sum_width h.grid_pos h.grid_le hsize (u := W)
    (fun q hq => by obtain ⟨e,_,rfl⟩ := List.mem_map.mp hq; exact h.flow_den e)
    (fun q hq => by obtain ⟨e,_,rfl⟩ := List.mem_map.mp hq; exact (h.flow_width e).abs_le)
  exact hp.mono (by omega)

private theorem partialSum_succ (es : List (Fin m)) (i : Nat) (hi : i < es.length) :
    partialSum x es (i+1) = partialSum x es i + x.flow (es.reverse[i]'(by simpa using hi)) := by
  unfold partialSum
  rw [List.take_succ_eq_append_getElem (by simpa using hi),List.map_append,List.sum_append]
  simp

private theorem partialSum_final (es : List (Fin m)) : partialSum x es es.length = (es.map x.flow).sum := by
  unfold partialSum
  rw [show es.length = es.reverse.length by simp,List.take_length,List.map_reverse,List.sum_reverse]

def exactResidual (j : Fin J) : ℚ := x.load j - ((x.members j).map x.flow).sum

theorem eval_residual {P D W : Nat} (h : BuildRat.SourceWidth x P D W) (j : Fin J) :
    evalRat (l3a_resLoadVertex x 0 j) = some (exactResidual x j) := by
  rw [l3a_resLoadVertex,evalRat_bind,BuildRat.eval_members h]
  simp [exactResidual,l3a_sub,replyRat]

private theorem residual_width {P D W : Nat} (h : BuildRat.SourceWidth x P D W) (j : Fin J)
    (hlen : (x.members j).length ≤ 2^W) : RatWidth (8*W+4) (exactResidual x j) := by
  have hs := sum_width x h (x.members j) hlen (x.members j).length
  rw [partialSum_final] at hs
  exact ((h.load_width j).sub hs).mono (by omega)

theorem row_exact {P D W C : Nat} (h : BuildRat.SourceWidth x P D W) (j : Fin J)
    (hlen : (x.members j).length ≤ 2^W) (hc : 2^(8*W+4) ≤ C) :
    RowBatch.rowResult size term view post (pack x C) j.val = (1,encode (exactResidual x j)) := by
  let p := view (pack x C).2.1 (RowBatch.header (pack x C) j.val)
  let ref (i : Nat) : Words := encode (partialSum x (x.members j) i)
  have hsmall : 2^(3*W+1) ≤ C := (Nat.pow_le_pow_right (by decide) (by omega)).trans hc
  have hW : 2^W ≤ C := (Nat.pow_le_pow_right (by decide) (by omega)).trans hc
  have hp (i : Nat) : Guard.within C (ref i) :=
    Guard.within_of_fits (width_fits (sum_width x h (x.members j) hlen i)) hsmall
  have hsize : size p = (x.members j).length := row_size x C j
  have ht (i : Nat) (hi : i < size p) : Guard.within C (term p i).2 := by
    have hi' : i < (x.members j).length := by simpa [hsize] using hi
    dsimp only [p]
    rw [term_eq x C j i hi']
    exact Guard.within_of_fits (width_fits (h.flow_width _)) hW
  have hreply (i : Nat) (hi : i < size p) :
      Service.reply ((term p i).1,ref i,(term p i).2) = Service.scalar (ref (i+1)) := by
    have hi' : i < (x.members j).length := by simpa [hsize] using hi
    dsimp only [p,ref]
    rw [term_eq x C j i hi']
    simp [Service.reply,add_encode,partialSum_succ x _ i hi']
  have hf := IndexFold.output_exact size term ((C,p),(1,zero)) ref
    (by simp [ref,partialSum,show zero=encode 0 from rfl]) (fun i _ => hp i) ht hreply
  have hf' : IndexFold.output size term ((C,p),(1,zero)) =
      (1, encode ((x.members j).map x.flow).sum) := by
    rw [hf,hsize]
    dsimp only [ref]
    rw [partialSum_final]
  let s := ((x.members j).map x.flow).sum
  have hs := sum_width x h (x.members j) hlen (x.members j).length
  rw [partialSum_final] at hs
  have ha := Guard.within_of_fits (width_fits (h.load_width j)) hW
  have hb := Guard.within_of_fits (width_fits hs) hsmall
  have hy := Guard.within_of_fits (width_fits (residual_width x h j hlen)) hc
  have hr : Service.reply (2,encode (x.load j),encode s) = Service.scalar (encode (exactResidual x j)) := by
    simp [Service.reply,sub_encode,exactResidual,s]
  have hg : Guard.run (C,2,encode (x.load j),encode s) = Service.scalar (encode (exactResidual x j)) := by
    rw [Guard.run_exact ha hb (by rw [hr]; exact hy),hr]
  unfold RowBatch.rowResult
  change (min (IndexFold.output size term ((C,p),(1,zero))).1
      (Guard.run (C,post (RowBatch.header (pack x C) j.val)
        (IndexFold.output size term ((C,p),(1,zero))).2)).1,
      (Guard.run (C,post (RowBatch.header (pack x C) j.val)
        (IndexFold.output size term ((C,p),(1,zero))).2)).2.1) = _
  rw [hf',row_read x]
  change (min 1 (Guard.run (C,2,encode (x.load j),encode s)).1,
    (Guard.run (C,2,encode (x.load j),encode s)).2.1) = _
  rw [hg]
  rfl

theorem build_exact {P D W C : Nat} (h : BuildRat.SourceWidth x P D W)
    (hlen : ∀ j, (x.members j).length ≤ 2^W) (hc : 2^(8*W+4) ≤ C) :
    (build (pack x C)).2 = List.ofFn (fun j : Fin J => (1,encode (exactResidual x j))) := by
  unfold build RowBatch.build
  rw [RowBatch.output_rows _ _ _ _ _ (by simp [RowBatch.allocated])]
  apply List.ext_getElem
  · simp [RowBatch.allocated,pack]
  · intro i h₁ h₂
    let j : Fin J := ⟨i,by simpa using h₂⟩
    simpa [RowBatch.allocated,pack,j] using row_exact x h j (hlen j) hc

end BlockFlow.Impl.BuildWords.LoadBatch
