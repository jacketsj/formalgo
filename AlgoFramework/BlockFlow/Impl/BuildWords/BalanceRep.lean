import BlockFlow.Impl.BuildWords.BalanceView
import BlockFlow.Impl.BuildRat.SourceWidth
import BlockFlow.Impl.Finite.RationalService
import BlockFlow.Gen.RatListWidth

/-! A physical incidence segment represents the original rational builder
row. The graph table is shared, so this representation permits arbitrary
contiguous segments of one incidence array. Width is checked on every
mathematical partial sum using the common primal grid. -/

namespace BlockFlow.Impl.BuildWords.Balance
open BlockFlow.Spec BlockFlow.Gen Engine.RationalWords

open BlockFlow.Impl.Finite.RationalService (width_fits)

variable {n m J L K : Nat}

variable (x : IpmIn ℚ n m J L K)

def edgeRecord (e : Fin m) : Edge := ((x.tail e).val, (x.head e).val, encode (x.flow e))
def edgeTable : List Edge := List.ofFn (edgeRecord x)

theorem read_edgeTable (e : Fin m) : Engine.Coordinates.read (edgeTable x) e.val = edgeRecord x e := by
  simp [edgeTable, Engine.Coordinates.read, e.isLt]

def sourceTerm (v : Fin n) (e : Fin m) : ℚ :=
  if x.head e = v then if x.tail e = v then 0 else x.flow e
  else if x.tail e = v then -x.flow e else 0

def sourceTag (v : Fin n) (e : Fin m) : Nat × Words :=
  if x.head e = v then if x.tail e = v then (1, zero) else (1, encode (x.flow e))
  else if x.tail e = v then (2, encode (x.flow e)) else (1, zero)

structure Rep (p : View) (v : Fin n) (es : List (Fin m)) : Prop where
  vertex : p.1 = v.val
  edgeTable : p.2.2.2.1 = edgeTable x
  length : size p = es.length
  keys : ∀ i (hi : i < es.length), Engine.Coordinates.read p.2.2.2.2 (p.2.1+i) = es[i].val

/-- A local row packing is a simple special case of the shared segment
representation. The reusable theorem below also allows a nonzero start. -/
def rowView (v : Fin n) (es : List (Fin m)) : View :=
  (v.val, 0, es.length, edgeTable x, es.map Fin.val)

theorem rowView_rep (v : Fin n) (es : List (Fin m)) : Rep x (rowView x v es) v es where
  vertex := rfl
  edgeTable := rfl
  length := by simp [rowView,size]
  keys i hi := by simp [rowView, Engine.Coordinates.read, hi]

theorem term_eq {p : View} {v : Fin n} {es : List (Fin m)}
    (h : Rep x p v es) (i : Nat) (hi : i < es.length) :
    term p i = sourceTag x v (es.reverse[i]'(by simpa using hi)) := by
  have hk : es.length - 1 - i < es.length := by omega
  have hr := h.keys (es.length-1-i) hk
  have he : edgeAt p i = edgeRecord x es[es.length-1-i] := by
    unfold edgeAt
    rw [h.length, hr, h.edgeTable, read_edgeTable]
  rw [List.getElem_reverse]
  unfold term sourceTag edgeRecord at *
  rw [he,h.vertex]
  simp [Fin.ext_iff]

theorem sourceTag_reply (v : Fin n) (e : Fin m) (r : ℚ) :
    Service.reply ((sourceTag x v e).1, encode r, (sourceTag x v e).2) =
      Service.scalar (encode (r + sourceTerm x v e)) := by
  unfold sourceTag sourceTerm
  by_cases hh : x.head e = v <;> by_cases ht : x.tail e = v <;>
    simp [hh, ht, Service.reply, add_encode, sub_encode, show zero = encode 0 from rfl, sub_eq_add_neg]

private theorem sourceTag_within {P D W C : Nat} (h : BuildRat.SourceWidth x P D W)
    (hc : 2^W ≤ C) (v : Fin n) (e : Fin m) : Guard.within C (sourceTag x v e).2 := by
  have hw := Guard.within_of_fits (width_fits (h.flow_width e)) hc
  unfold sourceTag
  split <;> split <;> first | exact Guard.zero_within C | exact hw

private theorem sourceTerm_denom {P D W : Nat} (h : BuildRat.SourceWidth x P D W)
    (v : Fin n) (e : Fin m) : Denom P (sourceTerm x v e) := by
  unfold sourceTerm
  split <;> split <;> first | exact Denom.zero P | exact h.flow_den e

private theorem sourceTerm_abs {P D W : Nat} (h : BuildRat.SourceWidth x P D W)
    (v : Fin n) (e : Fin m) : |sourceTerm x v e| ≤ (2^W : Nat) := by
  have hw := (h.flow_width e).abs_le
  unfold sourceTerm
  split <;> split <;> first | exact hw | simpa only [abs_neg] using hw | simp

def partialSum (v : Fin n) (es : List (Fin m)) (i : Nat) : ℚ :=
  (es.reverse.take i |>.map (sourceTerm x v)).sum

theorem prefix_width {P D W : Nat} (h : BuildRat.SourceWidth x P D W)
    (v : Fin n) (es : List (Fin m)) (hlen : es.length ≤ 2^W) (i : Nat) :
    RatWidth (3*W+1) (partialSum x v es i) := by
  have hsize : (es.reverse.take i |>.map (sourceTerm x v)).length ≤ 2^W := by
    simp only [List.length_map, List.length_take, List.length_reverse]
    exact (min_le_right _ _).trans hlen
  have hp := list_sum_width h.grid_pos h.grid_le hsize
    (u := W) (fun q hq => by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hq
      exact sourceTerm_denom x h v e)
    (fun q hq => by obtain ⟨e, _, rfl⟩ := List.mem_map.mp hq; exact sourceTerm_abs x h v e)
  exact hp.mono (by omega)

theorem prefix_succ (v : Fin n) (es : List (Fin m)) (i : Nat) (hi : i < es.length) :
    partialSum x v es (i+1) = partialSum x v es i + sourceTerm x v (es.reverse[i]'(by simpa using hi)) := by
  unfold partialSum
  rw [List.take_succ_eq_append_getElem (by simpa using hi),List.map_append,List.sum_append]
  simp

/-- The source builder computes this exact tail-first sum, independently
of machine packing and before the terminal demand subtraction. -/
theorem eval_inflow (v : Fin n) (es : List (Fin m)) :
    evalRat (l3a_sumInflowList x v 0 es) = some ((es.map (sourceTerm x v)).sum) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [l3a_sumInflowList,evalRat_bind,ih]
    simp only [Option.bind_some,List.map_cons,List.sum_cons]
    by_cases hh : x.head e = v <;> by_cases ht : x.tail e = v <;>
      simp [hh,ht,sourceTerm,l3a_add,l3a_sub,replyRat,sub_eq_add_neg] ; ring

theorem prefix_final (v : Fin n) (es : List (Fin m)) :
    partialSum x v es es.length = (es.map (sourceTerm x v)).sum := by
  unfold partialSum
  rw [show es.length = es.reverse.length by simp, List.take_length, List.map_reverse, List.sum_reverse]

/-- Every guard succeeds at a sufficiently wide public cap. The final
finite word is the exact rational result of the original builder scan. -/
theorem inflow_exact {P D W C : Nat} {p : View} {v : Fin n} {es : List (Fin m)}
    (h : BuildRat.SourceWidth x P D W) (hr : Rep x p v es)
    (hlen : es.length ≤ 2^W) (hc : 2^(3*W+1) ≤ C) :
    inflow ((C,p),(1,zero)) = (1, encode ((es.map (sourceTerm x v)).sum)) := by
  let ref (i : Nat) : Words := encode (partialSum x v es i)
  have hp (i : Nat) : Guard.within C (ref i) := Guard.within_of_fits
    (width_fits (prefix_width x h v es hlen i)) hc
  have hC : 2^W ≤ C := (Nat.pow_le_pow_right (by decide) (by omega)).trans hc
  have ht (i : Nat) (hi : i < size p) : Guard.within C (term p i).2 := by
    have hi' : i < es.length := by simpa [hr.length] using hi
    rw [term_eq x hr i hi']
    exact sourceTag_within x h hC v _
  have hreply (i : Nat) (hi : i < size p) :
      Service.reply ((term p i).1,ref i,(term p i).2) = Service.scalar (ref (i+1)) := by
    have hi' : i < es.length := by simpa [hr.length] using hi
    rw [term_eq x hr i hi']
    dsimp only [ref]
    rw [sourceTag_reply,prefix_succ x v es i hi']
  have hf := IndexFold.output_exact size term ((C,p),(1,zero)) ref
    (by simp [ref,partialSum,zero,encode,MachineKit.Signed.domain_encode,
      MachineKit.Signed.pos,MachineKit.Signed.neg]) (fun i _ => hp i) ht hreply
  rw [inflow,hf]
  change (1, ref (size p)) = _
  rw [hr.length]
  dsimp only [ref]
  rw [prefix_final]

end BlockFlow.Impl.BuildWords.Balance
