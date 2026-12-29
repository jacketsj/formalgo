import BlockFlow.Impl.BuildWords.BalanceBatch
import BlockFlow.Impl.BuildWords.BalanceRep
import Engine.Segments

/-! The shared balance batch returns the exact indexed builder
residuals. Source packing enumerates original graph fields and
incidences only. Cumulative offsets delimit those stored rows. -/

namespace BlockFlow.Impl.BuildWords.BalanceBatch
open Engine Engine.RationalWords BlockFlow.Gen BlockFlow.Spec
open BlockFlow.Impl.Finite.RationalService (width_fits)

variable {n m J L K : Nat}
variable (x : IpmIn ℚ n m J L K)

def keyRows : List (List Nat) := List.ofFn (fun v : Fin n => (x.inc v).map Fin.val)
def segments : List Nat × List Nat := Segments.encode (keyRows x)

def rowHeader (v : Fin n) : Header :=
  (v.val,Segments.start (segments x) v.val,(x.inc v).length,encode (x.sDemand v))

def pack (C : Nat) : Env :=
  (C, (Balance.edgeTable x,(segments x).2),n,List.ofFn (rowHeader x))

private theorem row_read (C : Nat) (v : Fin n) :
    RowBatch.header (pack x C) v.val = rowHeader x v := by
  simp [RowBatch.header,pack,Coordinates.read,v.isLt]

private theorem row_keys (v : Fin n) : (keyRows x)[v.val]'(by simp [keyRows,v.isLt]) =
    (x.inc v).map Fin.val := by simp [keyRows]

private theorem view_rep (C : Nat) (v : Fin n) :
    Balance.Rep x (view (pack x C).2.1 (RowBatch.header (pack x C) v.val)) v (x.inc v) := by
  have hlt : v.val < (keyRows x).length := by simpa [keyRows] using v.isLt
  rw [row_read x]
  have hsize : Segments.size (segments x) v.val = (x.inc v).length := by
    rw [segments,Segments.size_encode hlt,row_keys]
    simp
  have hstop := Segments.stop_le_payload (xs := keyRows x) hlt
  have he := Segments.stop_eq_start_add (xs := keyRows x) hlt
  change Segments.stop (segments x) v.val ≤ (segments x).2.length at hstop
  rw [row_keys,List.length_map] at he
  change Segments.stop (segments x) v.val = Segments.start (segments x) v.val + _ at he
  refine ⟨rfl,rfl,?_,?_⟩
  · change min (x.inc v).length ((segments x).2.length - Segments.start (segments x) v.val) = _
    exact min_eq_left (by omega)
  · intro i hi
    have hg := Segments.get_encode (xs := keyRows x) hlt (j := i) (by simpa [row_keys] using hi)
    simp only [row_keys,List.getElem_map] at hg
    unfold Segments.get at hg
    change (if i < Segments.size (segments x) v.val then
      ((segments x).2[Segments.start (segments x) v.val + i]?).getD default else default) = _ at hg
    rw [hsize,if_pos hi] at hg
    exact hg

def exactResidual (v : Fin n) : ℚ := ((x.inc v).map (Balance.sourceTerm x v)).sum - x.sDemand v

theorem eval_residual (v : Fin n) : evalRat (l3a_resBalVertex x 0 v) = some (exactResidual x v) := by
  rw [l3a_resBalVertex,evalRat_bind,Balance.eval_inflow]
  simp [exactResidual,l3a_sub,replyRat]

theorem residual_width {P D W : Nat} (h : BuildRat.SourceWidth x P D W) (v : Fin n)
    (hlen : (x.inc v).length ≤ 2^W) : RatWidth (8*W+4) (exactResidual x v) := by
  have hs := Balance.prefix_width x h v (x.inc v) hlen (x.inc v).length
  rw [Balance.prefix_final] at hs
  exact (hs.sub (h.demand_width v)).mono (by omega)

theorem row_exact {P D W C : Nat} (h : BuildRat.SourceWidth x P D W) (v : Fin n)
    (hlen : (x.inc v).length ≤ 2^W) (hc : 2^(8*W+4) ≤ C) :
    RowBatch.rowResult Balance.size Balance.term view post (pack x C) v.val =
      (1,encode (exactResidual x v)) := by
  let s := ((x.inc v).map (Balance.sourceTerm x v)).sum
  have hsmall : 2^(3*W+1) ≤ C := (Nat.pow_le_pow_right (by decide) (by omega)).trans hc
  have hi := Balance.inflow_exact x h (view_rep x C v) hlen hsmall
  have hs := Balance.prefix_width x h v (x.inc v) hlen (x.inc v).length
  rw [Balance.prefix_final] at hs
  have h₁ := Guard.within_of_fits (width_fits hs) hsmall
  have hD : 2^W ≤ C := (Nat.pow_le_pow_right (by decide) (by omega)).trans hc
  have h₂ := Guard.within_of_fits (width_fits (h.demand_width v)) hD
  have h₃ := Guard.within_of_fits (width_fits (residual_width x h v hlen)) hc
  have hr : Service.reply (2,encode s,encode (x.sDemand v)) = Service.scalar (encode (exactResidual x v)) := by
    simp [Service.reply,sub_encode,exactResidual,s]
  have hg : Guard.run (C,2,encode s,encode (x.sDemand v)) = Service.scalar (encode (exactResidual x v)) := by
    rw [Guard.run_exact h₁ h₂ (by rw [hr]; exact h₃),hr]
  unfold RowBatch.rowResult
  change (min (Balance.inflow ((C,view (pack x C).2.1 (RowBatch.header (pack x C) v.val)),(1,zero))).1
      (Guard.run (C,post (RowBatch.header (pack x C) v.val)
        (Balance.inflow ((C,view (pack x C).2.1 (RowBatch.header (pack x C) v.val)),(1,zero))).2)).1,
      (Guard.run (C,post (RowBatch.header (pack x C) v.val)
        (Balance.inflow ((C,view (pack x C).2.1 (RowBatch.header (pack x C) v.val)),(1,zero))).2)).2.1) = _
  rw [hi,row_read x]
  change (min 1 (Guard.run (C,2,encode s,encode (x.sDemand v))).1,
    (Guard.run (C,2,encode s,encode (x.sDemand v))).2.1) = _
  rw [hg]
  rfl

/-- Every physically stored result is the canonical rational residual
returned by the source builder, in vertex order. -/
theorem build_exact {P D W C : Nat} (h : BuildRat.SourceWidth x P D W)
    (hlen : ∀ v, (x.inc v).length ≤ 2^W) (hc : 2^(8*W+4) ≤ C) :
    (build (pack x C)).2 = List.ofFn (fun v : Fin n => (1, encode (exactResidual x v))) := by
  unfold build output
  rw [RowBatch.output_rows _ _ _ _ _ (by simp [allocated])]
  apply List.ext_getElem
  · simp [allocated,pack]
  · intro i h₁ h₂
    let v : Fin n := ⟨i,by simpa using h₂⟩
    simpa [allocated,pack,v] using row_exact x h v (hlen v) hc

end BlockFlow.Impl.BuildWords.BalanceBatch
