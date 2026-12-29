import BlockFlow.Impl.BuildWords.BalanceRep
import BlockFlow.Impl.Build.InputWork
import BlockFlow.Spec.RationalTraceMap

/-! Every actual residual query in the rational sparse builder has
linearly bounded canonical operand widths. Long sums share the primal
denominator. This trace proof follows the original tail-first Method,
including no-op incidences and the unit coefficient products. -/

namespace BlockFlow.Impl.BuildRat
open BlockFlow.Spec BlockFlow.Gen Engine
open BlockFlow.Impl.BuildWords

variable {n m J L K P D W : Nat}
variable {x : IpmIn ℚ n m J L K} (h : SourceWidth x P D W)
include h

private theorem flowSum_width (es : List (Fin m)) (hlen : es.length ≤ 2^W) :
    RatWidth (3*W+1) (es.map x.flow).sum := by
  have hw := list_sum_width h.grid_pos h.grid_le (by simpa using hlen : (es.map x.flow).length ≤ 2^W)
    (u := W) (fun q hq => by obtain ⟨e,_,rfl⟩ := List.mem_map.mp hq; exact h.flow_den e)
    (fun q hq => by obtain ⟨e,_,rfl⟩ := List.mem_map.mp hq; exact (h.flow_width e).abs_le)
  exact hw.mono (by omega)

private theorem one_width : RatWidth W 1 := by
  have hw : 1 < 2^W := (show 1 ≤ x.tau.den from x.tau.den_pos).trans_lt h.tau_width.2
  simpa [RatWidth] using hw

theorem inflow_trace (v : Fin n) (es : List (Fin m)) (hlen : es.length ≤ 2^W) :
    RatWidthTrace (3*W+1) (l3a_sumInflowList x v 0 es) := by
  induction es with
  | nil => exact RatTrace.pure _
  | cons e es ih =>
    have hlen' : es.length ≤ 2^W := by simp at hlen; omega
    have ht := ih hlen'
    have hw := Balance.prefix_width x h v es hlen' es.length
    rw [Balance.prefix_final] at hw
    have hf := (h.flow_width e).mono (show W ≤ 3*W+1 by omega)
    rw [l3a_sumInflowList]
    apply ht.atValue (Balance.eval_inflow x v es)
    by_cases hh : x.head e = v <;> by_cases ht : x.tail e = v
    · simp [hh,ht]; exact RatTrace.pure _
    · simp only [hh,ht,if_pos,l3a_add]
      exact RatTrace.ask ⟨hf,hw⟩ rfl
    · simp only [hh,ht,if_pos,l3a_sub]
      exact RatTrace.ask ⟨hw,hf⟩ rfl
    · simp [hh,ht]; exact RatTrace.pure _

theorem balance_trace (v : Fin n) (hlen : (x.inc v).length ≤ 2^W) :
    RatWidthTrace (3*W+1) (l3a_resBalVertex x 0 v) := by
  have hw := Balance.prefix_width x h v (x.inc v) hlen (x.inc v).length
  rw [Balance.prefix_final] at hw
  rw [l3a_resBalVertex]
  apply (inflow_trace h v _ hlen).atValue (Balance.eval_inflow x v _)
  exact RatTrace.ask ⟨hw,(h.demand_width v).mono (by omega)⟩ rfl

theorem capacity_trace (e : Fin m) : RatWidthTrace (4*W+2) (l3a_resCap x e) := by
  have hf := h.flow_width e
  have hs := h.slack_width e
  have hz := hf.add hs
  unfold l3a_resCap l3a_add l3a_sub
  apply (RatTrace.ask (P := OpWidth (4*W+2)) (q := .add (x.flow e) (x.slack e))
    ⟨hf.mono (by omega),hs.mono (by omega)⟩ rfl).atValue rfl
  exact RatTrace.ask ⟨hz.mono (by omega),(h.cap_width e).mono (by omega)⟩ rfl

theorem eval_members (es : List (Fin m)) : evalRat (l3a_Pmembers x 0 es) = some (es.map x.flow).sum := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [l3a_Pmembers,evalRat_bind,ih]
    simp [l3a_mul,l3a_add,replyRat,h.coeff_one]

theorem members_trace (es : List (Fin m)) (hlen : es.length ≤ 2^W) :
    RatWidthTrace (3*W+1) (l3a_Pmembers x 0 es) := by
  induction es with
  | nil => exact RatTrace.pure _
  | cons e es ih =>
    have hlen' : es.length ≤ 2^W := by simp at hlen; omega
    have hs := flowSum_width h es hlen'
    have hf := (h.flow_width e).mono (show W ≤ 3*W+1 by omega)
    have hc : RatWidth (3*W+1) (x.coeff e) := by rw [h.coeff_one]; exact (one_width h).mono (by omega)
    rw [l3a_Pmembers]
    apply (ih hlen').atValue (eval_members h es)
    unfold l3a_mul l3a_add
    apply (RatTrace.ask (P := OpWidth (3*W+1)) (q := .mul (x.coeff e) (x.flow e)) ⟨hc,hf⟩ rfl).atValue rfl
    have hm : x.coeff e * x.flow e = x.flow e := by simp [h.coeff_one]
    exact RatTrace.ask ⟨hm.symm ▸ hf,hs⟩ rfl

theorem load_trace (j : Fin J) (hlen : (x.members j).length ≤ 2^W) :
    RatWidthTrace (3*W+1) (l3a_resLoadVertex x 0 j) := by
  rw [l3a_resLoadVertex]
  apply (members_trace h _ hlen).atValue (eval_members h _)
  exact RatTrace.ask ⟨(h.load_width j).mono (by omega),flowSum_width h _ hlen⟩ rfl

/-- The actual charged residuals erase to the same request traces. -/
theorem balanceWork_trace (v : Fin n) (hlen : (x.inc v).length ≤ 2^W) :
    RatWidthTrace (3*W+1) (Build.resBalWork x 0 v) := by
  apply RatTrace.of_map Charged.value
  rw [Build.resBalWork_erase]
  exact balance_trace h v hlen

theorem loadWork_trace (j : Fin J) (hlen : (x.members j).length ≤ 2^W) :
    RatWidthTrace (3*W+1) (Build.resLoadWork x 0 j) := by
  apply RatTrace.of_map Charged.value
  rw [Build.resLoadWork_erase]
  exact load_trace h j hlen

theorem capacityWork_trace (e : Fin m) :
    RatWidthTrace (4*W+2) (Method.localWork 4 (l3a_resCap x e)) := by
  apply RatTrace.of_map Charged.value
  rw [Method.localWork_erase]
  exact capacity_trace h e

theorem balanceGather_trace (hlen : ∀ v, (x.inc v).length ≤ 2^W) :
    RatWidthTrace (3*W+1) (Method.gatherWork (Build.resBalWork x 0) 0) :=
  RatTrace.gatherWork (fun v => balanceWork_trace h v (hlen v)) 0

theorem capacityGather_trace : RatWidthTrace (4*W+2)
    (Method.gatherWork (fun e => Method.localWork 4 (l3a_resCap x e)) 0) :=
  RatTrace.gatherWork (capacityWork_trace h) 0

theorem loadGather_trace (hlen : ∀ j, (x.members j).length ≤ 2^W) :
    RatWidthTrace (3*W+1) (Method.gatherWork (Build.resLoadWork x 0) 0) :=
  RatTrace.gatherWork (fun j => loadWork_trace h j (hlen j)) 0

end BlockFlow.Impl.BuildRat
