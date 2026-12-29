import BlockFlow.Impl.Fair.WeightValid

/-!
# One successful action advances both retained columns

The common cap covers the running edge sums up to the round budget.
A separate bound grows the signed weights by one factor per round.
-/

namespace BlockFlow.Impl.Fair.WeightLoop
open Engine Engine.Library Engine.RationalWords BlockFlow.Gen BlockFlow.Spec
open BlockFlow.Impl.Finite.RationalService (width_fits)

variable {n m L d l v r B t q : ℕ} {j : Job n m L}
  {z : Fin L → ℚ × ℚ} {sum : Fin m → ℚ}

def Running (j : Job n m L) (q : ℕ) (sum : Fin m → ℚ) :=
  ∀ i, GridBound j.D (q * 2^j.w) (sum i)

theorem accumulate {f : Fin m → ℚ} (hs : Running j q sum) (hf : Trace.Cells j.D j.w f) :
    Running j (q+1) (sum+f) := by
  intro i
  rw [Nat.succ_mul]
  exact (hs i).add ⟨(hf i).grid,by exact_mod_cast (hf i).mag⟩

namespace Valid
variable (h : Valid j d l v r B)
include h

theorem sum_width (hs : Running j q sum) (hq : q ≤ 2^l) (i : Fin m) :
    RatWidth j.W (sum i) := by
  have hx : q * 2 ^ j.w ≤ 2 ^ (l+j.w) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ hq
  have hc := h.residual
  unfold Trace.errBits at hc
  exact ((hs i).1.width h.grid.1 (hs i).2 h.grid.2 hx).mono (by omega)

theorem add_column (hs : Running j q sum) (hq : q+1 ≤ 2^l)
    {f : Fin m → ℚ} (hf : Trace.Cells j.D j.w f) :
    (ZipFold.output ((2^j.W,m,1,List.ofFn (encode ∘ f)),1,List.ofFn (encode ∘ sum))).2 =
      (1,List.ofFn (encode ∘ (sum+f))) := by
  apply ZipFold.output_of_run
  intro i
  have hc := h.residual
  unfold Trace.errBits at hc
  have hi : RatWidth j.W (f i) := ((hf i).width h.grid).mono (by omega)
  have ha := h.sum_width hs (by omega) i
  have ht := h.sum_width (accumulate hs hf) hq i
  have hu : Service.reply (1,encode (sum i),encode (f i)) =
      Service.scalar (encode ((sum+f) i)) := by
    simp [Service.reply,add_encode]
  refine (Guard.run_exact (x := (2^j.W,1,encode (sum i),encode (f i)))
    (Guard.within_of_fits (width_fits ha) le_rfl)
    (Guard.within_of_fits (width_fits hi) le_rfl) ?_).trans hu
  rw [hu]
  exact Guard.within_of_fits (width_fits ht) le_rfl

theorem update_column (hz : ∀ i, Trace.Pair t (z i)) (ht : t + growth j d l v ≤ B)
    {e : Fin n → ℚ} (he : Trace.Cells j.D (Trace.errBits l j.w) e) :
    ∃ z', evalRat (changeWeights j z e) = some z' ∧
      (∀ i, Trace.Pair (t + growth j d l v) (z' i)) ∧
      (UpdateWords.output (UpdateWords.pack j.rows z j.inv e j.rate (2^j.W))).2.2 = table z' := by
  have hw := UpdateWords.eval_eq j.rows z j.inv e j.rate
  have hpost := (Trace.update j.rows h.rate h.inverse he h.grid h.forward hz ht).post _ hw
  refine ⟨_,hw,hpost,?_⟩
  have hs : ∀ i, Trace.Pair B (z i) :=
    fun i => ⟨(hz i).1.mono (by omega),(hz i).2.mono (by omega)⟩
  exact UpdateWords.exact_rows j.rows z j.inv e j.rate he h.grid h.forward
    (h.error.trans h.width) hs (fun i => (h.inverse i).mono h.scalar)
    (h.rate.mono h.scalar) h.error h.circuit

end Valid

end BlockFlow.Impl.Fair.WeightLoop
