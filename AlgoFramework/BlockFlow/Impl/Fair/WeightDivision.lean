import BlockFlow.Impl.Fair.WeightMean
import BlockFlow.Impl.Fair.WeightSolveCost

/-! The final division fits the original weight loop's arithmetic cap. -/

namespace BlockFlow.Impl.Fair.WeightLoop.Solve
open Engine Engine.RationalWords BlockFlow.Gen BlockFlow.Spec
open BlockFlow.Impl.Finite.RationalService (width_fits)

variable {n m L d l v r B : ℕ} {j : Job n m L} (h : Valid j d l v r B)
    {xs : List (Fin m → ℚ)} (hf : ∀ f ∈ xs, Trace.Cells j.D j.w f) (hk : xs.length ≤ 2 ^ l)

include h hf hk

-- Sketch: The grid denominator grows by the round count, while
-- the magnitude of a mean is bounded by the largest action.
theorem divide (i : Fin m) :
    Guard.run (2^j.W,4,encode (xs.sum i),((max 1 xs.length,0),1)) =
      Service.scalar (encode (mean xs i)) := by
  have hb := h.residual
  unfold Trace.errBits at hb
  have hq : GridSize l (Grid.rounds xs.length) :=
    ⟨lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),max_le (Nat.one_le_pow _ _ (by decide)) hk⟩
  have ha := h.sum_width (sum_running xs hf) hk i
  have ht := Trace.mean hf h.grid hk (W := j.W) (by omega)
  have hm := ht.post _ (mean_eval xs)
  have hc : RatWidth j.W (mean xs i) := ((hm i).width (h.grid.mul hq)).mono (by omega)
  have hd : RatWidth j.W (Grid.rounds xs.length : ℚ) := (RatWidth.ofNat hq.2).mono (by omega)
  let c := encode (Grid.rounds xs.length : ℚ)
  have hr : Service.reply (4,encode (xs.sum i),c) = Service.scalar (encode (mean xs i)) := by
    simp [c,Service.reply,div_encode,mean]
  rw [show ((max 1 xs.length,0),1) = c from (nat_encode _).symm]
  refine (Guard.run_exact (x := (2^j.W,4,encode (xs.sum i),c))
    (Guard.within_of_fits (width_fits ha) le_rfl)
    (Guard.within_of_fits (width_fits hd) le_rfl) ?_).trans hr
  rw [hr]
  exact Guard.within_of_fits (width_fits hc) le_rfl

-- Sketch: Replace the retained total by its source value. Each
-- entry of the replicated right column is the same exact divisor.
theorem finish_mean (s : State) (hs : s.1.2.1 = layout j)
    (ht : s.1.2.2.2 = List.ofFn (encode ∘ xs.sum)) :
    (finish (s,xs.length)).2 = List.ofFn (encode ∘ mean xs) := by
  have hq := ZipFold.output_of_run (encode ∘ xs.sum)
    (fun _ => ((max 1 xs.length,0),1)) (encode ∘ mean xs)
    (cap := 2^j.W) (tag := 4) (divide h hf hk)
  rw [List.ofFn_const] at hq
  have hm : (layout j).1.1.1.length = m := List.length_ofFn
  simp only [finish,quotient,hs,ht,hm]
  exact congrArg Prod.snd hq

end BlockFlow.Impl.Fair.WeightLoop.Solve
