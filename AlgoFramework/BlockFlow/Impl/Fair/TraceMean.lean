import BlockFlow.Impl.Fair.TraceActions
import BlockFlow.Impl.Fair.GridMean
import BlockFlow.Spec.RationalScanMembers
import BlockFlow.Spec.GridWidthBounds

/-!
# Routing averages preserve the action magnitude bound

The partial sums grow with the number of actions. The final
division cancels that factor, so the next routing round may
reuse the same magnitude allowance.
-/

namespace BlockFlow.Impl.Fair.Trace

open Engine BlockFlow.Spec BlockFlow.Gen

variable {n m L D E w v d l W : ℕ}

variable {xs : List (Fin m → ℚ)}

-- Sketch: Every visited entry satisfies its box bound because
-- it belongs to the list of actual actions.
theorem total (h : ∀ f ∈ xs, Cells D w f) (hd : GridSize d D)
    (hl : xs.length ≤ 2 ^ l) (hw : d + (l+w) + 1 ≤ W) (i : Fin m) :
    RatRun W (sumListM 0 (fun f => f i) xs) (GridBound D (xs.length * 2 ^ w)) := by
  have hm := bits_mul_le hl (le_refl (2 ^ w))
  have hr := RatBounded.foldCount_mem (P := OpWidth (gridWidth D (xs.length * 2 ^ w)))
    (step := fun a (f : Fin m → ℚ) => Method.ask (R := OpRet ℚ) (.add a (f i)))
    (inv := fun j => GridBound D (j * 2 ^ w)) xs.length 0 xs (by simp)
    (fun j hj a f hf ha => (gridAdd ha (M := j * 2 ^ w) (N := 2 ^ w)
      ⟨(h f hf i).grid, by exact_mod_cast (h f hf i).mag⟩ hd.1 (by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj)).mono
          (fun _ hb => by simpa only [Nat.succ_mul] using hb))
    (a := 0) (GridBound.zero _ _)
  rw [Nat.zero_add] at hr
  exact ⟨ratWidthTrace_mono hr.1 ((gridWidth_le_bits hd.2 hm).trans hw), hr.2⟩

-- Sketch: The zero-length branch returns zero on the original
-- grid. Otherwise divide the total by the positive count.
theorem mean (h : ∀ f ∈ xs, Cells D w f) (hd : GridSize d D)
    (hl : xs.length ≤ 2 ^ l) (hw : d + (l+w) + 1 ≤ W) :
    RatRun W (meanM 0 xs) (Cells (D * Grid.rounds xs.length) w) := by
  unfold meanM
  split
  · exact RatRun.pure (fun _ => GridValue.zero)
  · rename_i hn
    have hp : 1 ≤ xs.length := by cases xs <;> simp_all
    rw [Grid.rounds, max_eq_right hp]
    have hc := (RatWidth.ofNat hl).mono (show l+1 ≤ W by omega)
    refine RatRun.atValue (ratWidthTrace_ask W (.const xs.length) hc) (xs.length : ℚ) rfl ?_
    refine RatRun.gather cell_zero fun i => ?_
    refine (total h hd hl hw i).bind fun t ht => ?_
    have hw' := gridWidth_le_bits hd.2 (bits_mul_le hl (le_refl (2 ^ w)))
    have ht' := (gridWidth_of ht hd.1).mono (hw'.trans hw)
    refine RatRun.ask (q := .div t xs.length) ⟨ht', hc⟩ rfl
      ⟨ht.1.div_nat xs.length, ?_⟩
    have hp' : (0 : ℚ) < xs.length := by exact_mod_cast hp
    rw [abs_div, abs_of_pos hp', div_le_iff₀ hp', mul_comm]
    exact_mod_cast ht.2

-- Sketch: The loop either reports a cut or produces exactly
-- the requested number of actions for the final mean.
theorem solve (G : Digraph n m) (rows : RowData n m L) (ms : Vector (List (Fin L)) n)
    {u : BoxData ℚ m} {b : Fin n → ℚ} {inv : Fin L → ℚ} {ρ : ℚ} {r K : ℕ}
    (hu : Box D w u) (hb : Cells D w b) (hr : RatWidth v ρ) (hi : ∀ i, RatWidth v (inv i))
    (hd : GridSize d D) (hn : n ≤ 2 ^ l) (hm : m ≤ 2 ^ l)
    (hs : ∀ i, (Buckets.row ms i).length ≤ r)
    (hl : ∀ i, (Buckets.row rows.vertices i).length ≤ 2 ^ l) (hk : K ≤ 2 ^ l)
    (hw : weightBits d l w v r 1 K ≤ W) :
    RatRun W (solveWeightsM G rows ms u b 0 1 ρ inv K)
      (fun y => ∀ f, y = .inr f → Cells (D * Grid.rounds K) w f) := by
  unfold solveWeightsM
  have hz : ∀ _ : Fin L, Pair 1 (1, 1) := fun _ => ⟨RatWidth.one, RatWidth.one⟩
  refine (actions G rows ms hu hb hi hd hn hm hs hr hl K
    (z := fun _ => (1,1)) hz hw).bind fun y hy => ?_
  cases y with
  | inl S => exact RatRun.pure (by simp)
  | inr ys =>
    obtain ⟨hlen, hc⟩ := hy ys rfl
    have hW : d + (l+w) + 1 ≤ W := by
      unfold weightBits responseBits errBits at hw
      omega
    refine (mean hc hd (hlen.trans_le hk) hW).bind fun f hf => ?_
    rw [hlen] at hf
    exact RatRun.pure (by simpa using hf)

end BlockFlow.Impl.Fair.Trace
