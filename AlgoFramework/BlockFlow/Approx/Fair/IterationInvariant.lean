import BlockFlow.Approx.Fair.IterationState

/-!
# Preservation of the residual iteration invariant

D26 and Li and Li §2. A cut update leaves existing flow and discrepancy
unchanged. A flow update adds the two requested terminal values and the
two discrepancies. Both alternatives contract the residual by 3/4.
-/

namespace BlockFlow.Approx.Fair

open BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} (G : Digraph n m)

-- Sketch: If error is bounded by one coefficient times a nonnegative
-- boundary, it is bounded by every larger coefficient.
theorem accurate_mono {b : Fin n → ℝ} {f c : Fin m → ℝ} {C : Finset (Fin n)} {η η' : ℝ}
    (h : Accurate G b f c C η) (hc : ∀ e, 0 ≤ c e) (hη : η ≤ η') :
    Accurate G b f c C η' := by
  have hbd : 0 ≤ G.boundary c C := by
    unfold Digraph.boundary
    exact sum_nonneg fun e _ => by split_ifs; exacts [hc e, le_rfl]
  exact h.trans (mul_le_mul_of_nonneg_right hη hbd)

-- Sketch: Both target and inflow are additive. Sum the two error vectors
-- over the cut, then apply the triangle inequality and their individual bounds.
theorem accurate_add_target {s t : Fin n} {F τ η₁ η₂ : ℝ} {f h c : Fin m → ℝ}
    {C : Finset (Fin n)} (h₁ : Accurate G (target s t F) f c C η₁)
    (h₂ : Accurate G (target s t τ) h c C η₂) :
    Accurate G (target s t (F + τ)) (fun e => f e + h e) c C (η₁ + η₂) := by
  have he (v : Fin n) : target s t (F + τ) v - G.inflow (fun e => f e + h e) v =
      (target s t F v - G.inflow f v) + (target s t τ v - G.inflow h v) := by
    change target s t (F + τ) v - G.inflow (f + h) v = _
    rw [G.inflow_add]
    unfold target
    split_ifs <;> ring
  unfold Accurate at h₁ h₂ ⊢
  rw [show cutDemand (fun v => target s t (F + τ) v - G.inflow (fun e => f e + h e) v) C =
      cutDemand (fun v => target s t F v - G.inflow f v) C +
        cutDemand (fun v => target s t τ v - G.inflow h v) C by
    simp only [cutDemand, he, sum_add_distrib]]
  exact (abs_add_le _ _).trans (by rw [add_mul]; exact add_le_add h₁ h₂)

namespace IterationInv

variable {G} {c : Fin m → ℝ} {cuts : List (Finset (Fin n))} {s t : Fin n} {θ η : ℝ}

-- Sketch: Start with a separating singleton cut, zero flow and zero target.
-- The first residual is bounded by the total original capacity.
theorem initial (hc : ∀ e, 0 ≤ c e) (hst : s ≠ t) :
    IterationInv G c cuts s t θ η (.initial s) := by
  refine ⟨by simp [IterationState.initial], by simpa [IterationState.initial] using hst.symm,
    ?_, by simp [IterationState.initial], ?_, ?_⟩
  · intro e
    simpa [IterationState.initial] using hc e
  · intro C _
    simp [Accurate, IterationState.initial, target, Digraph.inflow, cutDemand]
  · simpa [IterationState.initial, IterationState.remaining, IterationState.box] using
      residualBox_initial_le G c hc {s} θ

-- Sketch: In the cut case use uncrossing, in the flow case use augmentation.
-- The step counter increases by one, so the contraction advances the geometric
-- bound. Cut steps preserve accuracy by monotonicity, and flow steps add the
-- error of the new terminal target to the accumulated discrepancy.
theorem advance {a : IterationState n m} (ha : IterationInv G c cuts s t θ η a)
    (hη0 : 0 ≤ η) (hη : η ≤ θ / 4) {reply : Finset (Fin n) ⊕ (Fin m → ℝ)}
    (hr : Reply G c cuts (a.box G c θ) a.cut s t (a.remaining G c θ / 2) η reply) :
    IterationInv G c cuts s t θ η (a.advance G c θ reply) := by
  have hc (e : Fin m) : 0 ≤ c e := (abs_nonneg _).trans (ha.feasible e)
  have hbox := residualBox_valid G ha.feasible a.cut θ
  have hR0 : 0 ≤ a.remaining G c θ := residual_nonneg G hbox a.cut
  have hcount : (a.advance G c θ reply).count = a.count + 1 := by cases reply <;> rfl
  have hdrop : (a.advance G c θ reply).remaining G c θ ≤ 3 / 4 * a.remaining G c θ := by
    cases reply with
    | inl X =>
      have hX := hr.2.2.le
      exact residualBox_uncross_drop G ha.feasible θ hX
    | inr h => exact residualBox_augment_drop G ha.feasible ha.source ha.sink hη hr
  have hrem : (a.advance G c θ reply).remaining G c θ ≤
      (3 / 4 : ℝ) ^ (a.advance G c θ reply).count * ∑ e, c e := by
    calc
      _ ≤ 3 / 4 * a.remaining G c θ := hdrop
      _ ≤ 3 / 4 * ((3 / 4 : ℝ) ^ a.count * ∑ e, c e) :=
        mul_le_mul_of_nonneg_left ha.remaining_le (by norm_num)
      _ = _ := by rw [hcount, pow_succ']; ring
  cases reply with
  | inl X =>
    have hsep := uncross_separates G (a.box G c θ) ha.source ha.sink hr.1 hr.2.1
    refine ⟨hsep.1, hsep.2, ha.feasible, ha.value_nonneg, ?_, hrem⟩
    intro C hC
    exact accurate_mono G (ha.accurate C hC) hc (by
      change (a.count : ℝ) * η ≤ ((a.count + 1 : ℕ) : ℝ) * η
      push_cast
      linarith)
  | inr h =>
    refine ⟨ha.source, ha.sink, residualBox_add_feasible G ha.feasible hr.fits, ?_, ?_, hrem⟩
    · change 0 ≤ a.value + a.remaining G c θ / 2
      linarith [ha.value_nonneg]
    · intro C hC
      have hacc := accurate_add_target G (ha.accurate C hC) (hr.fixed C hC)
      change Accurate G (target s t (a.value + a.remaining G c θ / 2))
        (fun e => a.flow e + h e) c C (((a.count + 1 : ℕ) : ℝ) * η)
      convert hacc using 1
      push_cast
      ring

end IterationInv
end BlockFlow.Approx.Fair
