import BlockFlow.Ipm.Driver.OutwardCertificate

/-!
# L6: the outward-rounded stopping test

Paper §8. Accept when the upper excess estimate is at most δ.
The grid exit's tighter gap ν/τ+δ/16 and the estimate error
δ/8 leave room for the test at the original additive cap.
If the estimate fails, the old bound τ OPT<8m/ε still follows,
so the next doubled stage has the standard invariant.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Ipm.Loop BlockFlow.Ipm.Certificate

variable {I : BlockInstance}

/-- Passing an outward test implies the exact certificate inequality. -/
-- Sketch: The computed upper bound is at least the exact excess.
theorem outward_passes {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {ε δ upper : ℝ} {out : ExitResult I}
    (htest : OutwardTestOK gC ε δ out upper) (hpass : upper ≤ δ) :
    Passes gC ε δ out := by
  have hh := htest.1.trans hpass
  unfold certificateExcess at hh
  unfold Passes
  linarith

/-- The upper excess estimate is bounded by 6m/τ+δ/4−ε·objective. -/
-- Sketch: Write the excess using the certificate gap. Multiply the
-- strong gap bound by 1+ε≤2, and add the outward rounding error.
theorem outward_upper_le {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {ε δ τ upper : ℝ} {out : ExitResult I}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hτ : 0 < τ)
    (hgap : I.objective out.flow - certificateValue I gC out.flow out.price ≤
      I.nu / τ + δ / 16)
    (htest : OutwardTestOK gC ε δ out upper) :
    upper ≤ 6 * I.m / τ + δ / 4 - ε * I.objective out.flow := by
  have hh := htest.2
  have heq : certificateExcess gC ε out =
      (1 + ε) * (I.objective out.flow - certificateValue I gC out.flow out.price) -
        ε * I.objective out.flow := by unfold certificateExcess; ring
  rw [heq] at hh
  have hpos : 0 ≤ I.nu / τ + δ / 16 := by
    unfold BlockInstance.nu
    positivity
  have hscaled := mul_le_mul_of_nonneg_left hgap (show 0 ≤ 1 + ε by linarith)
  have htwo := mul_le_mul_of_nonneg_right (show 1 + ε ≤ 2 by linarith) hpos
  have hnu : I.nu = 3 * I.m := rfl
  rw [hnu] at hscaled htwo
  have heq' : 2 * (3 * (I.m : ℝ) / τ + δ / 16) = 6 * I.m / τ + δ / 8 := by ring
  rw [heq'] at htwo
  linarith only [hh, hscaled, htwo]

/-- The original capped scale still forces the outward test to pass. -/
-- Sketch: τδ≥8m gives 6m/τ≤3δ/4. The objective is nonnegative,
-- so the upper estimate is at most δ.
theorem outward_passes_at_cap {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {ε δ τ upper : ℝ} {out : ExitResult I}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hτ : 0 < τ)
    (hfeas : I.Feasible out.flow)
    (hgap : I.objective out.flow - certificateValue I gC out.flow out.price ≤
      I.nu / τ + δ / 16)
    (htest : OutwardTestOK gC ε δ out upper) (hcap : 8 * I.m ≤ τ * δ) :
    upper ≤ δ := by
  have hup := outward_upper_le hε0 hε1 hδ hτ hgap htest
  have h8 : 8 * (I.m : ℝ) / τ ≤ δ := by
    rw [div_le_iff₀ hτ]
    simpa [mul_comm] using hcap
  have hobj := I.objective_nonneg (fun e => (hfeas.1 e).1)
  have h6 : 6 * (I.m : ℝ) / τ ≤ 3 * δ / 4 := by
    rw [show 6 * (I.m : ℝ) / τ = (3 / 4) * (8 * I.m / τ) by ring]
    linarith only [h8]
  linarith only [hup, h6, mul_nonneg hε0 hobj]

/-- A failed outward test implies the same objective-scale bound as
the exact test. -/
-- Sketch: If τ ε OPT≥8m, then 6m/τ≤3ε OPT/4. Since the
-- returned feasible objective is at least OPT, the upper estimate
-- is at most δ/4, contradicting a failed test.
theorem outward_scale_of_failure {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {ε δ τ upper : ℝ} {out : ExitResult I}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hτ : 0 < τ)
    (hfeas : I.Feasible out.flow)
    (hgap : I.objective out.flow - certificateValue I gC out.flow out.price ≤
      I.nu / τ + δ / 16)
    (htest : OutwardTestOK gC ε δ out upper) (hfail : δ < upper) :
    τ * I.OPT < 8 * I.m / ε := by
  have hup := outward_upper_le hε0.le hε1 hδ hτ hgap htest
  by_contra hn
  have hnot : 8 * (I.m : ℝ) / ε ≤ τ * I.OPT := le_of_not_gt hn
  rw [div_le_iff₀ hε0] at hnot
  have h8 : 8 * (I.m : ℝ) / τ ≤ ε * I.OPT := by
    rw [div_le_iff₀ hτ]
    nlinarith only [hnot]
  have hopt := mul_le_mul_of_nonneg_left (I.OPT_le hfeas) hε0.le
  have hnonneg : 0 ≤ ε * I.OPT := (by positivity : 0 ≤ 8 * (I.m : ℝ) / τ).trans h8
  have h6 : 6 * (I.m : ℝ) / τ ≤ (3 / 4) * (ε * I.OPT) := by
    rw [show 6 * (I.m : ℝ) / τ = (3 / 4) * (8 * I.m / τ) by ring]
    linarith only [h8]
  linarith only [hup, h6, hopt, hnonneg, hδ, hfail]

/-- Passing a valid rounded-grid certificate gives the target
approximation guarantee. -/
-- Sketch: The outward acceptance implies Passes, so use exit_correct.
theorem outward_exit_correct {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {ε δ τ upper : ℝ} {out : ExitResult I}
    (hε : 0 ≤ ε) (hout : ExitOK gC δ τ out) (htest : OutwardTestOK gC ε δ out upper)
    (hpass : upper ≤ δ) : Solved ε δ out :=
  exit_correct hε hout (outward_passes htest hpass)

/-- Doubling after a failed outward test preserves the active
invariant, using the same schedule and stage transfer. -/
-- Sketch: The failed upper estimate gives the old scale bound.
-- Doubling multiplies that bound by two, and the existing stage
-- facts supply the new IpmInv and accuracy reset.
theorem outward_double_inv {a : Schedule I} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {X0 : I.Coord → ℝ} {ε δ ξ upper : ℝ} (bounds : ScheduleBounds a ε δ ξ)
    (facts : StageFacts a gC X0 ε δ ξ) {k : ℕ} {s : IpmState I}
    (hs : ActiveInv a gC ε (.objective k) 0 s) (hk : k < a.doublings)
    {out : ExitResult I} (hout : ExitOK gC δ s.st.tau out)
    (hgap : I.objective out.flow - certificateValue I gC out.flow out.price ≤
      I.nu / s.st.tau + δ / 16)
    (htest : OutwardTestOK gC ε δ out upper) (hfail : δ < upper) :
    ActiveInv a gC ε (.objective (k + 1)) a.refinements
      (enterStage a (.objective (k + 1)) s.X (fun i => 2 * s.y i)) := by
  have hbound := outward_scale_of_failure bounds.eps_pos bounds.eps_le_one bounds.delta_pos
    hs.ipm.1.tau_pos hout.1 hgap htest hfail
  have hscale : ScaleBound a ε (.objective (k + 1)) := by
    change (a.stage (.objective (k + 1))).tau * I.OPT ≤ 16 * I.m / ε
    rw [a.stage_double k, ← hs.stage_eq]
    change 2 * s.st.tau * I.OPT ≤ 16 * I.m / ε
    calc
      2 * s.st.tau * I.OPT ≤ 2 * (8 * I.m / ε) := by nlinarith only [hbound]
      _ = _ := by ring
  exact ⟨a.next_valid (.double k hk), le_rfl, rfl, a.gamma_initial.symm,
    facts.double k s hk hs.stage_eq hs.ipm (final_accuracy bounds hs) (hs.final_cost rfl),
    fun hz => False.elim ((Nat.ne_of_gt bounds.refinements_pos) hz), hscale⟩

/-- A failed outward test can never occur at the final scheduled cap. -/
-- Sketch: Instantiate outward_passes_at_cap with the retained stage identity.
theorem outward_progress_at_cap {a : Schedule I} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {ε δ ξ upper : ℝ} (bounds : ScheduleBounds a ε δ ξ) {s : IpmState I}
    (hs : ActiveInv a gC ε (.objective a.doublings) 0 s)
    {out : ExitResult I} (hout : ExitOK gC δ s.st.tau out)
    (hgap : I.objective out.flow - certificateValue I gC out.flow out.price ≤
      I.nu / s.st.tau + δ / 16)
    (htest : OutwardTestOK gC ε δ out upper) : upper ≤ δ := by
  apply outward_passes_at_cap bounds.eps_pos.le bounds.eps_le_one bounds.delta_pos
    hs.ipm.1.tau_pos hout.1 hgap htest
  rw [hs.stage_eq]
  exact bounds.cap_scale

end BlockFlow.Ipm.Driver
