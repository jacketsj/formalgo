import BlockFlow.Impl.Finite.TrimmedAcceptance

/-! The finite solver at the actual rounded trim. The certified
success predicate carries the strict margins needed for the
subsequent represented point update. -/

namespace BlockFlow.Impl.Finite

open BlockFlow.Gen BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Ipm.PriceRep
open BlockFlow.Gen.Curvature Engine Engine.Independent Engine.FixedGrid Engine.FixedGrid.Storage

variable {I : BlockInstance} (d : LinearProblem I)
variable {t : IpmState I} {hτ : 0 ≤ t.st.tau}
variable (c : TrimmedCallInput t d.w d.L d.ε hτ) (k : ℕ)

/-- The exact conceptual next point from the returned dynamic buffer. -/
noncomputable def trimmedPoint (z : Storage.Dynamic) :=
  trimmedResult c (decoded (trimmedProgram d c k).n (coordinates c.saddle z))

/-- The actual finite solver output has the margins prior to rounding. -/
def trimmedRefines (z : Storage.Dynamic) :=
  RefineMargin (costGrad I.totalCost) d.ε (trimmedPoint d c k z)

/-- The same tape kernel supplies unconditional soundness and
probabilistic acceptance at the actual trimmed input. -/
structure TrimmedKernel (r : ℕ) : Prop where
  safe : ∀ xs : List (Fin 2), xs.length = r * (trimmedProgram d c k).bitCount →
    Retry.plan.kernel.Meets ((trimmedProgram d c k).retryInput r xs)
      (fun y => ∀ z, SlicedRetry.observe y = some z → trimmedRefines d c k z)
      ((trimmedProgram d c k).allowance r)
  failure : (Law.uniform (Fin 2)).probability (r * (trimmedProgram d c k).bitCount)
    (fun xs => ¬ Retry.plan.kernel.Meets ((trimmedProgram d c k).retryInput r xs)
      (fun y => ∃ z, SlicedRetry.observe y = some z ∧ trimmedRefines d c k z)
      ((trimmedProgram d c k).allowance r)) ≤ (1 / 4 : ℚ) ^ r

/-- The general trimmed invariant and an unchanged stage suffice for
soundness and the same retry failure guarantee as the exact trim. -/
-- Sketch: Fund the actual call, apply acceptance with margins to
-- valid returned dynamic buffers, and weaken the failure event.
theorem trimmed_kernel {phase : Phase} {j : ℕ} {s : IpmState I}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε phase j s)
    (ht : TrimmedInv (costGrad I.totalCost) d.ε t) (hst : t.st = s.st)
    (sz : (I.n + I.m : ℝ) ≤ d.R)
    (ho : (c.overlap : ℝ) ≤ dyadicScale d.R ^ k)
    (hp : ParameterSizes c.params (dyadicScale d.R) k) (r : ℕ) :
    TrimmedKernel d c k r := by
  let m := trimmedProgram d c k
  obtain ⟨rs, vs, ε, ζ, hf⟩ := trimmedProgram_funded d c ht sz ho hp
  have hcenter : ∀ Xs, BlockFlow.Ipm.Center.IsCenter I t.st Xs →
      I.Gval t.st Xs ≤ 20*I.m/d.ε := by
    rw [hst, hs.stage_eq]
    exact d.facts.center_cost phase hs.valid hs.scale
  have ok (z : Storage.Dynamic) (h : m.valid z) : trimmedRefines d c k z :=
    trimmed_accepted_margin c d.curvature d.connected d.edges d.eps_pos d.eps_le
      d.linear ht hcenter _ h
  constructor
  · intro xs hx
    exact (m.pathwise hf.toSized r xs hx).weaken
      (fun _ hy z hz => ok z (hy.2 z hz)) le_rfl
  · apply le_trans _ (m.kernel_failure hf r)
    apply Law.probability_mono
    intro xs _ h hgood
    apply h
    refine hgood.weaken ?_ le_rfl
    rintro _ ⟨z, he, hz⟩
    exact ⟨z, he, ok z hz⟩

end BlockFlow.Impl.Finite
