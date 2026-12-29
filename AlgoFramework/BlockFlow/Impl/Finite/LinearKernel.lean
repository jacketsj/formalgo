import BlockFlow.Impl.Finite.LinearProgram

/-!
# Refinement from a finite solver kernel

A successful dynamic buffer determines the next mathematical point
and prices by the linear refinement map. Both the unconditional
output guarantee and the probability of success refer to one kernel
on the same fair-bit input. The cost here covers the sparse solver.
-/

namespace BlockFlow.Impl.Finite

open BlockFlow.Gen BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Ipm.PriceRep
open BlockFlow.Gen.Curvature Engine Engine.Independent Engine.FixedGrid Engine.FixedGrid.Storage

variable {I : BlockInstance} (d : LinearProblem I)
variable {s : IpmState I} {hτ : 0 ≤ s.st.tau}
variable (c : LinearCallInput s d.w d.L d.ε hτ) (k : ℕ)

noncomputable def point (t : Storage.Dynamic) :=
  let z := decoded (linearProgram d c k).n (coordinates c.saddle t)
  linearResult s c.lam c.cuts c.params z.1 z.2

def refines (t : Storage.Dynamic) :=
  RefineOK (costGrad I.totalCost) d.ε s (point d c k t)

structure LinearKernel (r : ℕ) : Prop where
  safe : ∀ xs : List (Fin 2), xs.length = r * (linearProgram d c k).bitCount →
    Retry.plan.kernel.Meets ((linearProgram d c k).retryInput r xs)
      (fun y => ∀ t, SlicedRetry.observe y = some t → refines d c k t)
      ((linearProgram d c k).allowance r)
  failure : (Law.uniform (Fin 2)).probability (r * (linearProgram d c k).bitCount)
    (fun xs => ¬ Retry.plan.kernel.Meets ((linearProgram d c k).retryInput r xs)
      (fun y => ∃ t, SlicedRetry.observe y = some t ∧ refines d c k t)
      ((linearProgram d c k).allowance r)) ≤ (1 / 4 : ℚ) ^ r

-- Sketch: Apply the deterministic accepted-step theorem to the
-- actual coordinates in the solver buffer. Lifting the postcondition
-- to the kernel weakens the failure event by inclusion.
theorem linear_kernel {phase : Phase} {j : ℕ}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε phase j s)
    (sz : (I.n + I.m : ℝ) ≤ d.R)
    (ho : (c.overlap : ℝ) ≤ dyadicScale d.R ^ k)
    (hp : ParameterSizes c.params (dyadicScale d.R) k) (r : ℕ) :
    LinearKernel d c k r := by
  let m := linearProgram d c k
  obtain ⟨rs, vs, ε, ζ, hf⟩ := linearProgram_funded d c hs sz ho hp
  have ok (t : Storage.Dynamic) (h : m.valid t) : refines d c k t :=
    linear_refine_accepted d.curvature d.connected d.edges d.eps_pos d.eps_le d.w d.linear
      d.facts hs c.trim_ok c.cuts c.quality_nonneg c.sparse.cover c.sparse.quality
      c.params c.params_valid c.hyp (decoded m.n (coordinates c.saddle t)) h
  constructor
  · intro xs hx
    exact (m.pathwise hf.toSized r xs hx).weaken
      (fun _ hy t ht => ok t (hy.2 t ht)) le_rfl
  · apply le_trans _ (m.kernel_failure hf r)
    apply Law.probability_mono
    intro xs _ h hgood
    apply h
    refine hgood.weaken ?_ le_rfl
    rintro _ ⟨t, he, ht⟩
    exact ⟨t, he, ok t ht⟩

end BlockFlow.Impl.Finite
