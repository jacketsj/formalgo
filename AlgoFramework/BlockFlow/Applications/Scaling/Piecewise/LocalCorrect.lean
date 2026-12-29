import BlockFlow.Applications.Scaling.Piecewise.LocalCalls
import BlockFlow.Applications.Scaling.Piecewise.Flow
import BlockFlow.Ipm.Nonlinear.CostTable.LocalCost

/-! # Local base oracle correctness under the paper hypotheses

The materialized coordinate system specifies the base cost
by positive extension outside the block. This extension is
affine, so the local base is C¹ at each positive local point.
The clipping chain rule then gives exactly the local cost and
gradient expected by the nonlinear solver.
-/
namespace BlockFlow.Applications.Scaling.Piecewise.Arithmetic

open Engine BlockFlow.Spec Gen.Curvature BlockFlow.Gen.BinaryRounding
open BlockFlow.Ipm.Nonlinear.CostTable

variable {n m J K : ℕ} {P : Partition m J K}
variable (F : BaseFamily P) {L : Layout J K} (hl : Valid L P.block)
  (ranks : Vector Nat J) (hrank : RankRep L ranks)

noncomputable def baseLocal (B : Fin K) (u : Fin (width L B) → ℝ) : ℝ :=
  F.value B (replace hl ranks hrank B (fun _ => 1) u)

theorem baseLocal_c1 (B : Fin K) {u : Fin (width L B) → ℝ}
    (hu : ∀ l, 0 < u l) : ContDiffAt ℝ 1 (baseLocal F hl ranks hrank B) u := by
  have he : ContDiffAt ℝ 1 (replace hl ranks hrank B (fun _ => 1)) u := by
    apply contDiffAt_pi.mpr
    intro j
    unfold replace
    split
    · rename_i hj
      exact contDiffAt_apply ℝ ℝ (n := 1) (localIndex hl ranks hrank B j hj) u
    · exact contDiffAt_const
  have hp : replace hl ranks hrank B (fun _ => 1) u ∈ posOrthant := by
    intro j
    unfold replace
    split
    · exact hu _
    · exact one_pos
  exact (F.c1 B).contDiffAt (posOrthant_isOpen.mem_nhds hp) |>.comp u he

theorem localCost_clip (N : Network n m) (p : ℕ) {r : ℝ} (hr : 0 < r) (B : Fin K) :
    localCost (F.problem N p r hr) hl ranks hrank B =
      cost (baseLocal F hl ranks hrank B) p r := rfl

/-- Local correctness of the supplied base data, including the
actual sized gradient read at each represented coordinate. -/
def BaseLocalSpec (calls : Calls L ℝ) : Prop :=
  ∀ B u, (∀ l, 0 < u l) →
    let out := (evalExact (calls B u)).value
    out.1 = baseLocal F hl ranks hrank B u ∧
      vectorFn out.2 = costGrad (baseLocal F hl ranks hrank B) u

-- Sketch: Apply the local scalar chain rule to the base value and
-- gradient, then identify its clipped composition with the local
-- trial instance required at the solver's callback boundary.
theorem clippedCalls_correct (N : Network n m) (p : ℕ) {r : ℝ} (hr : 0 < r)
    {calls : Calls L ℝ} (hbase : BaseLocalSpec F hl ranks hrank calls)
    (B : Fin K) (u : Fin (width L B) → ℝ) (hu : ∀ l, 0 < u l) :
    let out := (evalExact (clippedCalls L p r calls B u)).value
    out.1 = localCost (F.problem N p r hr) hl ranks hrank B u ∧
      vectorFn out.2 = costGrad (localCost (F.problem N p r hr) hl ranks hrank B) u := by
  let base := evalExact (calls B u)
  obtain ⟨hv,hg⟩ := hbase B u hu
  have ho := clipReplyM_exact p r base
  have hs := baseLocal_c1 F hl ranks hrank B hu
  simp only [clippedCalls, evalExact_bind]
  rw [localCost_clip F hl ranks hrank N p hr B]
  change (evalExact (clipReplyM p r base)).value.1 = _ ∧
    vectorFn (evalExact (clipReplyM p r base)).value.2 = _
  change base.value.1 = _ at hv
  change vectorFn base.value.2 = _ at hg
  refine ⟨ho.1.trans (by rw [hv]; rfl), ho.2.trans ?_⟩
  rw [hv, hg]
  funext l
  exact (costGrad_chain hs p r l).symm

end BlockFlow.Applications.Scaling.Piecewise.Arithmetic
