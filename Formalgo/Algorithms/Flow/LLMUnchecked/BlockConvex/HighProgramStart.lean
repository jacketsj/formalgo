import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.HighProgramStep

set_option linter.all false

/-! # The two endpoint trials

Both endpoints are solved on fresh tapes. Only order and positivity
of the bracket are needed for the executable search; the stronger
quality invariant is established by the probabilistic theorem.
-/
namespace Formalgo.Algorithms.BlockConvexFlow.PowerInput

open BlockFlow BlockFlow.Applications Scaling Scaling.Piecewise Engine
open HighProgram Ipm.Nonlinear.Execution.Field

variable {n m J K : ℕ} {N : Network n m} {P : Partition m J K}
    {F : BaseFamily P} {p : ℕ} {L ε : ℝ}
variable (x : PowerInput N F p L ε) (c : Services.BaseCosts F) {T : ℕ}
    (hc : ∀ u, c.Priced u T)

noncomputable def startM (a : ℕ) {lower upper : ℝ} (hl : 0 < lower) (hu : lower ≤ upper) :
    HighProgram.Code (SearchState (m := m) lower upper) := do
  let l ← lift (lowerM lower)
  let u ← lift (upperM upper)
  let f ← x.trialM c hc a (show 0 < l.val by rw [l.property]; positivity)
  let g ← x.trialM c hc a (show 0 < u.val by rw [u.property]; linarith)
  pure ⟨⟨l.val,f.val,u.val,g.val⟩,by
    change lower/2 ≤ l.val ∧ l.val ≤ u.val ∧ u.val ≤ 4*upper
    rw [l.property,u.property]
    exact ⟨le_rfl,by linarith,le_rfl⟩⟩

theorem startM_law (a : ℕ) {lower upper : ℝ} (hl : 0 < lower) (hu : lower ≤ upper) :
    ((x.startM c hc a hl hu).interpret provide).map Subtype.val =
      Search.start (x.query a) lower upper := by
  unfold startM
  simp only [Method.interpret_bind,lift_law]
  change ((PMF.pure (run (lowerM lower))).bind _).map Subtype.val = _
  rw [PMF.pure_bind]
  have he : run (lowerM lower) = ⟨lower/2,rfl⟩ := Subtype.ext (run (lowerM lower)).property
  rw [he]
  change ((PMF.pure (run (upperM upper))).bind _).map Subtype.val = _
  rw [PMF.pure_bind]
  have he' : run (upperM upper) = ⟨4*upper,rfl⟩ := Subtype.ext (run (upperM upper)).property
  rw [he']
  have h₁ : 0 < lower/2 := by positivity
  have h₂ : 0 < 4*upper := by linarith
  change (((x.trialM c hc a h₁).interpret provide).bind _).map Subtype.val = _
  rw [PMF.map_bind]
  unfold Search.start
  rw [← x.trialM_law c hc a h₁]
  change _ = (((x.trialM c hc a h₁).interpret provide).map Subtype.val).bind _
  rw [PMF.bind_map]
  congr 1
  funext f
  change (((x.trialM c hc a h₂).interpret provide).bind _).map Subtype.val = _
  rw [PMF.map_bind]
  change _ = (x.query a (4*upper)).bind _
  rw [← x.trialM_law c hc a h₂,PMF.bind_map]
  congr 1
  funext g
  change (PMF.pure _).map Subtype.val = _
  rw [PMF.pure_map]
  rfl

theorem startM_within (a : ℕ) {lower upper : ℝ} (hl : 0 < lower) (hu : lower ≤ upper)
    (A : ℕ) (h : ∀ r (hr : 0 < r), lower/2 ≤ r → ∀ bits,
      bits.length = bitBudget (x.valid hr) a →
      (x.trialProgram c hc a hr bits).Within (fun _ => 1) A) :
    (x.startM c hc a hl hu).Within scalarFee (4+2*A) := by
  unfold startM
  refine ((lift_within (lowerM_within lower)).bind (m := 2+(A+A)) ?_).mono (by omega)
  intro l
  refine (lift_within (upperM_within upper)).bind (m := A+A) ?_
  intro u
  refine (x.trialM_within c hc a _ A (h l.val _ ?_)).bind ?_
  · rw [l.property]
  · intro f
    refine (x.trialM_within c hc a _ A (h u.val _ ?_)).bind (m := 0) ?_
    · rw [u.property]; linarith
    · intro g; exact Method.within_pure _ _

theorem startM_draw (a : ℕ) {lower upper : ℝ} (hl : 0 < lower) (hu : lower ≤ upper) :
    (x.startM c hc a hl hu).Within drawFee 2 := by
  unfold startM
  refine (lift_draw _).bind (m := 2) ?_
  intro l
  refine (lift_draw _).bind (m := 2) ?_
  intro u
  refine (x.trialM_draw c hc a _).bind (m := 1) fun _ => ?_
  exact (x.trialM_draw c hc a _).bind (m := 0) (fun _ => Method.within_pure _ _)

end Formalgo.Algorithms.BlockConvexFlow.PowerInput
