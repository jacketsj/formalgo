import BlockFlow.Ipm.Nonlinear.Parameters.Dispatch.Source
import BlockFlow.Ipm.Nonlinear.Parameters.Dispatch.Sound

/-! # Exact guarded numerical dispatch

A successful dispatch is sound on every ready state. On
scheduled states the two structural cut predicates also fund
both settings searches, giving completeness for Tape.Funded.
-/
namespace BlockFlow.Ipm.Nonlinear.Parameters.Dispatch
open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop
open BlockFlow.Ipm.Nonlinear.Raw BlockFlow.Ipm.Nonlinear.Parameters
open scoped Classical

-- Sketch: When the structural predicates pass, evaluate the
-- input and parameter prefix once. The returned records reach
-- the final guard unchanged.
theorem runM_eval_of (x : Input ℝ) (hs : x.sparse=true) (hl : x.live=true) (z : Output ℝ)
    (hp : evalExact (parametersM
      (evalExact (refineInputM x.shape.m x.shape.J x.shape.cuts x.gamma x.curvature x.epsilon x.quality))
      x.shape.prices x.shape.blocks x.shape.overlap x.shape.width x.shape.rootFuel x.shape.countFuel)=some z) :
    evalExact (runM x)=
      if evalExact (fundedGuardM z.2 x.shape.width x.axis x.epsilon x.stepScale
        x.shape.precisionFuel x.shape.retries x.shape.budget x.sparse x.live) then some z else none := by
  unfold runM
  simp only [hs,hl,Bool.and_self,ite_true,evalExact_bind]
  rw [hp]
  simp only [evalExact_bind]
  split <;> rfl

theorem runM_reject_sparse (x : Input ℝ) (h : x.sparse≠true) : evalExact (runM x)=none := by
  unfold runM
  simp [h]

theorem runM_reject_live (x : Input ℝ) (h : x.live≠true) : evalExact (runM x)=none := by
  unfold runM
  simp [h]

-- Sketch: A present output can only be returned after the
-- structural check, a successful parameter search, and the
-- final numerical check. In that case the very same pair is
-- returned without postprocessing.
theorem runM_success (x : Input ℝ) (z : Output ℝ) (hz : evalExact (runM x)=some z) :
    evalExact (parametersM
      (evalExact (refineInputM x.shape.m x.shape.J x.shape.cuts x.gamma x.curvature x.epsilon x.quality))
      x.shape.prices x.shape.blocks x.shape.overlap x.shape.width x.shape.rootFuel x.shape.countFuel)=some z ∧
    evalExact (fundedGuardM z.2 x.shape.width x.axis x.epsilon x.stepScale
      x.shape.precisionFuel x.shape.retries x.shape.budget x.sparse x.live)=true := by
  by_cases hs : x.sparse=true
  · by_cases hl : x.live=true
    · cases he : evalExact (parametersM
          (evalExact (refineInputM x.shape.m x.shape.J x.shape.cuts x.gamma x.curvature x.epsilon x.quality))
          x.shape.prices x.shape.blocks x.shape.overlap x.shape.width x.shape.rootFuel x.shape.countFuel) with
      | none =>
        unfold runM at hz
        simp only [hs,hl,Bool.and_self,ite_true,evalExact_bind,he,evalExact_pure] at hz
        contradiction
      | some u =>
        rw [runM_eval_of x hs hl u he] at hz
        by_cases hg : evalExact (fundedGuardM u.2 x.shape.width x.axis x.epsilon x.stepScale
          x.shape.precisionFuel x.shape.retries x.shape.budget x.sparse x.live)=true
        · rw [if_pos hg,Option.some.injEq] at hz
          subst z
          exact ⟨rfl,hg⟩
        · simp [hg] at hz
    · rw [runM_reject_live x hl] at hz
      contradiction
  · rw [runM_reject_sparse x hs] at hz
    contradiction

variable {I : BlockInstance} (d : Problem I) (a : Nat)

-- Sketch: Successful parameter searches agree with their
-- mathematical source even off schedule. Substitute this pair
-- into the exact raw numerical guard.
theorem runM_source_sound {s : IpmState I} (h : Ready d s) (cs : Cuts I)
    (sparse live : Bool)
    (ho : sparse=true ↔ CutCoords.Overlap cs (cutOverlap d.R))
    (hl : live=true ↔ ∀ C∈cs,C.Nonempty)
    (z : Output ℝ) (hz : evalExact (runM (sourceInput d a h cs sparse live))=some z) :
    Tape.Funded d a h cs ∧ z=sourceOutput d a s cs := by
  obtain ⟨hp,hg⟩ := runM_success _ _ hz
  change evalExact (parametersM
    (evalExact (refineInputM I.m I.J cs.length (point d s).Γ d.L d.ε (cutQuality d.R a)))
    (publicShape d a cs.length).prices (publicShape d a cs.length).blocks
    (publicShape d a cs.length).overlap (publicShape d a cs.length).width
    (publicShape d a cs.length).rootFuel (publicShape d a cs.length).countFuel)=some z at hp
  rw [refineInputM_eval] at hp
  have he := parametersM_sound _ _ _ _ _ _ _ z.1 z.2 hp
  have hpair : z=sourceOutput d a s cs := by
    apply Prod.ext
    · exact he.1
    · rw [he.2,he.1]
      rfl
  subst z
  exact ⟨(source_fundedGuard_eval d a h cs sparse live ho hl).mp hg,rfl⟩

-- Sketch: False structural Booleans refute Tape.Funded immediately.
-- Otherwise the reachable scheduled gamma and structural bounds
-- fund both settings searches, and the final exact scalar guard
-- agrees with Tape.Funded on every such path.
theorem runM_source_eval {s : IpmState I} (h : Ready d s) (cs : Cuts I)
    {p : Phase} {r : Nat} (hs : Reachable.GammaInv d.schedule (.active p r s))
    (sparse live : Bool)
    (ho : sparse=true ↔ CutCoords.Overlap cs (cutOverlap d.R))
    (hl : live=true ↔ ∀ C∈cs,C.Nonempty) :
    evalExact (runM (sourceInput d a h cs sparse live))=
      if Tape.Funded d a h cs then some (sourceOutput d a s cs) else none := by
  classical
  by_cases hsp : sparse=true
  · by_cases hli : live=true
    · have he : evalExact (parametersM
          (evalExact (refineInputM (sourceInput d a h cs sparse live).shape.m
            (sourceInput d a h cs sparse live).shape.J (sourceInput d a h cs sparse live).shape.cuts
            (sourceInput d a h cs sparse live).gamma (sourceInput d a h cs sparse live).curvature
            (sourceInput d a h cs sparse live).epsilon (sourceInput d a h cs sparse live).quality))
          (sourceInput d a h cs sparse live).shape.prices (sourceInput d a h cs sparse live).shape.blocks
          (sourceInput d a h cs sparse live).shape.overlap (sourceInput d a h cs sparse live).shape.width
          (sourceInput d a h cs sparse live).shape.rootFuel (sourceInput d a h cs sparse live).shape.countFuel)=
            some (sourceOutput d a s cs) := by
        change evalExact (parametersM
          (evalExact (refineInputM I.m I.J cs.length (point d s).Γ d.L d.ε (cutQuality d.R a)))
          (publicShape d a cs.length).prices (publicShape d a cs.length).blocks
          (publicShape d a cs.length).overlap (publicShape d a cs.length).width
          (publicShape d a cs.length).rootFuel (publicShape d a cs.length).countFuel)=_
        rw [refineInputM_eval]
        exact source_parameters_eval d a h cs hs (ho.mp hsp) (hl.mp hli)
      rw [runM_eval_of _ hsp hli _ he]
      change (if evalExact (fundedGuardM (sourceOutput d a s cs).2 (width I)
        (sourceInput d a h cs sparse live).axis d.ε (stepScale d a)
        (Work.bitBudget d a) (chosenRetries d.R a) (Tape.numericalBudget d a) sparse live)
        then some (sourceOutput d a s cs) else none)=_
      have hg := source_fundedGuard_eval d a h cs sparse live ho hl
      by_cases hf : Tape.Funded d a h cs
      · rw [if_pos hf,if_pos (hg.mpr hf)]
      · rw [if_neg hf,if_neg (mt hg.mp hf)]
    · rw [runM_reject_live _ hli,if_neg]
      exact fun hf=>hli (hl.mpr hf.1.live)
  · rw [runM_reject_sparse _ hsp,if_neg]
    exact fun hf=>hsp (ho.mpr hf.1.sparse)

-- Sketch: A present result is equivalent to the raw numerical
-- and structural acceptance predicate.
theorem runM_source_funded {s : IpmState I} (h : Ready d s) (cs : Cuts I)
    {p : Phase} {r : Nat} (hs : Reachable.GammaInv d.schedule (.active p r s))
    (sparse live : Bool)
    (ho : sparse=true ↔ CutCoords.Overlap cs (cutOverlap d.R))
    (hl : live=true ↔ ∀ C∈cs,C.Nonempty) :
    (evalExact (runM (sourceInput d a h cs sparse live))).isSome=true ↔ Tape.Funded d a h cs := by
  classical
  rw [runM_source_eval d a h cs hs sparse live ho hl]
  by_cases hf : Tape.Funded d a h cs <;> simp [hf]

/-- Successful settings are the exact raw fields, available
directly in the returned record for the later saddle trial. -/
theorem runM_source_fields {s : IpmState I} (h : Ready d s) (cs : Cuts I)
    (sparse live : Bool)
    (ho : sparse=true ↔ CutCoords.Overlap cs (cutOverlap d.R))
    (hl : live=true ↔ ∀ C∈cs,C.Nonempty)
    (z : Output ℝ) (hz : evalExact (runM (sourceInput d a h cs sparse live))=some z) :
    Tape.Funded d a h cs ∧ z.1.parameters=Raw.params d s (cutQuality d.R a) cs ∧
      z.1.mu=(saddle d a h cs).mu ∧ z.2.raw=config d a h cs := by
  obtain ⟨hf,hz⟩ := runM_source_sound d a h cs sparse live ho hl z hz
  subst z
  exact ⟨hf,sourceOutput_params d a s cs,sourceOutput_mu d a h cs,sourceOutput_settings d a h cs⟩

end BlockFlow.Ipm.Nonlinear.Parameters.Dispatch
