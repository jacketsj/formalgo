import BlockFlow.Ipm.Nonlinear.Execution.Inspect

/-! # Compose the trim, hierarchy and guarded numerical method -/
namespace BlockFlow.Ipm.Nonlinear.Execution

open Engine Spec Driver Loop Gen BinaryReplay Raw Adaptive Tape.Installed

variable {I : BlockInstance} {d : Problem I} {a : ℕ}

abbrev Draw (I : BlockInstance) := (I.Coord → ℝ) → List ℕ → ℕ → Code (Cuts I × ℕ)

abbrev Dispatch (d : Problem I) :=
  (s : IpmState I) → Ready d s → Cuts I → List ℕ → ℕ → Code (Reply (IpmState I))

variable (g : Draw I) (k : Dispatch d) (src : CutSource d a)

def DrawCorrect : Prop :=
  ∀ X hX xs i, observe (g X xs i) = BinaryReplay.run xs (src.draw X hX) i

def DispatchCorrect (a : ℕ) : Prop :=
  ∀ (p : Phase) (r : ℕ) (s : IpmState I), Reachable.GammaInv d.schedule (.active p (r+1) s) →
    ∀ h cs xs i, observe (k s h cs xs i) = BinaryReplay.run xs (Tape.fundedTrialM d a h cs) i

def DrawBound (d : Problem I) (hCost G : ℕ) : Prop :=
  ∀ X, InRange I d.R X → ∀ xs i, (g X xs i).Within (opFee hCost) G

def DispatchBound (hCost K : ℕ) : Prop :=
  ∀ (p : Phase) (r : ℕ) (s : IpmState I), Reachable.GammaInv d.schedule (.active p (r+1) s) →
    ∀ h cs xs i, (k s h cs xs i).Within (opFee hCost) K

noncomputable def refine : Refinement I := fun s xs i => do
  let z ← entry d s
  if hz : z.val.2 = true then
    let next ← g z.val.1.X xs i
    k s (z.property.2.mp hz) next.1 xs next.2
  else pure (none,i)

-- Sketch: The scalar guard itself yields the range proof. The
-- hierarchy sees the actual trimmed point. The solver sees the
-- hierarchy's actual cuts and resumes at the returned offset.
theorem refine_correct (hg : DrawCorrect g src) (hk : DispatchCorrect k a) :
    Correct (refine g k) src := by
  intro p r s hs xs i
  rw [refine, observe_bind]
  generalize observe (entry d s) = z
  unfold Tape.Installed.refineM
  split
  next hz =>
    have h := z.property.2.mp hz
    rw [dif_pos h, observe_bind, z.property.1, hg _ h.range, run_bind]
    exact hk p r s hs h _ _ _
  next hz =>
    rw [dif_neg (mt z.property.2.mpr hz)]
    rfl

theorem refine_bounded {hCost G K : ℕ} (hg : DrawBound g d hCost G)
    (hk : DispatchBound k hCost K) :
    Bounded (refine g k) d hCost (inspectFee d + (G + K)) := by
  intro p r s hs xs i
  refine (entry_within d s hCost).bind ?_
  intro z
  split
  next hz =>
    have h := z.property.2.mp hz
    have hr : InRange I d.R z.val.1.X := by rw [z.property.1]; exact h.range
    exact (hg _ hr xs i).bind fun t => hk p r s hs h t.1 xs t.2
  next => exact Method.within_pure _ _

end BlockFlow.Ipm.Nonlinear.Execution
