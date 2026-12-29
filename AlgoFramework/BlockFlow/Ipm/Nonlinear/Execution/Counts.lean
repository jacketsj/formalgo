import BlockFlow.Ipm.Nonlinear.Tape.Installed.Public
import BlockFlow.Ipm.Nonlinear.Setup.Input
import BlockFlow.Ipm.Nonlinear.Parameters.PublicCountFuel
import BlockFlow.Ipm.Nonlinear.Execution.Launch

/-! # Public schedule and numerical tape reservation

The driver uses the length of the supplied bit array as a doubling
search limit. The installed bit budget always funds this search.
The search does not consume any of the bits.
-/
namespace BlockFlow.Ipm.Nonlinear.Execution

open Engine Spec Driver Loop Gen BinaryReplay Raw Adaptive Tape.Installed

variable {I : BlockInstance} {d : Problem I} {a : ℕ}

open Parameters

structure Counts where
  ell : ℕ
  steps : ℕ

noncomputable def counts (d : Problem I) (a : ℕ) : Counts :=
  ⟨scaleBits d.R, Tape.trialSteps d a⟩

theorem budget_funds_scale (d : Problem I) (a : ℕ) :
    scaleBits d.R ≤ installedBudget a d := by
  have hh : 0 < installedHierarchyBudget d a := by
    unfold installedHierarchyBudget Impl.Hierarchy.hierarchyPolynomial
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Approx.Level.logCount_pos _))
      (Nat.add_pos_left (by decide) _)) (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _)
  rw [installedBudget_eq]
  refine le_trans ?_ (Nat.le_mul_of_pos_right _ (Nat.add_pos_left hh _))
  unfold actionLimit
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  change scaleBits d.R ≤ 169 * scaleBits d.R + 1
  omega

-- The caller supplies the vertex count before joining components.
noncomputable def countsM (n : ℕ) (d : Problem I) (a : ℕ) (c : Costs I)
    (fuel : ℕ) : Method (OpRet ℝ) (Option Counts) := do
  match ← Setup.inputM n I.group I.lower I.upper I.coeff d.f0 d.L d.ε d.δ c.calls fuel with
  | none => pure none
  | some p =>
    let t ← trialStepsM I.n I.m (width I) p.ell a
      (trialStepsFuel a p.ell) d.L d.ε
    pure (t.map fun n => ⟨p.ell,n⟩)

variable (n : ℕ) (d : Problem I) (a : ℕ) (c : Costs I) (fuel : ℕ)
  (hs : evalExact (Setup.inputM n I.group I.lower I.upper I.coeff d.f0 d.L d.ε d.δ
    c.calls fuel) = some (scaleSource d.R))

include hs

theorem counts_eval : evalExact (countsM n d a c fuel) = some (counts d a) := by
  rw [countsM, evalExact_bind, hs]
  change evalExact (do
    let t ← trialStepsM I.n I.m (width I) (scaleBits d.R) a
      (trialStepsFuel a (scaleBits d.R)) d.L d.ε
    pure (t.map fun n => Counts.mk (scaleBits d.R) n)) = _
  rw [evalExact_bind, trialStepsM_public, evalExact_pure]
  rfl

noncomputable def countFee (d : Problem I) (a T fuel : ℕ) :=
  Setup.inputFee I.m I.J I.K T fuel + (8 + 6 * (trialStepsFuel a (scaleBits d.R) + 2))

omit hs in
private theorem startup_within (p : Method (OpRet ℝ) (Option (ScaleOutput ℝ))) (x : ScaleOutput ℝ)
    (g : ℕ → Method (OpRet ℝ) (Option ℕ)) (u v hCost : ℕ)
    (hx : evalExact p = some x) (hp : p.Within (opFee hCost) u)
    (hg : (g x.ell).Within (opFee hCost) v) :
    ((do
      match ← p with
      | none => pure none
      | some y =>
        let t ← g y.ell
        pure (t.map fun k => Counts.mk y.ell k) : Method (OpRet ℝ) (Option Counts)).link exact).Within
      (opFee hCost) (u + v) := by
  rw [Method.link_bind]
  refine (link_exact_within hp).bind_ensures (link_exact_eval _) ?_
  intro z hz
  rw [hz, hx]
  apply link_exact_within
  exact hg.bind (m := 0) fun _ => Method.within_pure _ _

theorem counts_within {hCost T : ℕ} (hc : c.Priced hCost T) :
    ((countsM n d a c fuel).link exact).Within (opFee hCost) (countFee d a T fuel) :=
  startup_within _ _ (fun b => trialStepsM I.n I.m (width I) b a (trialStepsFuel a b) d.L d.ε)
    _ _ hCost hs
    (Setup.input_within n I.group I.lower I.upper I.coeff d.f0 d.L d.ε d.δ
      c.calls fuel hCost T c.valid hc)
    (trialStepsM_within I.n I.m (width I) (scaleBits d.R) a
      (trialStepsFuel a (scaleBits d.R)) hCost d.L d.ε)

end BlockFlow.Ipm.Nonlinear.Execution
