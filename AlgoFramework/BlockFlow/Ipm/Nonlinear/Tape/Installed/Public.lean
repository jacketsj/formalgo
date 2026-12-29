import BlockFlow.Ipm.Nonlinear.Tape.Installed.Hierarchy
import BlockFlow.Ipm.Nonlinear.Tape.Installed.Solve
import BlockFlow.Ipm.Nonlinear.Tape.BoolTape
import BlockFlow.Ipm.Driver.CutSize

/-! # Solver tape with a near-linear hierarchy allowance

Instantiate the shared controller with the actual rounded
local hierarchy. All of its local sign requests and all guarded
numerical retry digits use the same natural-word tape. The
hierarchy's allowance is linear in the input incidence size
times a polynomial in the public scale logarithm.
-/
namespace BlockFlow.Ipm.Nonlinear.Tape.Installed

open Engine Engine.Independent BlockFlow.Gen Driver Loop Gen.Curvature
open BlockFlow.Impl.Services BlockFlow.Impl.Hierarchy BlockFlow.Approx.Level

variable (a : ℕ)

-- Sketch: The installed hierarchy coefficient is polylogarithmic
-- in cutSize R. Its size logarithm is bounded by 37 scaleBits R.
-- Connectedness supplies n≤2m in the remaining linear factor.
theorem hierarchy_nearlinear :
    ∃ C k : ℕ, ∀ {I : BlockInstance} (d : Problem I),
      installedHierarchyBudget d a ≤ C * (I.m+1) * (scaleBits d.R+1)^k := by
  obtain ⟨C,k,h⟩ := (graphCoefficient_polylog a).bound
  refine ⟨7*C*37^k,k,?_⟩
  intro I d
  have hm : 1 ≤ I.m := by exact_mod_cast d.edges
  have hn := Work.size_le d.connected hm
  have hs : 1 + (I.n+I.m) + 2*(I.m+I.m) ≤ 7*(I.m+1) := by omega
  have hl := cut_logCount_le d.data.two_le
  unfold installedHierarchyBudget
  calc
    _ ≤ (C * (logCount (cutSize d.R)+1)^k) * (7*(I.m+1)) :=
      Nat.mul_le_mul (h _) hs
    _ ≤ (C * (37*(scaleBits d.R+1))^k) * (7*(I.m+1)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) k))
    _ = _ := by rw [mul_pow]; ring

variable {I : BlockInstance} (d : Problem I)

noncomputable def installedBudget : ℕ := totalBudget (source d a)

theorem installedBudget_eq :
    installedBudget a d = actionLimit d.schedule * (installedHierarchyBudget d a + numericalBudget d a) :=
  rfl

noncomputable def installedTape : List ℕ → ℕ → Option (ExitResult I) × ℕ :=
  solveTape (source d a)

theorem installedTape_count (xs : List ℕ) (i : ℕ) :
    i ≤ (installedTape a d xs i).2 ∧ (installedTape a d xs i).2 ≤ i + installedBudget a d :=
  solveTape_count (source d a) xs i

theorem installedTape_certified (xs : List ℕ) (i : ℕ) {out : ExitResult I}
    (h : (installedTape a d xs i).1 = some out) :
    I.Certified d.ε d.δ out.flow out.price :=
  solveTape_certified (source d a) xs i h

theorem installedTape_boolLaw (N : ℕ) (h : installedBudget a d ≤ N) :
    (tapePMF (Law.uniform Bool) N).map (fun xs => (installedTape a d (xs.map boolWord) 0).1) =
      solveLaw (source d a) := by
  rw [← solveTape_law (source d a) N h, ← uniform_tape_equiv finTwoEquiv.symm N, PMF.map_comp]
  congr 1
  funext xs
  simp only [Function.comp_def,List.map_map]
  rfl

theorem installedTape_boolAlmost (N : ℕ) (h : installedBudget a d ≤ N) :
    Almost (tapePMF (Law.uniform Bool) N)
      (fun xs => (installedTape a d (xs.map boolWord) 0).1 ≠ none)
      (ENNReal.ofReal (1 / d.R ^ a)) := by
  have hf := solveLaw_failure (source d a)
  rw [← installedTape_boolLaw a d N h, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply] at hf
  simpa [Almost, Set.preimage] using hf

end BlockFlow.Ipm.Nonlinear.Tape.Installed
