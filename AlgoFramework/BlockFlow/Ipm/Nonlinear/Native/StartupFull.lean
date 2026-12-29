import BlockFlow.Ipm.Nonlinear.Native.StartupSchedule
import BlockFlow.Ipm.Nonlinear.Native.StartupTrialCount
import BlockFlow.Ipm.Nonlinear.Execution.Counts

/-! # Native startup including the public execution counts

After the derived schedule fields, reserve another 23 control
cells for the actual trial-count computation. The declared width
and risk exponent are discrete public parameters. The computed
scale exponent and original numerical inputs are read in place.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Startup

open Engine NativeReal IndexedExpr NativeReal.RegisterProgram
open Applications Applications.Circuit.Reverse.Native
open BlockFlow.Gen Gen.Curvature BlockFlow.Ipm.Nonlinear.Parameters
open BlockFlow.Ipm.Nonlinear

/-- The source offsets are fixed; the public discrete parameters
are used as literals by the cap computation. -/
def fullCode (r k a : ℕ) : Code :=
  (scheduleCode r a).thenDo (TrialCount.code (r+95) (r+37) (r+29) (r+38) (r+75) (r+39) k a)

variable {I : BlockInstance} (d : Problem I) (c : Circuit I.J) (r pad a : ℕ)

private theorem numeric_kept {j : ℕ} (hj : 29 ≤ j) (hk : j ≤ 39) :
    ¬(writes I c r pad (r+j) ∨ Derived.region (r+80) (r+j)) := by
  simp only [writes,Objective.writes,Scatter.Plan.writeSet,Loads.plan,
    Scale.plan,scratch,Segment.contains,reserved,Objective.registers,Scale.Doubling.region,Derived.region]
  have hb : r+80 ≤ bankAddress I r pad := by change r+80 ≤ r+80+pad+5*I.m; omega
  omega

/-- Concrete startup has the same exponent and trial ceiling as
Execution.counts for the represented canonical data scale. The
38 reserved controls cover both the derived and count services. -/
theorem full_runs (hp : 38 ≤ pad) (hc : c.SafeAtZero) (hc' : c.cost = I.totalCost)
    (hR : d.R = max 2 (I.R d.f0 d.L d.ε d.δ)) :
    ∃ u w, w ≤ 421*I.m+30*I.J+189*c.size+4*scaleBits d.R+1088+
        54*trialStepsFuel a (scaleBits d.R) ∧
      (fullCode r (Raw.width I) a).Runs sem (memory I c d.f0 d.L d.ε d.δ r pad) u w ∧
      u.read (Objective.valueCell I c (bankAddress I r pad)) = I.objective d.f0 ∧
      (∀ j, u.read (Objective.gradientCell I c (bankAddress I r pad) j) =
        costGrad I.totalCost (I.load d.f0) j) ∧
      u.read (r+74) = d.R ∧ u.read (r+75) = ((Execution.counts d a).ell : ℝ) ∧
      u.read (r+76) = dyadicScale d.R ∧
      (∀ j : Fin 10, u.read (r+80+j.val) = scheduleValues d.R a j) ∧
      u.read (r+106) = ((Execution.counts d a).steps : ℝ) ∧
      PreservesOutside (memory I c d.f0 d.L d.ε d.δ r pad) u
        (fun j => (writes I c r pad j ∨ Derived.region (r+80) j) ∨ TrialCount.region (r+95) j) := by
  obtain ⟨v,w,hw,hv,hobj,hgrad,hscale,hell,hB,hs,hf⟩ :=
    schedule_runs I c d.f0 d.L d.ε d.δ r pad a (by omega) hc hc' d.feasible.positive
  rw [← hR] at hw hscale hell hB hs
  have hreg (j : ℕ) (hj : 29 ≤ j) (hk : j ≤ 39) :
      v.read (r+j) = (header I c d.L d.ε d.δ r pad).getD j 0 :=
    (hf _ (numeric_kept c r pad hj hk)).trans (input_reg I c d.f0 d.L d.ε d.δ r pad j (by omega))
  have hn : v.read (r+37) = (I.n:ℝ) := (hreg 37 (by omega) (by omega)).trans rfl
  have hm : v.read (r+29) = (I.m:ℝ) := (hreg 29 (by omega) (by omega)).trans rfl
  have hL : v.read (r+38) = d.L := (hreg 38 (by omega) (by omega)).trans rfl
  have he : v.read (r+39) = d.ε := (hreg 39 (by omega) (by omega)).trans rfl
  obtain ⟨u,z,hz,hu,hsteps,hkeep⟩ := TrialCount.runs d a (r := r+95) hn hm hL hell he
    (by unfold TrialCount.region; omega) (by unfold TrialCount.region; omega)
    (by unfold TrialCount.region; omega) (by unfold TrialCount.region; omega)
    (by unfold TrialCount.region; omega)
  have hbank : ∀ j, (Objective.registers I c (bankAddress I r pad)).contains j →
      u.read j = v.read j := by
    intro j hj
    apply hkeep
    have h := hj.1
    change r+80+pad+5*I.m ≤ j at h
    unfold TrialCount.region
    omega
  refine ⟨u,w+z,by omega,hv.thenDo hu,?_,?_,?_,?_,?_,?_,hsteps,hf.trans hkeep⟩
  · exact (hbank _ (Segment.contains_addr _ _)).trans hobj
  · intro j; exact (hbank _ (Segment.contains_addr _ _)).trans (hgrad j)
  · exact (hkeep _ (by unfold TrialCount.region; omega)).trans hscale
  · exact (hkeep _ (by unfold TrialCount.region; omega)).trans hell
  · exact (hkeep _ (by unfold TrialCount.region; omega)).trans hB
  · intro j
    have := j.isLt
    exact (hkeep _ (by unfold TrialCount.region; omega)).trans (hs j)

end BlockFlow.Ipm.Nonlinear.Native.Startup
