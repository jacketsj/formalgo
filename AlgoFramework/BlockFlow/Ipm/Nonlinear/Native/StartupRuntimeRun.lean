import BlockFlow.Ipm.Nonlinear.Native.StartupRuntimeSchedule
import BlockFlow.Ipm.Nonlinear.Native.StartupRuntimeTrial
import BlockFlow.Block.Components.Instance
import BlockFlow.Ipm.Nonlinear.Execution.Regularizer.PublicLimit

/-! # Native startup for the joined graph's public counts

Compute the scale from the original graph, even when disconnected.
Read the joined vertex count and block width as explicit runtime
metadata, and use them in the trial cap. The risk exponent is the
only fixed numerical parameter of the code. The original objective
and gradient bank remains available throughout.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Startup

open Engine NativeReal IndexedExpr NativeReal.RegisterProgram
open Applications Applications.Circuit.Reverse.Native
open BlockFlow.Gen Gen.Curvature BlockFlow.Ipm.Nonlinear.Parameters
open BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Driver

def fuelCode (r ell a : ℕ) : Code :=
  (constant r ((cutDegree a+32:ℕ):ℝ)).thenDo (binary .mul r r ell)

def runtimeCode (r width joinedN a : ℕ) : Code :=
  ((scheduleCode r a).thenDo (RuntimeTrial.code (r+95) joinedN (r+29) (r+38) (r+75) (r+39) width a)).thenDo
    (fuelCode (r+118) (r+75) a)

def runtimeWrites (I : BlockInstance) (c : Circuit I.J) (r pad j : ℕ) : Prop :=
  (writes I c r pad j ∨ Derived.region (r+80) j) ∨ RuntimeTrial.region (r+95) j ∨ j=r+118

variable {I : BlockInstance} {f : Fin I.m → ℝ} {L ε δ : ℝ}
variable (c : Circuit I.J) (r pad width joinedN a : ℕ) {t : Memory}

private theorem numeric_kept {j : ℕ} (hj : 29 ≤ j) (hk : j ≤ 39) :
    ¬(writes I c r pad (r+j) ∨ Derived.region (r+80) (r+j)) := by
  simp only [writes,Objective.writes,Scatter.Plan.writeSet,Loads.plan,Scale.plan,scratch,
    Segment.contains,reserved,Objective.registers,Scale.Doubling.region,Derived.region]
  have hb : r+80 ≤ bankAddress I r pad := by change r+80 ≤ r+80+pad+5*I.m; omega
  omega

theorem before_kept {j : ℕ} (hj : j < r) : ¬runtimeWrites I c r pad j := by
  simp only [runtimeWrites,writes,Objective.writes,Scatter.Plan.writeSet,Loads.plan,Scale.plan,
    scratch,Segment.contains,reserved,Objective.registers,Scale.Doubling.region,
    Derived.region,RuntimeTrial.region,TrialCount.region]
  have hb : r+80 ≤ bankAddress I r pad := by change r+80 ≤ r+80+pad+5*I.m; omega
  omega

private theorem fuel_runs {t : Memory} {ellCell d dst : ℕ} (h : t.read ellCell = (d:ℝ))
    (hsep : ellCell ≠ dst) :
    ∃ u, (fuelCode dst ellCell a).Runs sem t u 2 ∧
      u.read dst = (((cutDegree a+32)*d:ℕ):ℝ) ∧ PreservesOutside t u (fun j => j=dst) := by
  let v := t.write dst ((cutDegree a+32:ℕ):ℝ)
  have he : v.read ellCell = (d:ℝ) := by simp [v,Formalgo.Tape.write,hsep,h]
  let u := v.write dst (((cutDegree a+32)*d:ℕ):ℝ)
  have hf : (binary .mul dst dst ellCell).Runs sem v u 1 := by
    have hd : v.read dst = ((cutDegree a+32:ℕ):ℝ) := by simp [v,Formalgo.Tape.write]
    simpa [u,evalOp,hd,he,Nat.cast_mul] using binary_runs v .mul dst dst ellCell
  refine ⟨u,(constant_runs t dst _).thenDo hf,by simp [u,Formalgo.Tape.write],?_⟩
  intro j hj
  simp [u,v,Formalgo.Tape.write,hj]

/-- The exact model counts are those of the joined problem, while
its canonical scale is computed from the original graph. The
runtime metadata needs only the joined dimension and block width;
no connectedness certificate for the original graph is required. -/
theorem runtime_runs (ha : Aligned I c f L ε δ r pad t) (hp : 39 ≤ pad)
    (hwpos : width < r) (hnpos : joinedN < r)
    (hw : t.read width = (Raw.width (I.join f):ℝ)) (hn : t.read joinedN = ((I.join f).n:ℝ))
    (hf : I.StrictlyFeasible f) (hc : I.SmoothCosts L) (hm : 1 ≤ I.m)
    (he : 0 < ε ∧ ε ≤ 1) (hd : 0 < δ) (hsafe : c.SafeAtZero) (hcost : c.cost = I.totalCost) :
    let d := BlockInstance.joinProblem hf hc hm he hd
    ∃ u w, w ≤ 421*I.m+30*I.J+189*c.size+4*scaleBits d.R+1090+
        54*trialStepsFuel a (scaleBits d.R) ∧ (runtimeCode r width joinedN a).Runs sem t u w ∧
      u.read (Objective.valueCell I c (bankAddress I r pad)) = I.objective f ∧
      (∀ j, u.read (Objective.gradientCell I c (bankAddress I r pad) j) = costGrad I.totalCost (I.load f) j) ∧
      u.read (r+74) = d.R ∧ u.read (r+75) = ((Execution.counts d a).ell:ℝ) ∧
      u.read (r+76) = dyadicScale d.R ∧
      (∀ j : Fin 10, u.read (r+80+j.val) = scheduleValues d.R a j) ∧
      u.read (r+106) = ((Execution.counts d a).steps:ℝ) ∧
      u.read (r+118) = (Execution.Regularizer.publicFuel d a:ℝ) ∧
      PreservesOutside t u (runtimeWrites I c r pad) := by
  intro d
  obtain ⟨v,w,hwork,hv,hobj,hgrad,hR,hell,hB,hs,hkeep⟩ :=
    schedule_runs_aligned I c f L ε δ r pad a ha (by omega) hsafe hcost hf.positive
  have hscale : d.R = max 2 (I.R f L ε δ) := rfl
  rw [← hscale] at hwork hR hell hB hs
  have hwidth : v.read width = (Raw.width (I.join f):ℝ) :=
    (hkeep _ (fun hh => before_kept c r pad hwpos (.inl hh))).trans hw
  have hjoined : v.read joinedN = ((I.join f).n:ℝ) :=
    (hkeep _ (fun hh => before_kept c r pad hnpos (.inl hh))).trans hn
  have hreg (j : ℕ) (hj : 29 ≤ j) (hk : j ≤ 39) :=
    (hkeep _ (numeric_kept c r pad hj hk)).trans (aligned_reg I c f L ε δ r pad ha j (by omega))
  have hM : v.read (r+29) = ((I.join f).m:ℝ) := (hreg 29 (by omega) (by omega)).trans rfl
  have hL : v.read (r+38) = d.L := (hreg 38 (by omega) (by omega)).trans rfl
  have hε : v.read (r+39) = d.ε := (hreg 39 (by omega) (by omega)).trans rfl
  obtain ⟨u,z,hz,hu,hsteps,hkeep'⟩ := RuntimeTrial.runs d a (r := r+95) hjoined hM hL hell hε hwidth
    (by unfold RuntimeTrial.region; omega) (by unfold RuntimeTrial.region; omega)
    (by unfold RuntimeTrial.region; omega) (by unfold RuntimeTrial.region; omega)
    (by unfold RuntimeTrial.region; omega) (by unfold RuntimeTrial.region; omega)
  have h'ell : u.read (r+75) = (scaleBits d.R:ℝ) :=
    (hkeep' _ (by unfold RuntimeTrial.region; omega)).trans hell
  obtain ⟨s,hs',hfu,hkeep''⟩ := fuel_runs a (dst := r+118) h'ell (by omega : r+75 ≠ r+118)
  have hlater : PreservesOutside v s (fun j => RuntimeTrial.region (r+95) j ∨ j=r+118) := hkeep'.trans hkeep''
  have hbank : ∀ j, (Objective.registers I c (bankAddress I r pad)).contains j → s.read j = v.read j := by
    intro j hj
    apply hlater
    have h := hj.1
    change r+80+pad+5*I.m ≤ j at h
    unfold RuntimeTrial.region; omega
  refine ⟨s,w+z+2,by omega,(hv.thenDo hu).thenDo hs',?_,?_,?_,?_,?_,?_,?_,hfu,hkeep.trans hlater⟩
  · exact (hbank _ (Segment.contains_addr _ _)).trans hobj
  · intro j; exact (hbank _ (Segment.contains_addr _ _)).trans (hgrad j)
  · exact (hlater _ (by unfold RuntimeTrial.region; omega)).trans hR
  · exact (hlater _ (by unfold RuntimeTrial.region; omega)).trans hell
  · exact (hlater _ (by unfold RuntimeTrial.region; omega)).trans hB
  · intro j; have := j.isLt; exact (hlater _ (by unfold RuntimeTrial.region; omega)).trans (hs j)
  · exact (hkeep'' _ (by omega)).trans hsteps

end BlockFlow.Ipm.Nonlinear.Native.Startup
