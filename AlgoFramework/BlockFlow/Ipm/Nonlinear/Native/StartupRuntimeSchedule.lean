import BlockFlow.Ipm.Nonlinear.Native.StartupRuntimeInput

/-! # Startup schedule in an enclosing runtime memory

This is the original startup program, with the same data suffix,
but its proof preserves extra runtime data before the installed
region. All scalar operations and their native prices are unchanged.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Startup

open Engine NativeReal IndexedExpr IndexLoop
open Applications Applications.Circuit.Reverse.Native Gen.Curvature BlockFlow.Gen

variable (I : BlockInstance) (c : Circuit I.J) (f : Fin I.m → ℝ) (L ε δ : ℝ) (r pad a : ℕ)
variable {t : Memory}

private theorem bank_kept_runtime {j : ℕ}
    (h : (Objective.registers I c (bankAddress I r pad)).contains j) :
    ¬((Scale.plan (r+28)).writeSet (Scale.output (r+74)) j ∨ Scale.Doubling.region (r+75) j) := by
  have hj : r+80 ≤ j := by
    have h' := h.1
    change r+80+pad+5*I.m ≤ j at h'
    omega
  simp only [Scatter.Plan.writeSet,Scale.plan,scratch,Segment.contains,Scale.Doubling.region]
  omega

theorem runs_aligned (ha : Aligned I c f L ε δ r pad t)
    (hc : c.SafeAtZero) (hc' : c.cost = I.totalCost) (hx : I.load f ∈ posOrthant) :
    let R := max 2 (I.R f L ε δ)
    ∃ u w, w ≤ 421*I.m+30*I.J+189*c.size+4*scaleBits R+617 ∧
      (code r).Runs sem t u w ∧
      u.read (Objective.valueCell I c (bankAddress I r pad)) = I.objective f ∧
      (∀ j, u.read (Objective.gradientCell I c (bankAddress I r pad) j) =
        costGrad I.totalCost (I.load f) j) ∧
      u.read (r+74) = R ∧ u.read (r+75) = (scaleBits R : ℝ) ∧
      u.read (r+76) = dyadicScale R ∧ PreservesOutside t u (writes I c r pad) := by
  intro R
  obtain ⟨v,w,hw,hv,hval,hgrad,hf⟩ := (installed_aligned I c f L ε δ r pad ha).runs hc hx
  have hv' : v.read (Objective.valueCell I c (bankAddress I r pad)) = I.objective f :=
    hval.trans (congrFun hc' (I.load f))
  have hgrad' (j : Fin I.J) : v.read (Objective.gradientCell I c (bankAddress I r pad) j) =
      costGrad I.totalCost (I.load f) j := by rw [hgrad,hc']
  have h := scaleInput_aligned I c f L ε δ r pad ha hf hv'
  obtain ⟨u,hu,hR,hell,hB,_,hkeep⟩ := h.dyadic_runs (s := r+75) (by
    unfold Scale.Doubling.region; omega)
  have hbank : ∀ j, (Objective.registers I c (bankAddress I r pad)).contains j →
      u.read j = v.read j := fun j hj => hkeep j (bank_kept_runtime I c r pad hj)
  refine ⟨u,w+(390*I.m+4*scaleBits R+610),by omega,hv.thenDo hu,?_,?_,hR,hell,hB,hf.trans hkeep⟩
  · exact (hbank _ (Segment.contains_addr _ _)).trans hv'
  · intro j; exact (hbank _ (Segment.contains_addr _ _)).trans (hgrad' j)

theorem schedule_runs_aligned (ha : Aligned I c f L ε δ r pad t) (hp : 15 ≤ pad)
    (hc : c.SafeAtZero) (hc' : c.cost = I.totalCost) (hx : I.load f ∈ posOrthant) :
    let R := max 2 (I.R f L ε δ)
    ∃ u w, w ≤ 421*I.m+30*I.J+189*c.size+4*scaleBits R+1005 ∧
      (scheduleCode r a).Runs sem t u w ∧
      u.read (Objective.valueCell I c (bankAddress I r pad)) = I.objective f ∧
      (∀ j, u.read (Objective.gradientCell I c (bankAddress I r pad) j) =
        costGrad I.totalCost (I.load f) j) ∧
      u.read (r+74) = R ∧ u.read (r+75) = (scaleBits R : ℝ) ∧
      u.read (r+76) = dyadicScale R ∧
      (∀ j : Fin 10, u.read (r+80+j.val) = scheduleValues R a j) ∧
      PreservesOutside t u (fun j => writes I c r pad j ∨ Derived.region (r+80) j) := by
  intro R
  obtain ⟨v,w,hw,hv,hobj,hgrad,hR,hell,hB,hf⟩ := runs_aligned I c f L ε δ r pad ha hc hc' hx
  obtain ⟨u,hu,hs,hkeep⟩ := Derived.runs (r := r+80) (a := a) hB hell
    (by unfold Derived.region; omega) (by unfold Derived.region; omega)
  rw [Derived.fee_eq] at hu
  have hbank : ∀ j, (Objective.registers I c (bankAddress I r pad)).contains j →
      u.read j = v.read j := by
    intro j hj
    apply hkeep
    have hb := hj.1
    change r+80+pad+5*I.m ≤ j at hb
    unfold Derived.region
    omega
  change w ≤ 421*I.m+30*I.J+189*c.size+4*scaleBits R+617 at hw
  refine ⟨u,w+388,by omega,hv.thenDo hu,?_,?_,?_,?_,?_,?_,hf.trans hkeep⟩
  · exact (hbank _ (Segment.contains_addr _ _)).trans hobj
  · intro j; exact (hbank _ (Segment.contains_addr _ _)).trans (hgrad j)
  · exact (hkeep _ (by unfold Derived.region; omega)).trans hR
  · exact (hkeep _ (by unfold Derived.region; omega)).trans hell
  · exact (hkeep _ (by unfold Derived.region; omega)).trans hB
  · intro j; exact hs j

end BlockFlow.Ipm.Nonlinear.Native.Startup
