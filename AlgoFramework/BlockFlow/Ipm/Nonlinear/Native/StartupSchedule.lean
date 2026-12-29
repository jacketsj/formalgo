import BlockFlow.Ipm.Nonlinear.Native.StartupDerived

/-! # Concrete native schedule source

Reserve fifteen cells after the startup controls for the derived
schedule. The saved objective bank, original edge data, dyadic
scale and exponent remain available after these writes. The ten
result coordinates agree with the existing mathematical schedule.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Startup

open Engine NativeReal Applications Applications.Circuit.Reverse.Native
open Gen.Curvature BlockFlow.Gen BlockFlow.Ipm.Nonlinear.Parameters

/-- All fields derived in the fourth native pass. -/
noncomputable def scheduleValues (R : ℝ) (a : ℕ) : Fin 10 → ℝ :=
  Derived.values (dyadicScale R) (scaleBits R) a

theorem schedule_lo (R : ℝ) (a : ℕ) : scheduleValues R a 0 = (scaleSource R).lo := rfl
theorem schedule_hi (R : ℝ) (a : ℕ) : scheduleValues R a 1 = (scaleSource R).hi := rfl
theorem schedule_precision (R : ℝ) (a : ℕ) : scheduleValues R a 2 = (scaleSource R).precision := rfl
theorem schedule_margin (R : ℝ) (a : ℕ) : scheduleValues R a 3 = (scaleSource R).exitMargin := rfl

theorem schedule_halvings (R : ℝ) (a : ℕ) : scheduleValues R a 4 = (scaleSource R).halvings := by
  change 8*(scaleBits R:ℝ) = ((8*scaleBits R:ℕ):ℝ)
  norm_cast

theorem schedule_doublings (R : ℝ) (a : ℕ) : scheduleValues R a 5 = (scaleSource R).doublings := by
  change 12*(scaleBits R:ℝ) = ((12*scaleBits R:ℕ):ℝ)
  norm_cast

theorem schedule_refinements (R : ℝ) (a : ℕ) : scheduleValues R a 6 = (scaleSource R).refinements := by
  change 169*(scaleBits R:ℝ) = ((169*scaleBits R:ℕ):ℝ)
  norm_cast

theorem schedule_trimDepth (R : ℝ) (a : ℕ) : scheduleValues R a 7 = (scaleSource R).trimDepth := by
  change 75*(scaleBits R:ℝ) = ((75*scaleBits R:ℕ):ℝ)
  norm_cast

theorem schedule_retries (R : ℝ) (a : ℕ) : scheduleValues R a 8 = (scaleSource R).retries a := by
  change ((a+15:ℕ):ℝ)*(scaleBits R:ℝ) = (((a+15)*scaleBits R:ℕ):ℝ)
  norm_cast

theorem schedule_cutSize (R : ℝ) (a : ℕ) : scheduleValues R a 9 = (scaleSource R).cutSize := by
  change dyadicScale R^35 = ((2^(35*scaleBits R):ℕ):ℝ)
  rw [dyadicScale_pow,Nat.cast_pow,Nat.cast_ofNat]

def scheduleCode (r a : ℕ) := (code r).thenDo (Derived.code (r+80) (r+76) (r+75) a)

variable (I : BlockInstance) (c : Circuit I.J) (f : Fin I.m → ℝ) (L ε δ : ℝ) (r pad a : ℕ)

private theorem bank_disjoint (hp : 15 ≤ pad) {j : ℕ}
    (hj : (Objective.registers I c (bankAddress I r pad)).contains j) :
    ¬Derived.region (r+80) j := by
  have h := hj.1
  change r+80+pad+5*I.m ≤ j at h
  unfold Derived.region
  omega

/-- Native startup plus all ten fixed derived fields. Reserve
fifteen controls in the concrete source, with no derived scalar
values supplied as input. -/
theorem schedule_runs (hp : 15 ≤ pad) (hc : c.SafeAtZero) (hc' : c.cost = I.totalCost)
    (hx : I.load f ∈ posOrthant) :
    let R := max 2 (I.R f L ε δ)
    ∃ u w, w ≤ 421*I.m+30*I.J+189*c.size+4*scaleBits R+1005 ∧
      (scheduleCode r a).Runs sem (memory I c f L ε δ r pad) u w ∧
      u.read (Objective.valueCell I c (bankAddress I r pad)) = I.objective f ∧
      (∀ j, u.read (Objective.gradientCell I c (bankAddress I r pad) j) =
        costGrad I.totalCost (I.load f) j) ∧
      u.read (r+74) = R ∧ u.read (r+75) = (scaleBits R : ℝ) ∧
      u.read (r+76) = dyadicScale R ∧
      (∀ j : Fin 10, u.read (r+80+j.val) = scheduleValues R a j) ∧
      PreservesOutside (memory I c f L ε δ r pad) u
        (fun j => writes I c r pad j ∨ Derived.region (r+80) j) := by
  intro R
  obtain ⟨v,w,hw,hv,hobj,hgrad,hR,hell,hB,hf⟩ := runs_at I c f L ε δ r pad hc hc' hx
  obtain ⟨u,hu,hs,hkeep⟩ := Derived.runs (r := r+80) (a := a) hB hell
    (by unfold Derived.region; omega) (by unfold Derived.region; omega)
  rw [Derived.fee_eq] at hu
  have hbank : ∀ j, (Objective.registers I c (bankAddress I r pad)).contains j →
      u.read j = v.read j := fun j hj => hkeep j (bank_disjoint I c r pad hp hj)
  change w ≤ 421*I.m+30*I.J+189*c.size+4*scaleBits R+617 at hw
  refine ⟨u,w+388,by omega,hv.thenDo hu,?_,?_,?_,?_,?_,?_,hf.trans hkeep⟩
  · exact (hbank _ (Segment.contains_addr _ _)).trans hobj
  · intro j; exact (hbank _ (Segment.contains_addr _ _)).trans (hgrad j)
  · exact (hkeep _ (by unfold Derived.region; omega)).trans hR
  · exact (hkeep _ (by unfold Derived.region; omega)).trans hell
  · exact (hkeep _ (by unfold Derived.region; omega)).trans hB
  · intro j; exact hs j

end BlockFlow.Ipm.Nonlinear.Native.Startup
