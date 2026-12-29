import BlockFlow.Ipm.Nonlinear.Native.StartupScaleInput

/-! # Native startup from original graph and circuit data

Run the shared objective interpreter once, compute the data scale
using its saved objective cell, and double until the actual scale
comparison succeeds. The objective and gradient remain in their
original bank for the next numerical service.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Startup

open Engine NativeReal IndexedExpr IndexLoop
open Applications Applications.Circuit.Reverse.Native Gen.Curvature BlockFlow.Gen

def code (r : ℕ) : Code :=
  (Objective.code r).thenDo (Scale.dyadicCode (r+28) (r+74) (r+75))

def writes (I : BlockInstance) (c : Circuit I.J) (r pad i : ℕ) : Prop :=
  Objective.writes I c r (bankAddress I r pad) i ∨
    (Scale.plan (r+28)).writeSet (Scale.output (r+74)) i ∨ Scale.Doubling.region (r+75) i

variable (I : BlockInstance) (c : Circuit I.J) (f : Fin I.m → ℝ) (L ε δ : ℝ) (r pad : ℕ)

-- Sketch: The follow-on scale and doubling blocks use only control
-- cells before the original edge columns, which precede the bank.
private theorem bank_kept {j : ℕ} (h : (Objective.registers I c (bankAddress I r pad)).contains j) :
    ¬((Scale.plan (r+28)).writeSet (Scale.output (r+74)) j ∨ Scale.Doubling.region (r+75) j) := by
  have hj : r+80 ≤ j := by
    have h' := h.1
    change r+80+pad+5*I.m ≤ j at h'
    omega
  simp only [Scatter.Plan.writeSet,Scale.plan,scratch,Segment.contains,Scale.Doubling.region]
  omega

/-- The concrete source implements all three native passes with
one shared bank. The bound includes each indexed read, arithmetic
instruction, comparison, and the terminating doubling test. -/
theorem runs_at (hc : c.SafeAtZero) (hc' : c.cost = I.totalCost) (hx : I.load f ∈ posOrthant) :
    let R := max 2 (I.R f L ε δ)
    ∃ u w, w ≤ 421*I.m+30*I.J+189*c.size+4*scaleBits R+617 ∧
      (code r).Runs sem (memory I c f L ε δ r pad) u w ∧
      u.read (Objective.valueCell I c (bankAddress I r pad)) = I.objective f ∧
      (∀ j, u.read (Objective.gradientCell I c (bankAddress I r pad) j) =
        costGrad I.totalCost (I.load f) j) ∧
      u.read (r+74) = R ∧ u.read (r+75) = (scaleBits R : ℝ) ∧
      u.read (r+76) = dyadicScale R ∧
      PreservesOutside (memory I c f L ε δ r pad) u (writes I c r pad) := by
  intro R
  obtain ⟨v,w,hw,hv,hval,hgrad,hf⟩ := (installedObjective I c f L ε δ r pad).runs hc hx
  have hv' : v.read (Objective.valueCell I c (bankAddress I r pad)) = I.objective f :=
    hval.trans (congrFun hc' (I.load f))
  have hgrad' (j : Fin I.J) : v.read (Objective.gradientCell I c (bankAddress I r pad) j) =
      costGrad I.totalCost (I.load f) j := by rw [hgrad,hc']
  have h := scaleInput I c f L ε δ r pad hf hv'
  obtain ⟨u,hu,hR,hell,hB,_,hkeep⟩ := h.dyadic_runs (s := r+75) (by
    unfold Scale.Doubling.region; omega)
  have hbank : ∀ j, (Objective.registers I c (bankAddress I r pad)).contains j →
      u.read j = v.read j := fun j hj => hkeep j (bank_kept I c r pad hj)
  refine ⟨u,w+(390*I.m+4*scaleBits R+610),by omega,hv.thenDo hu,?_,?_,hR,hell,hB,hf.trans hkeep⟩
  · exact (hbank _ (Segment.contains_addr _ _)).trans hv'
  · intro j
    exact (hbank _ (Segment.contains_addr _ _)).trans (hgrad' j)

end BlockFlow.Ipm.Nonlinear.Native.Startup
