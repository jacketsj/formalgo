import BlockFlow.Ipm.Nonlinear.Native.CertificateInput

/-! # Run the physical correction pass and recover the certificate

The accumulator starts at zero and receives exactly one correction
per edge, including loops and repeated group IDs. The final value
is the correction from the original mathematical certificate. The
frame law preserves all supplied edge, price and gradient data.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Certificate

open Engine NativeReal IndexedExpr IndexLoop
open Gen.Curvature

variable {I : BlockInstance} {r base : ℕ} {t : Memory}
    {f : Fin I.m → ℝ} {g : Fin I.J → ℝ} {p : Fin I.n → ℝ}

-- Sketch: Every update writes the unique output coordinate,
-- adding just its own edge's correction to the current value.
private theorem fold_sum (is : List (Fin I.m)) (a : Fin (output base).length → ℝ) :
    (is.foldl (Scatter.update (output base) (fun _ => 0)
      (fun a i => a 0 + term I f g p i)) a) 0 =
      a 0 + (is.map (term I f g p)).sum := by
  induction is generalizing a with
  | nil => simp
  | cons i is ih =>
    rw [List.foldl_cons,ih,List.map_cons,List.sum_cons]
    simp [Scatter.update,add_assoc]

/-- Exact instruction count for clearing the one-cell output,
then applying the fixed-size edge correction to all m rows. -/
theorem Input.runs (h : Input I r base t f g p) :
    ∃ u, (code r).Runs sem t u (86*I.m+9) ∧
      u.read base = ∑ e, term I f g p e ∧
      PreservesOutside t u ((plan r).writeSet (output base)) ∧ Cursor r I.m I.m u := by
  obtain ⟨u,hu,hr,hf,hend⟩ := Scatter.initialized_runs (plan r) (output base) t (base := r+12) (len := r+13)
    (fun _ => 0) (fun a i => a 0 + term I f g p i) h.after (by change 4 ≤ 16; decide)
    h.outBase (by simpa using h.count) (by simp [plan]) (by simp [plan]) h.cursor h.correct
  refine ⟨u,?_,?_,hf,hend⟩
  · rw [show 86*I.m+9 = 3*(output base).length+5+(((plan r).cost+2)*I.m+1) by
      rw [plan_cost]; change 86*I.m+9 = 3*1+5+(86*I.m+1); omega]
    exact hu
  · have h0 := hr (0 : Fin (output base).length)
    rw [fold_sum] at h0
    simpa only [Segment.addr,output,Fin.val_zero,Nat.add_zero,zero_add,← List.ofFn_eq_map,
      List.sum_ofFn] using h0

/-- The exact mathematical lower bound on the original unshifted
flow is its objective plus the vector-gradient correction. -/
theorem lowerBound_eq (hg : g = costGrad I.totalCost (I.load f)) :
    I.lowerBound f p = I.objective f + ∑ e, term I f g p e := by
  subst g
  rfl

theorem Input.runs_lowerBound (h : Input I r base t f g p)
    (hg : g = costGrad I.totalCost (I.load f)) :
    ∃ u, (code r).Runs sem t u (86*I.m+9) ∧
      I.objective f + u.read base = I.lowerBound f p ∧
      PreservesOutside t u ((plan r).writeSet (output base)) ∧ Cursor r I.m I.m u := by
  obtain ⟨u,hu,hs,hf,hend⟩ := h.runs
  exact ⟨u,hu,by rw [hs,lowerBound_eq hg],hf,hend⟩

/-- With the objective already stored in a preserved cell, one
additional instruction installs the complete lower bound. -/
def fullCode (r base objective : ℕ) := (code r).thenDo (binary .add base objective base)

theorem Input.full_runs (h : Input I r base t f g p)
    (hg : g = costGrad I.totalCost (I.load f)) {objective : ℕ}
    (hobj : t.read objective = I.objective f)
    (hkeep : ¬(plan r).writeSet (output base) objective) :
    ∃ u, (fullCode r base objective).Runs sem t u (86*I.m+10) ∧
      u.read base = I.lowerBound f p ∧
      PreservesOutside t u ((plan r).writeSet (output base)) := by
  obtain ⟨u,hu,hs,hf,_⟩ := h.runs_lowerBound hg
  have he : u.read objective = I.objective f := (hf _ hkeep).trans hobj
  let out := u.write base (u.read objective+u.read base)
  have hadd : (binary .add base objective base).Runs sem u out 1 :=
    binary_runs _ _ _ _ _
  refine ⟨out,hu.thenDo hadd,?_,?_⟩
  · simp [out,Formalgo.Tape.write,he,hs]
  · refine (hf.trans (PreservesOutside.write u base _)).mono ?_
    intro j hj
    rcases hj with hj|rfl
    · exact hj
    · exact Or.inr (Or.inr (by simp [Segment.contains]))

end BlockFlow.Ipm.Nonlinear.Native.Certificate
