import BlockFlow.Rbcd.BlockSolver.GridResponse

namespace BlockFlow.Ipm.Nonlinear.Cache.Live
open BlockFlow.Rbcd BlockFlow.Rbcd.BlockSolver BlockFlow.Rbcd.BlockSolver.GridResponse
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Nonlinear.Refine Finset
open BlockFlow.Ipm.Saddle

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
  (c : Call d q overlap) (k : ℕ)

noncomputable def storedTolerance : ℝ :=
  solveTolerance (R c) k (blockRadius c k) (blockLip c k) (tolerance c k)

noncomputable def storedBits : ℕ :=
  gridBits (blockRadius c k) (blockLip c k) (tolerance c k)

noncomputable def storedResponse (n : Nat) (approx : Response c.saddle) :
    Response c.saddle := fun r v i=>rounded n r (approx r v i) i

theorem storedTolerance_pos (hk : BlockWidth I k) :
    0 < storedTolerance c k := by
  have hR := radius_pos c
  have hρ : 0 < blockRadius c k := by
    unfold blockRadius Local.radius
    positivity [c.hyp.h_pos,d.curvature.1,blockProgress_nonneg c k]
  have hL : 0 ≤ blockLip c k := by
    unfold blockLip Local.lip Local.modulus Local.growth baseCost
    positivity [blockProgress_nonneg c k,d.curvature.1,c.hyp.α_pos,d.eps_pos]
  exact solveTolerance_pos hR.le (by exact_mod_cast hk.1) hρ hL (tolerance_pos c k)

-- Sketch: the current call's exact response has the original
-- cap and regularity. The tightened local solver and common
-- trial grid then imply the unmodified retry interface, even
-- for arbitrary continuous input states outside the stored grid.
theorem stored_callApprox (hk : BlockWidth I k) (n : Nat) (hn : 2^storedBits c k≤ n)
    (approx : Response c.saddle)
    (hsolve : ∀ r v, c.saddle.Dom r →
      (∑ c, |r c|) + ∑ j, |v j| < cutoff (initialBound c) → ∀ i,
      c.saddle.IsApproxBlockResponse r v i (storedTolerance c k) (approx r v i) ∧
      ∀ j, |approx r v i j|≤R c) :
    CallApprox c k (storedResponse c n approx) := by
  intro r v hr hlive i
  obtain ⟨rs,vs,hsol,hu⟩ := call_initial c
  have hex := callResponse_spec c r v hr i
  have hreg := call_regular c k hk hr hlive hex
  have horig := (live_bounds c k hr hlive i hk).2.2.1
  have hbound : 7*(c.saddle.N+c.saddle.p+cutoff (initialBound c)) ≤ R c := by
    unfold R responseBound
    linarith [hu.dim]
  have hwb := (exact_response_bound (callResponse_spec c) hr hlive hbound i).1
  have hdim := system_blockDim_with (eC := Ipm.Saddle.coordNum I) (eP := Ipm.Saddle.cutNum I c.cuts.length)
      (eB := Ipm.Saddle.blockNum I) c.s.y c.s.st c.hyp c.active.ipm.1.tau_pos.le hk i
  obtain ⟨ha,hab⟩ := hsolve r v hr hlive i
  exact rounded_response hr hex hreg (radius_pos c).le (by exact_mod_cast hk.1)
    (by exact_mod_cast hdim) (tolerance_pos c k) hn ha horig hwb hab

end BlockFlow.Ipm.Nonlinear.Cache.Live
