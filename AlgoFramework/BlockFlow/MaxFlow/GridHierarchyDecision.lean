import BlockFlow.MaxFlow.GridHierarchyLaw

/-!
# L7: threshold law using the exact represented grid and integral plan

The supported exact-grid output determines a unique integer
numerator. The positive reduced-objective test returns G6b's
integral witness on this numerator. This is an interpretation
of the existing mathematical refinement law; the represented
controller retains and uses the actual vector directly.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen BlockFlow.Gen.BinaryRounding BlockFlow.Ipm.Driver
open BlockFlow.Gen.Curvature
open scoped ENNReal

variable (P : Input)

/-- Mathematical reconstruction of a grid numerator. The represented
attempt already retains this numerator as its integer flow vector. -/
noncomputable def gridNumOf {F : ℕ} {hcap : ∀ e, 0 < P.cap e}
    (b : ℕ) (out : ExitResult (P.reduced F hcap)) : Vector ℤ P.redEdges :=
  Vector.ofFn fun e => ⌊out.flow e * (2 : ℝ) ^ b⌋

/-- The numerator of a flow on the common grid is unique,
and reconstructing it yields exactly the represented vector. -/
-- Sketch: Clear the positive denominator and floor an integer.
theorem gridNumOf_eq {F : ℕ} {hcap : ∀ e, 0 < P.cap e}
    (b : ℕ) (out : ExitResult (P.reduced F hcap)) (N : Vector ℤ P.redEdges)
    (hN : ∀ e, out.flow e = ((vectorFn N e : ℤ) : ℝ) / 2 ^ b) :
    P.gridNumOf b out = N := by
  apply Vector.ext
  intro i hi
  simp only [gridNumOf, Vector.getElem_ofFn]
  change ⌊out.flow ⟨i, hi⟩ * (2 : ℝ) ^ b⌋ = N[i]
  rw [hN, div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))]
  simp [vectorFn]

/-- The reconstructed vector represents the actual solved flow. -/
-- Sketch: Apply uniqueness to any representative.
theorem gridNumOf_rep {F : ℕ} {hcap : ∀ e, 0 < P.cap e}
    {b : ℕ} {out : ExitResult (P.reduced F hcap)} (h : P.GridRepresentation b out) :
    ∀ e, out.flow e = ((vectorFn (P.gridNumOf b out) e : ℤ) : ℝ) / 2 ^ b := by
  obtain ⟨N, hN⟩ := h
  rw [P.gridNumOf_eq b out N hN]
  exact hN

/-- Threshold reply from a supported grid solution. The positive
branch uses the actual integral recovery plan; the negative
branch uses the zero-optimum characterization. -/
noncomputable def gridSolvedReply (orig : Euler.Input P.n P.m) (ho : storedGraph orig = P.G)
    (F : ℕ) (hcap : ∀ e, 0 < P.cap e) (b : ℕ) (out : ExitResult (P.reduced F hcap))
    (hsol : Solved 1 (1 / 4) out) (hgrid : P.GridRepresentation b out) :
    P.DecisionReply F := by
  classical
  by_cases hp : (P.reduced F hcap).objective out.flow < 1 / 2
  · let N := P.gridNumOf b out
    have h := P.gridIntegralPlan_of_solution orig ho F hcap b N
      (P.gridNumOf_rep hgrid) hsol.1 hp
    exact .yes _ h.1 h.2
  · refine .no ?_
    intro hreal
    have hOPT := P.OPT_eq_zero_real F hcap hreal
    have hcost := hsol.2
    rw [hOPT] at hcost
    exact hp (by linarith)

/-- On a supported outcome, produce the deterministic certified reply
when a grid solution was returned. -/
noncomputable def gridDecisionNext (orig : Euler.Input P.n P.m) (ho : storedGraph orig = P.G)
    (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)
    (data : P.ExactGridData) (ell : ℕ) (hell : ell = scaleBits P.decisionScale)
    (hd : ExactGridData.Rep P F (100 * ell) data) (a : ℕ)
    (o : Option (ExitResult (P.reduced F hcap)))
    (hs : o ∈ (P.gridSolveLaw F hF hcap data ell hell hd a).support) :
    PMF (Option (P.DecisionReply F)) :=
  PMF.pure (match o with
    | none => none
    | some out =>
      let h := P.gridSolveLaw_sound F hF hcap data ell hell hd a hs
      some (P.gridSolvedReply orig ho F hcap (100 * ell) out h.1 h.2.2))

/-- The exact-grid driver at one threshold followed by its
deterministic integral decision, with no additional failure. -/
noncomputable def gridDecisionLaw (orig : Euler.Input P.n P.m) (ho : storedGraph orig = P.G)
    (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)
    (data : P.ExactGridData) (ell : ℕ) (hell : ell = scaleBits P.decisionScale)
    (hd : ExactGridData.Rep P F (100 * ell) data) (a : ℕ) :
    PMF (Option (P.DecisionReply F)) :=
  (P.gridSolveLaw F hF hcap data ell hell hd a).bindOnSupport
    (P.gridDecisionNext orig ho F hF hcap data ell hell hd a)

set_option maxHeartbeats 1000000 in
/-- Every successful grid solution yields a certified threshold reply
at zero additional failure cost. -/
-- Sketch: Extend the proof-dependent kernel off the support and
-- apply Almost.bind with the deterministic continuation budget zero.
theorem gridDecisionLaw_almost (orig : Euler.Input P.n P.m) (ho : storedGraph orig = P.G)
    (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)
    (data : P.ExactGridData) (ell : ℕ) (hell : ell = scaleBits P.decisionScale)
    (hd : ExactGridData.Rep P F (100 * ell) data) (a : ℕ) :
    Almost (P.gridDecisionLaw orig ho F hF hcap data ell hell hd a)
      (fun out => out ≠ none) (ENNReal.ofReal (1 / P.decisionScale ^ a)) := by
  classical
  let draw := P.gridSolveLaw F hF hcap data ell hell hd a
  let next := P.gridDecisionNext orig ho F hF hcap data ell hell hd a
  let f := fun o => if hs : o ∈ draw.support then next o hs else PMF.pure none
  have heq : draw.bindOnSupport next = draw.bind f := by
    rw [← PMF.bindOnSupport_eq_bind]
    congr 1
    funext o hs
    dsimp only [f]
    rw [dif_pos hs]
  change Almost (draw.bindOnSupport next) _ _
  rw [heq]
  have hnext : ∀ o ∈ draw.support,
      (∃ out, o = some out ∧ Solved 1 (1 / 4) out ∧ Margin (exitMargin P.decisionScale) out ∧
        P.GridRepresentation (100 * ell) out) →
        Almost (f o) (fun out => out ≠ none) 0 := by
    intro o hs hg
    obtain ⟨out, rfl, _⟩ := hg
    dsimp only [f]
    rw [dif_pos hs]
    simp [next, gridDecisionNext, Almost, PMF.toOuterMeasure_pure_apply]
  change Almost (draw >>= f) _ _
  simpa using (P.gridSolveLaw_almost F hF hcap data ell hell hd a).bind hnext

/-- Every threshold uses the same precision and error exponent.
The integer reduced data are produced by the charged data plan. -/
noncomputable def gridHierarchyDecision (orig : Euler.Input P.n P.m)
    (cap : Vector ℕ P.m) (ho : storedGraph orig = P.G) (hc : vectorFn cap = P.cap)
    (hcap : ∀ e, 0 < P.cap e) (a : ℕ) :
    P.DecisionOracle (ENNReal.ofReal (1 / P.decisionScale ^ a)) where
  draw F hF :=
    let ell := scaleBits P.decisionScale
    let data := (P.gridDataPlan orig cap F (100 * ell)).value
    P.gridDecisionLaw orig ho F hF hcap data ell rfl
      (P.gridDataPlan_correct orig cap ho hc F (100 * ell)) a
  almost F hF :=
    P.gridDecisionLaw_almost orig ho F hF hcap _
      (scaleBits P.decisionScale) rfl
      (P.gridDataPlan_correct orig cap ho hc F (100 * scaleBits P.decisionScale)) a

end BlockFlow.MaxFlow.Input
