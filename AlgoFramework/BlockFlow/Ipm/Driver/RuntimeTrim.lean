import BlockFlow.Impl.Runtime.Trim
import BlockFlow.Ipm.Driver.Controller
import BlockFlow.Ipm.Driver.TrimSize
import BlockFlow.Impl.Layout.Represented

/-!
# A represented trim with public depth

Use the active-state depth bound, independent of the current
numerical values. No exact logarithm of an iterate and no chosen
representation of its cut-independent fields are required.
-/

namespace BlockFlow.Ipm.Driver.LinearProblem

open Engine BlockFlow.Spec BlockFlow.Ipm.Loop BlockFlow.Ipm.Start
  BlockFlow.Gen.Curvature BlockFlow.Impl BlockFlow.Impl.Stage
open scoped ENNReal

variable {I : BlockInstance} (d : LinearProblem I) {T A : Type}

open BlockFlow.Impl.Runtime BlockFlow.Gen

/-- The indexed layout of the given linear problem. -/
def context : Context ℝ I.n I.m I.J I.K :=
  ⟨Layout.base I d.w, Layout.build I.G.tail I.G.head I.group I.block d.singleton.2⟩

/-- Public trimming depth reused at every action. -/
noncomputable def depth := 75 * scaleBits d.R

/-- Exact multipliers of the actual runtime input. -/
noncomputable def multipliers (s : IpmState I) :=
  evalExact (trimLamM (trimInput d.context (view s)) d.depth)

-- Sketch: Increasing the number of bisections only decreases the
-- final bracket width, since the numerator is nonnegative.
theorem multipliers_ok {p : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p r s) :
    TrimOK s (d.multipliers s) := by
  have hx : Layout.Rows ([] : List (Finset (Fin (I.n + I.m)))) (Vector.replicate 0 []) :=
    fun i => Fin.elim0 i
  have hr := Layout.frame_rep d.singleton s.X s.y s.st d.w hx s.st.tau s.st.tau s.st.tau
  apply evalExact_of_link (trimLamM_spec I s.X hs.ipm.2.1 s.y s.st d.w [] _
    hr d.depth ?_)
  intro j
  have hle : trimDepth s ≤ d.depth :=
    active_trimDepth_le d.feasible d.curvature d.edges d.data hs
  have hp : 0 < I.loadOf s.X j := hs.ipm.2.1 (.inr (.inr j))
  exact le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle)) (trimDepth_spec hs.ipm.2.1 j)

-- Sketch: The scale factors agree entrywise and all other fields persist.
theorem adjust_eq (s : IpmState I) (lam : Fin I.J → ℝ) :
    evalExact (adjust d.context (view s) lam) = view (trimState s lam) := by
  simp only [adjust, evalExact_bind, evalExact_pure, eval_gather]
  have he (i : Fin I.m) : evalExact (shrink d.context (view s) (1 : ℝ) lam i) =
      I.flowOf (trimState s lam).X i := rfl
  have hone : evalExact (Engine.Method.ask (R := OpRet ℝ) (.const 1)) = (1 : ℝ) := by
    change ((1 : ℚ) : ℝ) = 1
    simp
  simp only [hone, he]
  rfl

end BlockFlow.Ipm.Driver.LinearProblem
