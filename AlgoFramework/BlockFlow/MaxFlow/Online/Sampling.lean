import BlockFlow.Impl.Sampling.Kernel
import BlockFlow.MaxFlow.Online.Distribution
import BlockFlow.Ipm.Driver.BinaryAllowance

/-!
# The separated sampling model for the singleton reduction

The settings service is a deterministic function of population,
bit length, countdown and observed number of cuts. It sees neither
the graph nor any weights. The only other sampling beyond the
binary questions is the hierarchy on the explicitly supplied graph.
-/

namespace BlockFlow.Impl.Sampling

open Engine BlockFlow.Spec BlockFlow.Impl.Runtime BlockFlow.Impl.Online

open BlockFlow.Ipm.Driver BlockFlow.Ipm.Driver.LinearProblem
  BlockFlow.Ipm.PriceRep BlockFlow.Approx.Level BlockFlow.Algo

/-- Public formulas for the max-flow parameter service. -/
noncomputable def options (a : ℕ) (s : Shape) : Settings ℝ :=
  let x : RefineShape := ⟨s.m, s.m, s.m, s.count⟩
  let Γ : ℝ := 9 * (s.m : ℝ) / 2 ^ (169 * s.ell - s.left)
  let q := qualityBound (Online.bound s.ell) (gameExponent (a + 1))
  let p := x.params (5 * Γ) 1 1 q
  let u := x.plan p (levelCountBound (Online.bound s.ell))
  ⟨p.alpha, p.h, p.mu, u.η, u.B', u.Bcut, u.bits, u.nUp, u.nDown, u.nBis, u.K⟩

/-- The mathematical enumeration of a raw cut family. -/
noncomputable def rowsOf {v : ℕ} (cs : List (Finset (Fin v))) : Family v :=
  ⟨cs.length, enumerate cs⟩

/-- The scaled hierarchy is the sole graph-dependent sampling source. -/
noncomputable def families (a : ℕ) (r : Request ℝ) :
    PMF (Option (Family (r.n + r.m))) := by
  classical
  exact if hw : Envelope r.weights (r.n + r.m) (Online.bound r.ell) (((2 : ℝ) ^ r.ell) ^ 25)
    then (oracleLaw (splitGraph r.graph) hw (a + 1)).map fun cs => some (rowsOf cs)
    else PMF.pure none

/-- Exact model for the two non-scalar services. -/
noncomputable def model (a : ℕ) : Kernel := ⟨families a, options a⟩

/-- Trial settings for the observed output length of a request. -/
noncomputable def observed (a : ℕ) (r : Request ℝ)
    (cs : List (Finset (Fin (r.n + r.m)))) :=
  options a ⟨r.m, r.ell, r.left, cs.length⟩

-- Sketch: Transport the mapped row representation under the
-- conditional bind. The comparison depends only on the shape.
theorem draw_eq (a limit : ℕ) (r : Request ℝ)
    (hw : Envelope r.weights (r.n + r.m) (Online.bound r.ell) (((2 : ℝ) ^ r.ell) ^ 25)) :
    (model a).draw a limit r = (oracleLaw (splitGraph r.graph) hw (a + 1)).bind fun cs =>
      if (observed a r cs).cost ((a + 15) * r.ell) ≤ limit then sampleTrials a r cs
      else PMF.pure none := by
  simp only [Kernel.draw, model, families, dif_pos hw, PMF.bind_map]
  rfl

end BlockFlow.Impl.Sampling
