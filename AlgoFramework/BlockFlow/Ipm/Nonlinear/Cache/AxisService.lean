import BlockFlow.Ipm.Nonlinear.Cache.AxisCallbacks
import BlockFlow.Ipm.Nonlinear.Cache.Run

/-!
# Layout-independent cached response and replay

An arbitrary finite bijection between fiber axes and local dense
indices can be supplied by the data builder. Exact interpretation
of the cached local response is unchanged by this bijection, so
all capped-loop simulation results transfer to that layout.
-/
namespace BlockFlow.Ipm.Nonlinear.Cache
open Engine BlockFlow.Spec BlockFlow.Rbcd BlockSolver
open BlockSolver.Arithmetic Ellipsoid.Solver.Dense

variable {S : SaddleSystem} {i : Fin S.q}

-- Sketch: A physical member obtains the same old coordinate index
-- after permutation; outside the selected block both views use r.
theorem responseVector_perm (old new : Layout S i) (r : Fin S.N → ℝ) (z : Vec ℝ (dim S i)) :
    responseVector new r (permVec (axisPerm old new) z) = responseVector old r z := by
  funext c
  unfold responseVector
  by_cases h : S.blk c=i
  · simp [h,permVec,axisPerm]
  · simp [h]

-- Sketch: The sparse context computes the same true equation in
-- either layout. The rounded service vectors are permutations,
-- and decoding their original fiber coordinates agrees exactly.
theorem responseM_layout_eq {data : Data ℝ S.N S.p S.q}
    {st : State ℝ S.N S.p S.q} {r v} (hd : data.Rep S) (h : st.Rep S r v)
    (old new : Layout S i) (FCall : BlockCall S i ℝ) (R ω : ℝ) (B b : ℕ) :
    evalExact (responseM data st new FCall R ω B b) =
      evalExact (responseM data st old FCall R ω B b) := by
  rw [responseM_eval hd h, responseM_eval hd h, serviceM_perm old new]
  unfold permResult
  dsimp only
  generalize he : (evalExact (serviceM old (fun c => S.lo c.val) FCall
    (S.blockRate r v i) (fun c => BlockSolver.rhs S i r v c.val) R ω B b)).1 = o
  cases o with
  | none => rfl
  | some z => simp only [Option.map_some,responseVector_perm]

/-- Replace the local axis layouts, leaving every actual scalar
parameter and represented array the same. -/
def Program.withAxis {V : Type} (p : Program S V) (axis : ∀ i, Layout S i) : Program S V :=
  {p with axis := axis}

-- Sketch: All original representation hypotheses are unchanged;
-- the exact response equality transfers response evidence to the
-- actual physical layout.
theorem Program.withAxis_rep {p : Program S ℝ} {resp : Refine.Response S} (hp : p.Rep resp)
    (axis : ∀ i, Layout S i) : (p.withAxis axis).Rep resp := by
  refine ⟨hp.data,hp.cols,hp.FCall,hp.rate_pos,?_⟩
  intro st r v h i
  have he := responseM_layout_eq hp.data h (p.axis i) (axis i) (p.FCall i) p.radius p.tolerance
    (p.bits i) (p.bits i+p.bits i)
  change ResponseRep st r i (resp r v i)
    (evalExact (responseM p.data st (axis i) (p.FCall i) p.radius p.tolerance (p.bits i) (p.bits i+p.bits i)))
  rw [he]
  exact hp.response h i

end BlockFlow.Ipm.Nonlinear.Cache
