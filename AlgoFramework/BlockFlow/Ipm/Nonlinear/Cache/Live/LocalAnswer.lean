import BlockFlow.Ipm.Nonlinear.Cache.AxisLayout
import BlockFlow.Ipm.Nonlinear.Cache.Guarded
import BlockFlow.Rbcd.BlockSolver.GridResponse
import Engine.FixedGridStorage

/-! # Local dense result of the guarded block solver

The sparse context and rounded search are the same calls as
responseM. Keep the returned local axes, so rounding and emitting
only the selected member words needs no whole-vector traversal. -/
namespace BlockFlow.Ipm.Nonlinear.Cache
open Engine BlockFlow.Spec BlockFlow.Rbcd BlockSolver
open BlockSolver.Arithmetic Ellipsoid.Solver.Dense
open Engine.FixedGrid

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

variable {S : SaddleSystem} {i : Fin S.q}

/-- The original cache response computation, returning the local
axis vector before constructing the indexed full response. -/
def localResponseM {V : Type} [Inhabited V]
    (d : Data V S.N S.p S.q) (st : State V S.N S.p S.q)
    (axis : Layout S i) (FCall : BlockCall S i V) (R ω : V) (B b : Nat) :
    Method (OpRet V) (Option (State V S.N S.p S.q × Vec V (dim S i))) := do
  let ctx ← contextM d st axis
  let ans ← serviceM axis (fun c=>d.lo c.val) FCall ctx.2.1
    (fun c=>ctx.2.2 (axis (.inr c))) R ω B b
  pure (ans.1.map fun z=>(ctx.1,z))

-- Sketch: both methods execute the same context and service. The
-- only difference is the indexed interpretation of the local vector.
theorem responseM_eq_local (d : Data ℝ S.N S.p S.q) (st : State ℝ S.N S.p S.q)
    (axis : Layout S i) (FCall : BlockCall S i ℝ) (R ω : ℝ) (B b : Nat) :
    evalExact (responseM d st axis FCall R ω B b) =
      (evalExact (localResponseM d st axis FCall R ω B b)).map
        (fun a=>(a.1,responseVector axis a.1.r a.2)) := by
  simp only [responseM,localResponseM,evalExact_bind,evalExact_pure,Option.map_map,Function.comp_def]

-- Sketch: context preparation does not read the guarded lower bounds,
-- so exact sparse data provide the original rate and rhs for any
-- local axis enumeration, with only the separator threshold shifted.
theorem localResponseM_guarded_eval {d : Data ℝ S.N S.p S.q}
    {st : State ℝ S.N S.p S.q} {r v} (hd : d.Rep S) (h : st.Rep S r v)
    (axis : Layout S i) (FCall : BlockCall S i ℝ) (ρ R ω : ℝ) (B b : Nat) :
    evalExact (localResponseM (d.guarded ρ) st axis FCall R ω B b) =
      (evalExact (serviceM axis (fun c=>S.lo c.val+ρ) FCall (S.blockRate r v i)
        (fun c=>BlockSolver.rhs S i r v c.val) R ω B b)).1.map (fun z=>(st,z)) := by
  have hc : contextM (d.guarded ρ) st axis=contextM d st axis := rfl
  obtain ⟨hs,hRate,hRhs⟩ := contextM_spec hd h axis
  have hlo : (fun c : Fiber S i=>(d.guarded ρ).lo c.val)=(fun c=>S.lo c.val+ρ) :=
    funext fun c=>by change d.lo c.val+ρ=_; rw [hd.lo]
  have hRhs' : (fun c : Fiber S i=>(evalExact (contextM d st axis)).2.2 (axis (.inr c))) =
    (fun c=>BlockSolver.rhs S i r v c.val) := funext hRhs
  simp only [localResponseM,evalExact_bind,evalExact_pure,hc,hs,hRate,hRhs',hlo]

-- Sketch: use the layout-invariance of the actual service with its
-- shifted thresholds. Decoding the permuted answer recovers the
-- same original primal response, including the untouched entries.
theorem guarded_responseM_layout_eq {d : Data ℝ S.N S.p S.q}
    {st : State ℝ S.N S.p S.q} {r v} (hd : d.Rep S) (h : st.Rep S r v)
    (old new : Layout S i) (FCall : BlockCall S i ℝ) (ρ R ω : ℝ) (B b : Nat) :
    evalExact (responseM (d.guarded ρ) st new FCall R ω B b) =
      evalExact (responseM (d.guarded ρ) st old FCall R ω B b) := by
  rw [responseM_eq_local,responseM_eq_local,localResponseM_guarded_eval hd h,
    localResponseM_guarded_eval hd h,serviceM_perm old new]
  unfold permResult
  dsimp only
  cases he : (evalExact (serviceM old (fun c=>S.lo c.val+ρ) FCall (S.blockRate r v i)
    (fun c=>BlockSolver.rhs S i r v c.val) R ω B b)).1 with
  | none => rfl
  | some z => simp only [Option.map_some,responseVector_perm]

/-- The answer words are a local list in an arbitrary represented
fiber order. The two padding axes are omitted. -/
noncomputable def answerWords {l : Nat} (n : Nat) (index : Fiber S i ≃ Fin l)
    (z : Vec ℝ (dim S i)) : List Parts :=
  List.ofFn (fun j=>truncateReal n (z (layoutFromIndex index (.inr (index.symm j)))))

-- Sketch: the local order is a bijection, so the lookup exactly
-- selects its original dense axis, shifted by the two padding axes.
theorem answerWords_read {l : Nat} (n : Nat) (index : Fiber S i ≃ Fin l)
    (z : Vec ℝ (dim S i)) (a : Fiber S i) :
    Storage.read (answerWords n index z) (index a).val =
      truncateReal n (z (layoutFromIndex index (.inr a))) := by
  unfold answerWords Storage.read Coordinates.read
  rw [List.getElem?_eq_getElem (by simp),List.getElem_ofFn,Option.getD_some]
  simp

-- Sketch: a represented rational dense result can produce the same
-- word list using the existing signed quotient for each selected axis.
theorem answerWords_ratio {l : Nat} (n : Nat) (index : Fiber S i ≃ Fin l)
    (z : Vec ℝ (dim S i)) (nums : Vec SignedRatio.Ratio (dim S i))
    (hnums : ∀ a : Fiber S i,SignedRatio.model (nums (layoutFromIndex index (.inr a)))=
      z (layoutFromIndex index (.inr a))) :
    List.ofFn (fun j=>SignedRatio.convert n (nums (layoutFromIndex index (.inr (index.symm j))))) =
      answerWords n index z := by
  unfold answerWords
  congr 1
  funext j
  rw [SignedRatio.convert_eq,hnums]

end BlockFlow.Ipm.Nonlinear.Cache
