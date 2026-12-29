import BlockFlow.Ipm.Nonlinear.Concrete.ExitArithmetic
import BlockFlow.Ipm.Nonlinear.Exit.Service

/-! # Source observation of the deterministic exit method

The represented graph uses the original endpoint arrays. Exact
interpretation of the scalar method identifies its returned
forest, imbalance correction, flow and price without choosing
any of them from a proof of existence. -/
namespace BlockFlow.Ipm.Nonlinear.Concrete
open Engine Engine.Library BlockFlow.Spec BlockFlow.Impl.Fair
open BlockFlow.Gen.ForestRoute BlockFlow.Gen.BinaryRounding
open BlockFlow.Approx.Fair BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop

variable {n m : Nat}

def graphInput (G : Digraph n m) : Euler.Input n m :=
  ⟨Vector.ofFn G.tail,Vector.ofFn G.head,Vector.replicate m true⟩

theorem graphInput_eq (G : Digraph n m) : storedGraph (graphInput G)=G := by
  cases G
  simp [storedGraph,graphInput,Euler.Input.graph]

theorem exitCellM_eval (lower upper f s : ℝ) :
    evalExact (exitCellM lower upper f s)=((upper-lower)*f/(f+s),min f s) := by
  unfold exitCellM
  simp only [evalExact_bind,evalExact_ask,evalOp,evalExact_pure,decide_eq_true_eq,min_def]

theorem exitCellsM_eval (lower upper f s : Fin m→ℝ) :
    evalExact (exitCellsM lower upper f s)=fun e=>((upper e-lower e)*f e/(f e+s e),min (f e) (s e)) := by
  rw [exitCellsM,eval_gather]
  funext e
  exact exitCellM_eval _ _ _ _

theorem restoredM_eval (lower blend : Fin m→ℝ) (corr : Vector ℝ m) :
    evalExact (restoredM lower blend corr)=fun e=>blend e+vectorFn corr e+lower e := by
  rw [restoredM,eval_gather]
  funext e
  rfl

theorem pricesM_eval (y : Fin n→ℝ) (τ : ℝ) : evalExact (pricesM y τ)=fun v=>y v/τ := by
  rw [pricesM,eval_gather]
  rfl

-- Sketch: Each arithmetic gather has its explicit observation.
-- Leave the forest constructor and postorder route as the actual
-- evaluated services, with the derived residual as their input.
theorem exitM_eval (x : Euler.Input n m) (lower upper f s : Fin m→ℝ)
    (demand y : Fin n→ℝ) (τ : ℝ) :
    let blend := fun e=>(upper e-lower e)*f e/(f e+s e)
    let weights := fun e=>min (f e) (s e)
    let post := evalExact (maxForestM x weights)
    let rem := remainder (storedGraph x) (remainder (storedGraph x) demand lower) blend
    let corr := evalExact (scalarRouteM x post.value rem)
    evalExact (exitM x lower upper f s demand y τ)=
      ⟨post,corr,fun e=>blend e+vectorFn corr.value e+lower e,fun v=>y v/τ⟩ := by
  unfold exitM
  simp only [evalExact_bind,exitCellsM_eval,remainderM_eval,restoredM_eval,pricesM_eval,evalExact_pure]

variable {I : BlockInstance}

/-- The actual exact forest/route execution from the current state. -/
noncomputable def exitData (s : IpmState I) : ExitData ℝ I.n I.m :=
  evalExact (exitM (graphInput I.G) I.lower I.upper (I.flowOf s.X) (I.slackOf s.X) I.demand
    (fun v=>s.y (.inl v)) s.st.tau)

noncomputable def exit (s : IpmState I) : ExitResult I :=
  ⟨(exitData s).flow,(exitData s).price⟩

-- Sketch: The arithmetic's selected graph weights and residual
-- are exactly those required by the nonlinear exit theorem.
theorem exitData_eval (s : IpmState I) :
    let post := evalExact (maxForestM (graphInput I.G) (fun e=>min (I.flowOf s.X e) (I.slackOf s.X e)))
    let corr := evalExact (scalarRouteM (graphInput I.G) post.value
      (fun v=>I.shiftedDemand v-I.G.inflow (BlockFlow.Ipm.Exit.blend s.X) v))
    exitData s=⟨post,corr,(Exit.candidate s (vectorFn corr.value)).flow,(Exit.candidate s (vectorFn corr.value)).price⟩ := by
  unfold exitData
  rw [exitM_eval]
  simp only [graphInput_eq,BlockFlow.Ipm.Exit.blend,BlockInstance.cap,BlockInstance.shiftedDemand,remainder,
    Exit.candidate,CenterGap.vertexPrices]
  rfl

end BlockFlow.Ipm.Nonlinear.Concrete
