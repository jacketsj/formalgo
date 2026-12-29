import BlockFlow.Ipm.Nonlinear.Concrete.ExitExact
import BlockFlow.Ipm.Nonlinear.Problem

/-! # Deterministic nonlinear exit correctness

The maximum-forest theorem identifies the actual selected forest.
The feasible input flow supplies the slice witness needed for the
proof of route existence; the route itself is computed by the
actual postorder accumulation. The nonlinear candidate theorem
then gives the certificate and uniform margin on that very output. -/
namespace BlockFlow.Ipm.Nonlinear.Concrete
open Engine Engine.Library BlockFlow.Spec BlockFlow.Impl.Fair
open BlockFlow.Gen.ForestRoute BlockFlow.Gen.ForestRouting BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.Curvature BlockFlow.Ipm.Driver BlockFlow.Ipm.Start BlockFlow.Ipm.Loop

variable {I : BlockInstance}

-- Sketch: Exact sorting and the Kruskal plan give the actual
-- forest. A feasible lift witnesses that the residual is routable
-- on it. The postorder method returns that supported route; only
-- the existence proof uses the feasible lift, never the method.
theorem exitData_spec {f₀ : Fin I.m→ℝ} (hf₀ : I.StrictlyFeasible f₀) (s : IpmState I) :
    ∃ F : Finset (Fin I.m), (exitData s).post.value.Rep (graphInput I.G) F ∧
      MaxSpanningForest I.G (fun e=>min (I.flowOf s.X e) (I.slackOf s.X e)) F ∧
      Routes I.G F (fun v=>I.shiftedDemand v-I.G.inflow (BlockFlow.Ipm.Exit.blend s.X) v)
        (vectorFn (exitData s).correction.value) := by
  let x := graphInput I.G
  let w := fun e=>min (I.flowOf s.X e) (I.slackOf s.X e)
  let p := evalExact (maxForestM x w)
  let b := fun v=>I.shiftedDemand v-I.G.inflow (BlockFlow.Ipm.Exit.blend s.X) v
  obtain ⟨F,hp,hF⟩ := maxForestM_correct x w
  have hG : storedGraph x=I.G := graphInput_eq _
  rw [hG] at hF
  obtain ⟨z,hz⟩ := BlockFlow.Ipm.Exit.exit_route_exists (liftStart_onSlice hf₀) F hF
  have hb : (storedGraph x).inflow z=b := by rw [hG]; exact hz.2
  have hc := scalarRouteM_correct hp b z hb hz.1
  rw [exitData_eval]
  change ∃ F',p.value.Rep x F' ∧ MaxSpanningForest I.G w F' ∧
    Routes I.G F' b (vectorFn (evalExact (scalarRouteM x p.value b)).value)
  refine ⟨F,hp,hF,?_⟩
  rw [hc]
  exact hz

theorem exit_candidate (s : IpmState I) : exit s=Exit.candidate s (vectorFn (exitData s).correction.value) := by
  unfold exit
  rw [exitData_eval]

-- Sketch: Apply candidate_ok to the actual represented forest
-- and actual correction. The returned flow and prices are exactly
-- that candidate, so the margin is proved for the actual output.
theorem exit_ok (d : Problem I) (k : Nat) (s : IpmState I) (hk : k≤d.schedule.doublings)
    (hs : s.st=d.schedule.stage (.objective k)) (hi : IpmInv I (costGrad I.totalCost) d.ε s)
    (hΓ : s.Γ≤precision d.R^2) :
    ExitOK (costGrad I.totalCost) d.δ s.st.tau (exit s) ∧ Margin (exitMargin d.R) (exit s) := by
  obtain ⟨F,_,hF,hx⟩ := exitData_spec d.feasible s
  rw [exit_candidate]
  exact Exit.candidate_ok d.feasible d.curvature d.edges d.delta_pos d.data k hk s hs hi hΓ F hF _ hx

end BlockFlow.Ipm.Nonlinear.Concrete
