import BlockFlow.Algo.BudgetedFlow
import BlockFlow.MaxFlow.Online.Search

/-!
# Public max flow as an online open method

Read a raw graph, normalize and solve it, and run the verified
residual checker on the proposed answer. Both sample questions and
scalar operations are explicit. Soundness covers arbitrary replies
on both channels. Reliability additionally needs the service law.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature
  BlockFlow.Impl BlockFlow.Impl.Stage BlockFlow.Impl.GridExit BlockFlow.Ipm.Driver
  BlockFlow.Ipm.Loop

open BlockFlow.Impl.Runtime BlockFlow.Impl.Online

/-- Run the search without a supplied execution tape. -/
def onlineM {V : Type} [Inhabited V] (hCost k : ℕ) (g : Check.Graph) :
    Method (Reply V) Return.Output := do
  match readGraph (Pack.pack g).1 with
  | none => pure (Return.run (g, (0, [])))
  | some Q =>
    let z ← Q.onlineSearch hCost k Q.endpoints Q.capacities
    pure (Return.run (g, Q.sendFlow z))

-- Sketch: Regardless of the service replies, the only returned
-- answer comes from the original-label residual verifier.
theorem onlineM_sound {V : Type} [Inhabited V] (hCost k : ℕ) :
    (onlineM (V := V) hCost k (Check.graph P)).Ensures fun y =>
      ∀ o, Return.result P y = some o → P.MaxFlowSolved o := by
  rw [onlineM, P.readGraph_pack _ (pack_valid _)]
  rw [Method.ensures_bind]
  apply Method.any_reply
  intro z
  rw [Method.ensures_pure, Return.run_result]
  exact fun _ h => P.acceptFlow_sound _ h

-- Sketch: Read the compact graph, substitute the online search law
-- and map the result through the deterministic public transformations.
theorem onlineM_law (hCost k : ℕ) (draw : Request ℝ → PMF (Option (Ticket ℝ))) :
    (onlineM hCost k (Check.graph P)).interpret (provide draw) =
      (P.publicTickets (capped hCost k) (P.normalized.onlineDraw draw)).map
        (fun ts => evalExact (cappedM hCost k (Check.graph P) ts)) := by
  rw [onlineM, P.readGraph_pack _ (pack_valid _), Method.interpret_bind,
    P.normalized.onlineSearch_law hCost k _ _ draw P.normalized.capacities_eq]
  simp only [bind, PMF.bind_map, publicTickets]
  rw [PMF.map]
  congr 1
  funext ts
  simp only [Function.comp_apply, cappedM, evalExact_bind, evalExact_pure]
  rw [P.proposeM_eq _ _ (pack_valid _) ts, evalExact_bind, evalExact_pure]
  rfl

end BlockFlow.MaxFlow.Input
