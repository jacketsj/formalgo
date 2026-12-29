import BlockFlow.MaxFlow.Bridge.ScopeBudget
import BlockFlow.Impl.Services.GraphMeasuredLower

/-!
# Adaptive driver with measured graph construction

Use the same single front result for the numerical middle method
and the restricted graph scope. Measured request linking retains
the actual structural charge of every fresh hierarchical graph
construction, including aborted paths and rejected shape guards.
The final return gate receives the original numerical proposal.
-/

namespace BlockFlow.MaxFlow.Input

open Engine BlockFlow.Spec BlockFlow.Impl BlockFlow.Impl.Services
open BlockFlow.Impl.Sampling BlockFlow.Ipm.Driver

variable (P : Input) {V : Type} [Inhabited V]

/-- Execute the driver while retaining the graph-channel structural
meter through the entire adaptive request sequence. -/
def graphMeasuredInstalledM (s : Stages) (f : Controls V) (a hCost k : ℕ)
    (g : Check.Graph) : Method (Services.Reply V) (Return.Output × ℕ) :=
  let z := s.front g
  let serv := graphMeasuredLower (a + 2) f (serviceScope z)
  match readGraph z.1.1 with
  | none => pure ((0, 0, [], [], []), 0)
  | some Q => do
    let out ← (Q.middleM s a hCost k z.2).measuredLink serv
    pure (Return.gated s.finish z.2.2.1 g (Q.sendFlow out.1), out.2)

-- Sketch: The measured link erases to the original adaptive link
-- with the eager graph implementation. Both methods feed the same
-- proposal into the final verifier.
theorem graphMeasuredInstalledM_value (s : Stages) (f : Controls V) (a hCost k : ℕ)
    (g : Check.Graph) :
    Prod.fst <$> graphMeasuredInstalledM s f a hCost k g =
      installedM s (withEagerHierarchy (a + 2) f) a hCost k g := by
  unfold graphMeasuredInstalledM installedM
  dsimp only
  cases hh : readGraph (s.front g).1.1 with
  | none => rfl
  | some Q =>
    dsimp only
    rw [← bind_pure_comp, bind_assoc]
    simp only [pure_bind]
    let z := s.front g
    let serv := graphMeasuredLower (a + 2) f (serviceScope z)
    have he : (fun q => Prod.fst <$> serv q) =
        ((withEagerHierarchy (a + 2) f).restrict (serviceScope z)).lower :=
      funext (graphMeasuredLower_value (a + 2) f (serviceScope z))
    rw [← he]
    conv_rhs => rw [← Method.measuredLink_value, ← bind_pure_comp, bind_assoc]
    congr 1

-- Sketch: The gated method only postprocesses the middle output.
-- Its existing fee theorem therefore bounds the source middle method.
theorem middle_graph_price (s : Stages) (hs : s.Valid) (a hCost k c : ℕ) :
    (P.normalized.middleM (V := V) s a hCost k (Front.expected P.normalized)).Within
      (Sampling.fee hCost c 0)
      (binaryFactor a k * (P.m + 1) * P.inputBits ^ 31 + 7480 * P.inputBits ^ 3 * c) := by
  have h := P.gatedM_within (V := V) a hCost k hs c 0
  rw [P.gatedM_eq a hCost k hs, Method.within_map_iff, Nat.add_zero] at h
  exact h

-- Sketch: Link the source middle method with the measured graph
-- handlers. Its source request fee pays the cumulative meter.
theorem middle_graph_measured (s : Stages) (hs : s.Valid) (f : Controls V)
    (a hCost k : ℕ) :
    ((P.normalized.middleM s a hCost k (Front.expected P.normalized)).measuredLink
        (graphMeasuredLower (a + 2) f P.normalized.scope)).Ensures (fun out =>
      out.2 ≤ binaryFactor a k * (P.m + 1) * P.inputBits ^ 31 +
        7480 * P.inputBits ^ 3 *
          P.normalized.scope.graphFee (graphLowerCoefficient (a + 2))) := by
  let t := P.normalized.scope
  let c := t.graphFee (graphLowerCoefficient (a + 2))
  let b := binaryFactor a k * (P.m + 1) * P.inputBits ^ 31 +
    7480 * P.inputBits ^ 3 * c
  exact Method.measuredLink_work (graphMeasuredLower (a + 2) f t)
    (P.normalized.middleM s a hCost k (Front.expected P.normalized))
    (Sampling.fee hCost c 0) b (P.middle_graph_price s hs a hCost k c)
    (graphMeasuredLower_work (a + 2) f t hCost)

-- Sketch: The front output gives the actual normalized scope and
-- dimensions. The final return preserves the middle graph meter.
theorem graphMeasuredInstalledM_work (s : Stages) (hs : s.Valid) (f : Controls V)
    (a hCost k : ℕ) :
    (graphMeasuredInstalledM s f a hCost k (Check.graph P)).Ensures (fun out =>
      out.2 ≤ binaryFactor a k * (P.m + 1) * P.inputBits ^ 31 +
        7480 * P.inputBits ^ 3 *
          P.normalized.scope.graphFee (graphLowerCoefficient (a + 2))) := by
  have hf := hs.front (Check.graph P)
  simp only [graphMeasuredInstalledM, P.serviceScope_eq hs, P.readGraph_pack _ hf.1, hf.2.2 P rfl,
    Method.ensures_bind]
  exact (P.middle_graph_measured s hs f a hCost k).weaken
    (fun _ hout => (Method.ensures_pure _ _).mpr hout)

-- Sketch: Substitute the graph structural polynomial in the public
-- original-input fee conversion; its coefficients depend only on
-- the public risk and iteration exponents.
theorem graphStructuralBudget_bound (a k : ℕ) :
    ∃ C d : ℕ, ∀ P : Input,
      binaryFactor a k * (P.m + 1) * P.inputBits ^ 31 +
        7480 * P.inputBits ^ 3 *
          P.normalized.scope.graphFee (graphLowerCoefficient (a + 2)) ≤
        C * (P.m + 1) * P.inputBits ^ d := by
  obtain ⟨C, d, h⟩ := total_request_price (graphLowerCoefficient_polylog (a + 2)) 0 a k
  exact ⟨C, d, fun P => (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.le_add_right _ 0)) _).trans (h P)⟩

-- Sketch: Enlarge the pathwise graph-meter allowance by the
-- original-input polynomial arithmetic bound.
theorem graphMeasuredInstalledM_bound (a k : ℕ) :
    ∃ C d : ℕ, ∀ {V : Type} [Inhabited V] (f : Controls V) (hCost : ℕ)
      (s : Stages) (hs : s.Valid) (P : Input),
      (graphMeasuredInstalledM s f a hCost k (Check.graph P)).Ensures (fun out =>
        out.2 ≤ C * (P.m + 1) * P.inputBits ^ d) := by
  obtain ⟨C, d, h⟩ := graphStructuralBudget_bound a k
  exact ⟨C, d, fun f hCost s hs Q =>
    (Q.graphMeasuredInstalledM_work s hs f a hCost k).weaken
      (fun _ hout => Nat.le_trans hout (h Q))⟩

end BlockFlow.MaxFlow.Input
