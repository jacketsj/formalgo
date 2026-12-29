import Engine.MethodPostprocess
import BlockFlow.MaxFlow.Bridge.Gate
import BlockFlow.MaxFlow.Bridge.Bills

/-!
# A binary driver with bounded return calls

Use the front header once, issue a typed seed call at each live
threshold, and dispatch to the final machine only after checking
the proposal. Failed checks produce a rejection immediately.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature
  BlockFlow.Impl BlockFlow.Impl.Stage BlockFlow.Impl.GridExit BlockFlow.Ipm.Driver
  BlockFlow.Ipm.Loop

open BlockFlow.Impl.Runtime BlockFlow.Impl.Online

open BlockFlow.Impl.Sampling

variable {V : Type} [Inhabited V] (s : Stages) (a hCost k : ℕ)

/-- Only this part of the driver invokes numerical and sampling services. -/
def middleM (h : Front.Header) : Method (Sampling.Answer V) (Option (Proposal P.m)) :=
  let b := h.2.2.2.1
  let lim := P.dispatchFee k b * pairBits (a + 2) b
  ((P.callSearch (V := V) hCost k h).link
    (Method.Extra.supply (P.buildAt h s.make))).link (lower (a + 2) lim)

/-- Ordinary serialized graph input. Read the maximum of the compact
capacities from the same header that initializes the search. -/
def gatedM (g : Check.Graph) : Method (Sampling.Answer V) Return.Output :=
  let z := s.front g
  match readGraph z.1.1 with
  | none => pure (0, 0, [], [], [])
  | some Q => (fun out => Return.gated s.finish z.2.2.1 g (Q.sendFlow out)) <$>
      Q.middleM s a hCost k z.2

variable {s} (hs : s.Valid)
include hs

-- Sketch: Identify the graph, capacity maximum and driver fields
-- from the certified front output.
theorem gatedM_eq :
    gatedM (V := V) s a hCost k (Check.graph P) =
      (fun out => Return.gated s.finish P.normalized.capMax (Check.graph P)
        (P.normalized.sendFlow out)) <$>
        P.normalized.middleM s a hCost k (Front.expected P.normalized) := by
  have hf := hs.front (Check.graph P)
  simp only [gatedM, P.readGraph_pack _ hf.1, hf.2.2 P rfl]
  rfl

-- Sketch: Installing the compiled seed function in the query tree
-- produces the same method as the original direct calls.
theorem ungatedM_eq :
    binaryM (V := V) a hCost k (Check.graph P) =
      (fun out => s.finish (Check.graph P, P.normalized.sendFlow out)) <$>
        P.normalized.middleM s a hCost k (Front.expected P.normalized) := by
  have hf := hs.front (Check.graph P)
  rw [← P.withStages_eq hs]
  simp only [withStages, P.readGraph_pack _ hf.1, hf.2.2 P rfl, Method.link_bind,
    middleM, callSearch_eq]
  rfl

-- Sketch: Rejections may discard raw payload words. All decoded
-- answers agree on the entire tree, before choosing a service law.
theorem gatedM_result :
    Return.result P <$> gatedM (V := V) s a hCost k (Check.graph P) =
      Return.result P <$> binaryM a hCost k (Check.graph P) := by
  rw [P.gatedM_eq a hCost k hs, P.ungatedM_eq a hCost k hs, Functor.map_map, Functor.map_map]
  exact congrArg (· <$> _) (funext fun z => Return.gated_eq hs P (P.normalized.sendFlow z))

-- Sketch: Replacing a pure decoder leaves every scalar, bit,
-- hierarchy and settings request unchanged.
theorem gatedM_within (c u : ℕ) :
    (gatedM (V := V) s a hCost k (Check.graph P)).Within (fee hCost c u)
      (binaryFactor a k * (P.m + 1) * P.inputBits ^ 31 + 7480 * P.inputBits ^ 3 * (c + u)) := by
  rw [← Method.within_map_iff _ (Return.result P), P.gatedM_result a hCost k hs,
    Method.within_map_iff]
  exact P.binaryM_within a hCost k c u

-- Sketch: The verifier guarantees soundness on every branch of the
-- original tree. Decoded equality transfers it to the gated driver.
theorem gatedM_sound :
    (gatedM (V := V) s a hCost k (Check.graph P)).Ensures fun y =>
      ∀ o, Return.result P y = some o → P.MaxFlowSolved o := by
  let valid := fun r => ∀ o, r = some o → P.MaxFlowSolved o
  rw [← Method.ensures_map (Return.result P) _ valid, P.gatedM_result a hCost k hs,
    Method.ensures_map]
  exact P.binaryM_sound a hCost k

end BlockFlow.MaxFlow.Input
