import BlockFlow.Gen.ReplayMap
import BlockFlow.MaxFlow.Bridge.Gate
import BlockFlow.Algo.FiniteTapeFlow

/-!
# Public word interfaces around finite search

The compact graph and capacity ceiling come from the front program.
The return program only receives arrays that pass its metric tests.
The guard charge and search meter are retained on both branches.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen BlockFlow.Impl BlockFlow.Impl.Finite.Outer

variable (P : Input) (provider : ProviderFamily) (a : ℕ) (xs : List (Fin 2))

/-- Search on the normalized graph, retaining the candidate until dispatch. -/
def replayProposal :=
  BinaryReplay.play (P.finiteCore provider a) xs

/-- Run the boundary stages on graph words, with a finite replay in between. -/
def publicTape (s : Stages) (g : Check.Graph) : FiniteMeter Return.Output × ℕ :=
  let z := s.front g
  match readGraph z.1.1 with
  | none => (⟨(0, 0, [], [], []), FiniteWork.zero⟩, 0)
  | some Q =>
    let t := Q.replayProposal provider a xs
    let y := Q.sendFlow t.value
    (⟨Return.gated s.finish z.2.2.1 g y, t.work⟩,
      (Return.gatePlan (Pack.count g) z.2.2.1 y).cost)

/-- The actual words submitted to the gate. -/
noncomputable def candidate :=
  P.normalized.sendFlow (P.normalized.replayProposal provider a xs).value

variable {s : Stages} (hs : s.Valid)
include hs

-- Sketch: Read both public fields from the front end's exact postcondition.
theorem publicTape_eq :
    publicTape provider a xs s (Check.graph P) =
      (⟨Return.gated s.finish P.normalized.capMax (Check.graph P) (P.candidate provider a xs),
        (P.normalized.replayProposal provider a xs).work⟩,
      (Return.gatePlan P.m P.normalized.capMax (P.candidate provider a xs)).cost) := by
  have hf := hs.front (Check.graph P)
  simp only [publicTape, P.readGraph_pack _ hf.1, hf.2.2 P rfl, Pack.count_graph]
  rfl

-- Sketch: Move the last projection outside the bit interpreter.
-- Erasing a rejected payload cannot alter its decoded result.
theorem publicTape_refines :
    let r := publicTape provider a xs s (Check.graph P)
    Return.result P r.1.value = P.finiteTapeAnswer provider a xs ∧
    r.1.work = (finiteTape provider a (Check.graph P) xs).work ∧
    r.2 ≤ 2 * P.m + 5 := by
  have he : s.finish = Return.run := funext fun x => (hs.finish x).1
  simp only [publicTape_eq P provider a xs hs, finiteTapeAnswer, finiteTape,
    finiteFlowM_graph, BinaryReplay.play_map, Return.gated_eq hs]
  refine ⟨?_, rfl, Return.gatePlan_cost P.normalized _
    (P.normalized.replayProposal provider a xs).value⟩
  rw [he]
  rfl

end BlockFlow.MaxFlow.Input
