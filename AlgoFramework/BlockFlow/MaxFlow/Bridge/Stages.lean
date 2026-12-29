import BlockFlow.MaxFlow.Bridge.Search
import BlockFlow.Algo.BinaryFlow
import BlockFlow.MaxFlow.Return.Cost

/-!
# Modular boundary between machine stages and the open method

The public driver receives three ordinary functions on serialized
words. The front end packs the graph and computes the limits. The
threshold stage supplies rows at the current midpoint. The final
stage recovers and verifies the proposal. The middle numerical
method retains its scalar, fair-bit, hierarchy and shape channels.
-/

namespace BlockFlow.MaxFlow

open Engine BlockFlow.Impl.Online BlockFlow.Impl.Sampling

/-- The three raw entry points, independent of the scalar type. -/
structure Stages where
  front : Check.Graph → Front.Output
  make : Seed.Raw → Seed.Result
  finish : Check.Claim → Return.Output

/-- Each implementation supplies its own previously checked contract. -/
structure Stages.Valid (s : Stages) : Prop where
  front : ∀ x, Front.Valid x (s.front x)
  make : ∀ x, Seed.Valid x (s.make x)
  finish : ∀ x, Return.Valid x (s.finish x)

namespace Input

open BlockFlow.Ipm.Driver BlockFlow.Gen BlockFlow.Impl

/-- Use the packed dimensions and computed scale in the fair-bit guard. -/
def withStages {V : Type} [Inhabited V] (s : Stages)
    (a hCost k : ℕ) (g : Check.Graph) : Method (Sampling.Answer V) Return.Output :=
  let z := s.front g
  match readGraph z.1.1 with
  | none => pure (s.finish (g, (0, [])))
  | some Q =>
    let b := z.2.2.2.2.1
    let limit := Q.dispatchFee k b * pairBits (a + 2) b
    (do
      let out ← Q.seededSearch (V := V) hCost k z.2 s.make
      pure (s.finish (g, Q.sendFlow out))).link (lower (a + 2) limit)

-- Sketch: The postconditions fix the compact graph, numerical
-- limits, threshold arrays and final answer exactly. Substitution
-- preserves the full sequence of adaptive questions.
theorem withStages_eq (P : Input) {V : Type} [Inhabited V] {s : Stages} (hs : s.Valid)
    (a hCost k : ℕ) :
    withStages (V := V) s a hCost k (Check.graph P) = binaryM a hCost k (Check.graph P) := by
  have hf := hs.front (Check.graph P)
  have he : s.finish = Return.run := funext fun x => (hs.finish x).1
  simp only [withStages, P.readGraph_pack _ hf.1, hf.2.2 P rfl, he]
  rw [P.normalized.seededSearch_eq hCost k s.make hs.make P.normalized_positive, binaryM]
  simp only [P.readGraph_pack _ (pack_valid _), binaryLimit, P.normalized.bitsPlan_eq _
    P.normalized.capacities_eq]
  rfl

end Input

/-- Concrete functions compiled independently on the word RAM. -/
def stages : Stages := ⟨Front.run, Seed.output, Return.run⟩

-- Sketch: Each entry has a pointwise contract on arbitrary serialized data.
theorem stages_valid : stages.Valid :=
  ⟨Front.valid, Seed.valid, fun x => Input.return_valid x.1 x.2⟩

end BlockFlow.MaxFlow
