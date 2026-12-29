import BlockFlow.Impl.Fair.RepairProvider
import BlockFlow.Impl.Fair.ProviderData
import BlockFlow.Impl.Level.PackedNode

/-!
# Fully instantiated fair callbacks for a represented hierarchy level

Prepare one shared auxiliary graph and row index for each packed parent
and close both actual D26 fair methods over these arrays. The initial
level setup supplies its shared ε and the two exact quality values.
All subsequent requests use the actual round or repair capacities.
-/

namespace BlockFlow.Impl.Fair

open Engine Engine.Library BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.BinaryRounding
open BlockFlow.Approx BlockFlow.Approx.Level BlockFlow.Impl.CMGGame Finset

variable {V : Type} [Inhabited V] {n m : ℕ}

/-- Construct both fixed-row fair methods from a prepared compact node. -/
def hierarchyProviders (B r : ℕ) (ε qRound qRepair : V) :
    BlockFlow.Impl.Level.Providers V n m := fun d =>
  let x := (packedAuxPlan d).value
  let rows := packedRowData d
  (hierarchyFairCall x rows B r ε qRound, hierarchyFairCall x rows B r ε qRepair)

variable {G : Digraph n m} {c : Fin m → ℝ} {s : Prefix n}

set_option maxHeartbeats 1200000 in
-- The prepared local dimensions are dependent on the visited parent.
/-- Both actual providers satisfy every eligible represented parent.
Their exact qualities are shared by all calls on the same level. -/
-- Sketch: The packed input supplies the actual graph and family
-- representation. The recursion invariant supplies the exterior
-- routing bound for both original lifted queries.
theorem hierarchyProviders_available (p : Params G c) (B r : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) (hW : p.W ≤ (B : ℝ) + 1)
    (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r)
    (hs : Prefix.Valid G c p.α p.β s) (hlevels : s.length ≤ levelCountBound B)
    (layers : CutLayers s.labels s.length)
    (x : BlockFlow.Impl.Level.Input ℝ G layers.cuts s.length) :
    BlockFlow.Impl.Level.Providers.Available (p.atPrefix s) x
      (hierarchyProviders B r (p.atPrefix s).ε
        ((p.atPrefix s).auxQuality s.length p.α p.β (p.atPrefix s).roundβ)
        ((p.atPrefix s).auxQuality s.length p.α p.β (p.atPrefix s).repairβ)) := by
  intro vs hn' scratch fuel pack hrep hready
  let d := (x.prepare vs hn' scratch).1.2
  have hgraph : storedGraph (packedAuxPlan d).value = auxGraph pack.graph :=
    (packedAuxPlan_graph d).trans (congrArg auxGraph hrep.graph)
  have hd := packedRowData_rep hrep
  have hdiamond : Diamond G c s.top vs.toFinset (2 * p.depth * p.K) :=
    BlockFlow.Approx.Level.ready_diamond (p.atPrefix s) hready
  exact ⟨hierarchyFairCall_correct p B r hn hm hW hδ pack hs hdiamond
      hrep.family hlevels (packedAuxPlan d).value hgraph (packedRowData d)
      d.cuts_length hd,
    hierarchyRepairCall_correct p B r hn hm hW hδ pack hs hdiamond
      hrep.family hlevels (packedAuxPlan d).value hgraph (packedRowData d)
      d.cuts_length hd⟩

end BlockFlow.Impl.Fair
