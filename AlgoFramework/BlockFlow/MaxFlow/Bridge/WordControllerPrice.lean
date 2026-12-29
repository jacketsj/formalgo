import BlockFlow.Impl.Finite.StageWords.Controller.PreparePrice
import BlockFlow.MaxFlow.Bridge.WordInstalled
import BlockFlow.MaxFlow.Bridge.WordSearchPrice
import BlockFlow.MaxFlow.Bridge.WordLocalPrice

/-! # Public execution from a linear local charge

The cost proof follows the same physical calls as the installed
program, including its shared measurement and initial zero cache.
Only successful point trims can request a local refinement.
-/
namespace BlockFlow.MaxFlow.WordFlow.Installed

open Engine MachineKit.Control BlockFlow.Gen BlockFlow.Impl.CMGGame BlockFlow.Impl.Hierarchy
open BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Outer.StageWords.Controller
open NumericalController Input.Resource

local notation "Problem" => BlockFlow.MaxFlow.Input

noncomputable def config (P : Problem) (a : ℕ) : Config := (a+2,240,2^WordFlow.reserve P a)

noncomputable def prepareBill (a : ℕ) (P : Problem) :=
  prepareFee P.normalized (config P a) (List.replicate (tapeLength P a) 0) coeff degree

theorem prepareBill_linear (a : ℕ) : Linear (prepareBill a) := by
  have w := ofSmall Input.Resource.bits
  have x := (edges.add (w.scale 2)).add ((w.scale 240).scale 2)
  have y := ((x.add (w.scale 200)).add ((ofSmall capacityBits).scale 2)).add (fixed 27)
  have z := (((fixed 13).add (edges.scale 3)).add (tape_linear a)).scale 4
  have t := (((z.add (fixed coeff)).add (fixed degree)).add edges).add (fixed 10)
  refine (y.add t).mono fun P => ?_
  simp only [prepareBill,prepareFee,List.length_replicate]
  exact le_rfl

def PricedSteps (a : ℕ) (B : Problem → ℕ) : Prop :=
  ∀ (P : Problem) (xs : List ℕ), xs.length = tapeLength P a →
    LocalPrice P.normalized (Refine.output graph)
      (Refine.region graph graphRegion retryCode) (config P a) xs (B P)

-- Sketch: The installed metric theorem supplies both guard
-- coefficients. Replaying the graph at every threshold lets
-- the physical search recurrence consume the step bound.
theorem search_price (h : GraphMachine.CompactReplay LocalNodeWords.output)
    (a : ℕ) {B : Problem → ℕ} (hb : Linear B) (hp : PricedSteps a B) :
    SearchPrice search a := by
  refine ⟨_,(prepareBill_linear a).add (searchBill_linear a B hb),?_⟩
  intro P xs hlen
  have ht : (xs.map Fin.val).length = tapeLength P a := by rw [List.length_map,hlen]
  have hg : Refine.GraphCall.RealizesAt P.normalized graph (config P a) :=
    GraphMachine.realizes _ _ LocalNodeWords.node_live h
  have hc : 2^(globalCapBits (config P a).1 (scaleBits P.normalized.decisionScale)
      (config P a).2.1) ≤ (config P a).2.2 := le_rfl
  have hr := realizesThresholds _ _ _ hg P.normalized_positive hc
  have hd := globalCap_numerical hc
  have hl := search_cost _ _ _ _ _ _ P.normalized_positive le_rfl hr hd coeff degree
    metric (hp P _ ht) ht.ge
  rw [searchBill_eq a B P _ ht] at hl
  have hf := prepare_shared_cost P.normalized (config P a) (xs.map Fin.val) coeff degree
    (publicAdequate _ _ hd)
  have he : prepareFee P.normalized (config P a) (xs.map Fin.val) coeff degree =
      prepareBill a P := by
    simp only [prepareBill,prepareFee,List.length_replicate,ht]
  rw [he] at hf
  unfold funded
  rw [request_eq]
  exact Nat.add_le_add hf hl

end BlockFlow.MaxFlow.WordFlow.Installed
