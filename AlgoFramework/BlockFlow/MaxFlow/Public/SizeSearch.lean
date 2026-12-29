import BlockFlow.MaxFlow.Public.SizeStep

/-! # Price the complete search at the chosen reserve

The initial scan and the ranked search use the same program, the
same tape length and the same stage counts for every adequate cap.
The local refinement allowance is now polynomial in the original
label bit length, keeping its single sparse dimension factor.
-/
namespace BlockFlow.MaxFlow.Public.Size

open Engine MachineKit.Control BlockFlow.Gen BlockFlow.Impl.CMGGame BlockFlow.Impl.Hierarchy
open BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Outer.StageWords.Controller
open WordFlow.Installed NumericalController

-- Sketch: The cache, stage and threshold loop counts are small in
-- the normalized graph as before. The only enlarged parameter is
-- the local allowance on each refinement.
theorem search_work (a : ℕ) {B : Input → ℕ} (hb : Linear B) : Linear (WordFlow.searchBill a B) := by
  have tape := liftLinear (WordFlow.tape_linear a)
  have n := liftLinear Input.Resource.size
  have m := liftLinear Input.Resource.edges
  have red := liftLinear Input.Resource.reduced
  have he := liftSmall Input.Resource.bits
  have state := (((fixed 26).add (n.scale 4)).add (red.scale 19)).add tape
  have cache := ((fixed 19).add (m.scale 4)).add tape
  have graph := (n.add red).add (fixed 1)
  have action := (Linear.left ((constant 5000).mul (he.add (constant 1))) graph).add hb
  have stage := (action.add (((state.add m).add (fixed 2)).scale 12)).add (fixed 5)
  have threshold := ((Linear.left (liftSmall Input.Resource.fuel) stage).add
    (graph.scale 500)).add (fixed 10)
  have path := (threshold.add (cache.scale 20)).add (fixed 8)
  refine ((Linear.left ((liftSmall Input.Resource.search).add (constant 1)) path).add (fixed 6)).mono fun P => ?_
  simp only [WordFlow.searchBill, searchFee, thresholdFee, SearchLoop.pathFee, Input.queryLimit_eq,
    StageLoop.pathFee, stateSpan, SearchLoop.searchSpan, List.length_replicate]
  exact le_rfl

def SearchPrice (a : ℕ) (W : Input → ℕ) : Prop :=
  ∃ f, Linear f ∧ ∀ (P : Input) (xs : List (Fin 2)), xs.length = WordFlow.tapeLength P a →
    search.plan.cost (WordFlow.request (WordFlow.input P a (2 ^ W P) xs)) ≤ f P

-- Sketch: Run the existing ranked-controller cost theorem with the
-- adequate enlarged cap. Its preparation fee is cap-independent.
theorem search_price (a : ℕ) {W B : Input → ℕ} (hb : Linear B) (hp : PricedSteps a W B)
    (hres : ∀ P, WordFlow.reserve P a ≤ W P) : SearchPrice a W := by
  refine ⟨_, (liftLinear (prepareBill_linear a)).add (search_work a hb), ?_⟩
  intro P xs hlen
  have ht : (xs.map Fin.val).length = WordFlow.tapeLength P a := by rw [List.length_map, hlen]
  have hg : Refine.GraphCall.RealizesAt P.normalized graph (Size.config a (W P)) :=
    GraphMachine.realizes _ _ LocalNodeWords.node_live LocalNodeWords.concrete_replay
  have hc : 2^(globalCapBits (Size.config a (W P)).1 (scaleBits P.normalized.decisionScale)
      (Size.config a (W P)).2.1) ≤ (Size.config a (W P)).2.2 := Nat.pow_le_pow_right (by decide) (hres P)
  have hr := realizesThresholds _ _ _ hg P.normalized_positive hc
  have hd := globalCap_numerical hc
  have hl := search_cost _ _ _ _ _ _ P.normalized_positive le_rfl hr hd coeff degree
    metric (hp P _ ht) ht.ge
  rw [WordFlow.searchBill_eq a B P _ ht] at hl
  have hf := prepare_shared_cost P.normalized (Size.config a (W P)) (xs.map Fin.val) coeff degree
    (publicAdequate _ _ hd)
  have he : prepareFee P.normalized (Size.config a (W P)) (xs.map Fin.val) coeff degree = prepareBill a P := by
    simp only [prepareBill, prepareFee, publicFee, List.length_replicate, ht, Size.config,
      WordFlow.Installed.config]
  rw [he] at hf
  rw [WordFlow.request_eq]
  exact Nat.add_le_add hf hl

-- Sketch: Choose the concrete hierarchy's uniform local rate and
-- compose it with the generalized numerical and search prices.
theorem priced (a : ℕ) {W : Input → ℕ} (hw : Small W) (hres : ∀ P, WordFlow.reserve P a ≤ W P) :
    SearchPrice a W := by
  obtain ⟨A, ha, hp⟩ := parent_prices a hw hres
  exact search_price a (step_work a hw ha) (priced_steps a hp hres) hres

end BlockFlow.MaxFlow.Public.Size
