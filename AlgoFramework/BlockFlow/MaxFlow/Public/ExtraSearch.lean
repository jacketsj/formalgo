import BlockFlow.MaxFlow.Public.ExtraStep
import BlockFlow.MaxFlow.Public.SizeSearch

/-! # Complete ranked search with spare random digits

The spare digits increase preparation and the retained tape scans.
They do not change the loop ranks or geometric dimensions. The
number of scans is polynomial in the normalized scale, so the
additional work still has a single sparse size factor.
-/
namespace BlockFlow.MaxFlow.Public.Extra

open Engine MachineKit.Control BlockFlow.Gen BlockFlow.Impl.CMGGame BlockFlow.Impl.Hierarchy
open BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Outer.StageWords.Controller
open BlockFlow.Ipm.Driver WordFlow.Installed NumericalController

-- Sketch: Expand the two ranked path fees. Each stage charges
-- twelve tape cells per digit and each threshold adds twenty.
private theorem search_fee_split (P : Input) (xs : List ℕ) (B : ℕ) :
    searchFee P xs B = searchFee P [] B + Input.queryLimit P.capSum *
      ((Input.loopLimits (scaleBits P.decisionScale)).fuel * 12 + 20) * xs.length := by
  unfold searchFee thresholdFee StageLoop.pathFee SearchLoop.pathFee stateSpan SearchLoop.searchSpan
  simp only [List.length_nil]
  ring

noncomputable def tapeRate (P : Input) := Input.queryLimit P.normalized.capSum *
  ((Input.loopLimits (scaleBits P.normalized.decisionScale)).fuel * 12 + 20)

-- Sketch: The search and stage ranks are both bounded by small
-- polynomials in the normalized bit length.
theorem tape_rate_small : Size.Small tapeRate := by
  have hq : Size.Small (fun P => Input.queryLimit P.normalized.capSum) :=
    ((Size.liftSmall Input.Resource.search).add (Size.constant 1)).mono fun P => by
      rw [Input.queryLimit_eq]
      exact le_rfl
  exact hq.mul (((Size.liftSmall Input.Resource.fuel).mul (Size.constant 12)).add (Size.constant 20))

noncomputable def searchBill (a : ℕ) (B N : Input → ℕ) (P : Input) :=
  WordFlow.searchBill a B P + tapeRate P * N P

theorem search_work (a : ℕ) {B N : Input → ℕ} (hb : Size.Linear B) (hn : Size.Linear N) :
    Size.Linear (searchBill a B N) :=
  (Size.search_work a hb).add (Size.Linear.left tape_rate_small hn)

-- Sketch: The zero-tape fee is already dominated by the original
-- search fee. Add the full supplied tape cost to cover all scans.
theorem search_fee_le (a : ℕ) (B N : Input → ℕ) (P : Input) (xs : List ℕ)
    (h : xs.length = N P) : searchFee P.normalized xs (B P) ≤ searchBill a B N P := by
  have hb := search_fee_split P.normalized (List.replicate (WordFlow.tapeLength P a) 0) (B P)
  rw [List.length_replicate] at hb
  change WordFlow.searchBill a B P = searchFee P.normalized [] (B P) + _ at hb
  rw [search_fee_split, h]
  unfold searchBill tapeRate
  omega

noncomputable def prepareBill (a : ℕ) (N : Input → ℕ) (P : Input) :=
  WordFlow.Installed.prepareBill a P + 4*N P

theorem prepare_work (a : ℕ) {N : Input → ℕ} (hn : Size.Linear N) : Size.Linear (prepareBill a N) :=
  (Size.liftLinear (WordFlow.Installed.prepareBill_linear a)).add (hn.scale 4)

-- Sketch: Preparation charges four cells per tape digit, and all
-- other terms are independent of the wider explicit cap.
theorem prepare_fee_le (a : ℕ) (W N : Input → ℕ) (P : Input) (xs : List ℕ)
    (h : xs.length = N P) :
    prepareFee P.normalized (Size.config a (W P)) xs coeff degree ≤ prepareBill a N P := by
  unfold prepareBill WordFlow.Installed.prepareBill prepareFee publicFee
  simp only [Size.config, WordFlow.Installed.config, List.length_replicate, h]
  omega

def SearchPrice (a : ℕ) (W N : Input → ℕ) : Prop :=
  ∃ f, Size.Linear f ∧ ∀ (P : Input) (xs : List (Fin 2)), xs.length = N P →
    search.plan.cost (WordFlow.request (WordFlow.input P a (2^W P) xs)) ≤ f P

-- Sketch: The existing ranked search accepts any tape of sufficient
-- length. Substitute the generalized source-work bound and charge
-- the actual preparation and search fees on that tape.
theorem search_price (a : ℕ) {W N B : Input → ℕ} (hb : Size.Linear B) (hn : Size.Linear N)
    (hp : PricedSteps a W N B) (hres : ∀ P, WordFlow.reserve P a ≤ W P)
    (ht : ∀ P, WordFlow.tapeLength P a ≤ N P) : SearchPrice a W N := by
  refine ⟨_, (prepare_work a hn).add (search_work a hb hn), ?_⟩
  intro P xs hlen
  have hx : (xs.map Fin.val).length = N P := by rw [List.length_map, hlen]
  have hg : Refine.GraphCall.RealizesAt P.normalized graph (Size.config a (W P)) :=
    GraphMachine.realizes _ _ LocalNodeWords.node_live LocalNodeWords.concrete_replay
  have hc : 2^(globalCapBits (Size.config a (W P)).1 (scaleBits P.normalized.decisionScale)
      (Size.config a (W P)).2.1) ≤ (Size.config a (W P)).2.2 := Nat.pow_le_pow_right (by decide) (hres P)
  have hr := realizesThresholds _ _ _ hg P.normalized_positive hc
  have hd := globalCap_numerical hc
  have hl := search_cost _ _ _ _ _ _ P.normalized_positive le_rfl hr hd coeff degree
    metric (hp P _ hx) ((ht P).trans_eq hx.symm)
  have hf := prepare_shared_cost P.normalized (Size.config a (W P)) (xs.map Fin.val) coeff degree
    (publicAdequate _ _ hd)
  have hprep := hf.trans (prepare_fee_le a W N P _ hx)
  have hsearch := hl.trans (search_fee_le a B N P _ hx)
  rw [WordFlow.request_eq]
  exact Nat.add_le_add hprep hsearch

-- Sketch: Use the same uniform graph coefficient and allow the
-- complete tape length in its surrounding numerical refinement.
theorem priced (a : ℕ) {W N : Input → ℕ} (hw : Size.Small W)
    (hres : ∀ P, WordFlow.reserve P a ≤ W P) (hn : Size.Linear N)
    (ht : ∀ P, WordFlow.tapeLength P a ≤ N P) : SearchPrice a W N := by
  obtain ⟨A, ha, hp⟩ := Size.parent_prices a hw hres
  exact search_price a (step_work a hw ha hn) hn (priced_steps a hp hres) hres ht

end BlockFlow.MaxFlow.Public.Extra
