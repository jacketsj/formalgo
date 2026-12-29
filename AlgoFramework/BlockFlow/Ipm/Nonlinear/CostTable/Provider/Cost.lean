import BlockFlow.Ipm.Nonlinear.CostTable.Provider.Layout

/-!
# Dispatch the original local cost-gradient callback

The singleton edge-coordinate blocks have no nonlinear cost
contribution. The corresponding placeholder cost method simply
returns its own input and is never queried by the saddle map.
Load blocks call the prepared local cost service and project its
stored gradient. The selected index is shared with the oracle.
-/
namespace BlockFlow.Ipm.Nonlinear.CostTable.Provider
open Engine BlockFlow.Spec Saddle Rbcd BlockSolver Oracle Gen.Curvature

variable {I : BlockInstance} {X : I.Coord→ℝ} {y : I.Row→ℝ} {st : I.Stage}
  {gC : (Fin I.J→ℝ)→Fin I.J→ℝ} {cuts : List (Finset (Fin (I.n+I.m)))}
  {h α mu : ℝ} (hyp : Hyp I X cuts gC h α mu) (hτ : 0 ≤ st.tau)
variable {eC : CoordNum I} {eP : CutNum I cuts.length} {eB : BlockNum I}

local notation "sys" => systemWith X y st gC cuts eC eP eB hyp hτ

/-- A placeholder for a cost callback on nonload coordinates.
The actual block map skips it on such a block. -/
def idleCost {V : Type} {k : ℕ} : CostCall V k := fun z => pure z

-- Sketch: A nonload key cannot contain any load coordinate, so
-- the cost specification has no selected load component to check.
theorem nonloadCost_spec {i : Fin (sys).q} {k : ℕ} (index : Fiber sys i ≃ Fin k)
    (hn : isLoadKey I (blockAt (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ i) = false) :
    CostSpec (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ i index (idleCost (V:=ℝ)) := by
  intro z hz c j hc
  have hk := load_key (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ i c
  rw [hc,hn] at hk
  exact Bool.noConfusion hk

/-- The local provider's cardinality, coordinate index and cost method. -/
structure Local (S : SaddleSystem) (i : Fin S.q) (V : Type) where
  frame : Frame S i
  cost : CostCall V frame.size

variable {L : Layout I.J I.K} (hl : Valid L I.block) (ranks : Vector Nat I.J) (hr : RankRep L ranks)

/-- Select the already implemented local cost provider by original key. -/
noncomputable def localKey {V : Type} (calls : Calls L V) :
    (key : Key I) → Local sys (keyIndex (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ key) V
  | .inl e => ⟨frameKey (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ hl ranks hr (.inl e), idleCost⟩
  | .inr (.inl e) => ⟨frameKey (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ hl ranks hr (.inr (.inl e)), idleCost⟩
  | .inr (.inr B) => ⟨frameKey (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ hl ranks hr (.inr (.inr B)), gradientOfCall calls B⟩

/-- The corresponding local provider at each native saddle index. -/
noncomputable def localAt {V : Type} (calls : Calls L V) (i : Fin (sys).q) : Local sys i V :=
  keyIndex_blockAt (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ i ▸ localKey (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ hl ranks hr calls (blockAt (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ i)

-- Sketch: The native decode/encode round trip preserves the original provider.
theorem localAt_key {V : Type} (calls : Calls L V) (key : Key I) :
    localAt (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ hl ranks hr calls (keyIndex (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ key) =
      localKey (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ hl ranks hr calls key := by
  unfold localAt
  exact transport_key (P := fun i => Local sys i V) (keyIndex (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ) (localKey (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ hl ranks hr calls)
    (blockAt_keyIndex (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ key)

-- Sketch: Flow and slack specifications are vacuous; the load
-- provider is the exact original gradient in its prepared order.
theorem localKey_spec (calls : Calls L ℝ) {D : ℝ} (hcurv : CurvatureBound D I.totalCost)
    (hg : gC = costGrad I.totalCost) (hc : LocalSpec I hl ranks hr calls) (key : Key I) :
    let a := localKey (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ hl ranks hr calls key
    CostSpec (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ (keyIndex (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ key) a.frame.index a.cost := by
  rcases key with e|e|B
  · exact nonloadCost_spec (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ _ (by rw [blockAt_keyIndex]; rfl)
  · exact nonloadCost_spec (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ _ (by rw [blockAt_keyIndex]; rfl)
  · exact loadCostSpec (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ hl ranks hr calls hcurv hg hc B

-- Sketch: Apply the key-specific proof at the decoded original key.
theorem localAt_spec (calls : Calls L ℝ) {D : ℝ} (hcurv : CurvatureBound D I.totalCost)
    (hg : gC = costGrad I.totalCost) (hc : LocalSpec I hl ranks hr calls) (i : Fin (sys).q) :
    let a := localAt (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ hl ranks hr calls i
    CostSpec (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ i a.frame.index a.cost := by
  let key := blockAt (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ i
  have he : keyIndex (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ key = i := keyIndex_blockAt (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ i
  rw [← he,localAt_key]
  exact localKey_spec (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ hl ranks hr calls hcurv hg hc key

-- Sketch: Nonload cost providers are pure. The load branch keeps
-- exactly the local service's original accounting allowance.
theorem localKey_within {V : Type} (calls : Calls L V) (hCost T : ℕ)
    (hc : ∀ B z,(calls B z).Accounts (opFee hCost) (fun out t => out.cost+t ≤ T))
    (key : Key I) (z : Fin (localKey (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ hl ranks hr calls key).frame.size → V) :
    ((localKey (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ hl ranks hr calls key).cost z).Within (opFee hCost) T := by
  rcases key with e|e|B
  · exact Method.within_pure _ _
  · exact Method.within_pure _ _
  · exact gradientOfCall_within calls B z hCost T (hc B z)

-- Sketch: Transfer the per-key bound to the actual native index.
theorem localAt_within {V : Type} (calls : Calls L V) (hCost T : ℕ)
    (hc : ∀ B z,(calls B z).Accounts (opFee hCost) (fun out t => out.cost+t ≤ T))
    (i : Fin (sys).q) : ∀ z,
    ((localAt (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ hl ranks hr calls i).cost z).Within (opFee hCost) T := by
  let key := blockAt (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ i
  have he : keyIndex (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ key = i := keyIndex_blockAt (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ i
  rw [← he,localAt_key]
  exact localKey_within (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ hl ranks hr calls hCost T hc key

end BlockFlow.Ipm.Nonlinear.CostTable.Provider
