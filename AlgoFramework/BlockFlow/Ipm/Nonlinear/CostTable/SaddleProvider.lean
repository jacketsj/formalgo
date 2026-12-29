import BlockFlow.Ipm.Nonlinear.CostTable.SaddleLayout
import BlockFlow.Ipm.Nonlinear.Oracle.LocalGradient

/-! # Reuse one prepared local provider for a saddle block

The same local measured value-gradient callback used by the full
provider can be projected to the local gradient required by the
single-block saddle response. The local coordinate equivalence
identifies its original block cost exactly, and the existing cost
oracle theorem supplies the required FSpec for the saddle system. -/
namespace BlockFlow.Ipm.Nonlinear.CostTable
open Engine BlockFlow.Spec BlockFlow.Gen.BinaryRounding Gen.Curvature
open Saddle Rbcd Rbcd.BlockSolver

variable {J K : Nat} {L : Layout J K} {V : Type}

/-- Project the local gradient, retaining the original local
method's scalar requests. The charged local invocation is the
same one used by the full provider. -/
def gradientOfCall (calls : Calls L V) (B : Fin K) : Oracle.CostCall V (width L B) :=
  fun z=>(fun r=>vectorFn r.value.2) <$> calls B z

theorem gradientOfCall_within (calls : Calls L V) (B : Fin K) (z : Fin (width L B)→V)
    (hCost T : Nat) (hc : (calls B z).Accounts (opFee hCost) (fun r t=>r.cost+t ≤ T)) :
    (gradientOfCall calls B z).Within (opFee hCost) T := by
  have hw : (calls B z).Within (opFee hCost) T := hc.weaken (fun _ _ h=>by omega)
  exact hw.map _

theorem gradientOfCall_eval (calls : Calls L ℝ) (B : Fin K) (u : Fin (width L B)→ℝ) :
    evalExact (gradientOfCall calls B u)=vectorFn (evalExact (calls B u)).value.2 := by
  unfold gradientOfCall
  simp only [← bind_pure_comp,evalExact_bind,evalExact_pure,Function.comp_apply]

variable {I : BlockInstance} {X : I.Coord→ℝ} {y : I.Row→ℝ} {st : I.Stage}
  {gC : (Fin I.J→ℝ)→Fin I.J→ℝ} {cuts : List (Finset (Fin (I.n+I.m)))}
  {h α mu : ℝ} (hyp : Hyp I X cuts gC h α mu) (hτ : 0 ≤ st.tau)

variable {eC : CoordNum I} {eP : CutNum I cuts.length} {eB : BlockNum I}

local notation "sys" => systemWith X y st gC cuts eC eP eB hyp hτ

variable {L₀ : Layout I.J I.K} (hl : Valid L₀ I.block) (ranks : Vector Nat I.J) (hr : RankRep L₀ ranks)
    (calls : Calls L₀ ℝ)

-- Sketch: Project the exact local gradient from the measured
-- callback, then use equality of the local value functions in
-- the two coordinate systems and the proved saddle oracle
-- contract for a local cost-gradient provider.
theorem loadCostSpec {D : ℝ} (hcurv : CurvatureBound D I.totalCost) (hg : gC=costGrad I.totalCost)
    (hc : LocalSpec I hl ranks hr calls) (B : Fin I.K) :
    Oracle.CostSpec (eC := eC) (eP := eP) (eB := eB) hyp hτ (loadBlock (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ B) (loadFiberIndex (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ hl ranks hr B) (gradientOfCall calls B) := by
  apply Oracle.localCost_oracle_spec (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ hcurv hg
  intro z hz
  rw [gradientOfCall_eval,saddle_localCost_eq (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ hl ranks hr B]
  exact funext (hc B z hz).2

/-- Concrete load-fiber block map using the same prepared cost
callback as the full provider. The source arrays are mathematical
observations of the prepared grouped input data. -/
noncomputable def loadBlockMap (B : Fin I.K) : Arithmetic.BlockCall sys (loadBlock (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ B) ℝ :=
  Oracle.blockMapM (loadFiberIndex (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ hl ranks hr B)
    (Oracle.sourceData (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ (loadBlock (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ B) (loadFiberIndex (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ hl ranks hr B)) (gradientOfCall calls B)

theorem loadBlockMap_spec {D : ℝ} (hcurv : CurvatureBound D I.totalCost) (hg : gC=costGrad I.totalCost)
    (hc : LocalSpec I hl ranks hr calls) (B : Fin I.K) :
    Arithmetic.FSpec sys (loadBlock (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ B) (loadBlockMap (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ hl ranks hr calls B) :=
  Oracle.blockMapM_spec (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ _ _ _ (loadCostSpec (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ hl ranks hr calls hcurv hg hc B)

-- Sketch: The local block-map price includes the already proved
-- local gradient provider price; no global dimension appears.
theorem loadBlockMap_within (B : Fin I.K) (r : Fiber sys (loadBlock (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ B)→ℝ) (hCost T : Nat)
    (hc : ∀ z,(calls B z).Accounts (opFee hCost) (fun out t=>out.cost+t ≤ T)) :
    (loadBlockMap (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ hl ranks hr calls B r).Within (opFee hCost) (Oracle.blockFee (width L₀ B) T) :=
  Oracle.blockMapM_within _ _ _ r hCost T (fun z=>gradientOfCall_within calls B z hCost T (hc z))

end BlockFlow.Ipm.Nonlinear.CostTable
