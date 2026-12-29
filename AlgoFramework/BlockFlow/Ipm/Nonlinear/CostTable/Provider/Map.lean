import BlockFlow.Ipm.Nonlinear.CostTable.Provider.Cost

/-!
# Whole opaque saddle F provider

The static table holds the base, linear, price and multiplicity
scalars once per primal coordinate. The selected block exposes its
own local view by the prepared member index; neither the cost
callback nor the per-query arithmetic scans the unselected entries.
-/
namespace BlockFlow.Ipm.Nonlinear.CostTable.Provider
open Engine BlockFlow.Spec Saddle Rbcd BlockSolver Oracle Gen.Curvature

/-- Prepared scalar input arrays. These can be supplied by a
charged outer builder and exposed by indexed reads. -/
structure Table (S : SaddleSystem) (V : Type) where
  base : Fin S.N → V
  linear : Fin S.N → V
  price : Fin S.N → V
  mult : Fin S.N → V
  h : V
  alpha : V
  tau : V
  loads : Fin S.q → Bool

/-- Restrict the prepared global table to the selected fiber.
All entries are local indexed views of already stored scalars. -/
def Table.localData {S : SaddleSystem} {V : Type} (d : Table S V)
    {i : Fin S.q} (a : Frame S i) : Oracle.Data V a.size where
  base := fun j => d.base (a.index.symm j).val
  linear := fun j => d.linear (a.index.symm j).val
  price := fun j => d.price (a.index.symm j).val
  mult := fun j => d.mult (a.index.symm j).val
  h := d.h
  alpha := d.alpha
  tau := d.tau
  loads := d.loads i

/-- Actual whole F provider supplied to the cached solver. -/
def FCall {S : SaddleSystem} {V : Type} [Inhabited V] (d : Table S V)
    (providers : ∀ i, Local S i V) (i : Fin S.q) : Arithmetic.BlockCall S i V :=
  blockMapM (providers i).frame.index (d.localData (providers i).frame) (providers i).cost

/-- Its dense layout uses the same indexed fiber order. -/
def axes {S : SaddleSystem} {V : Type} (providers : ∀ i, Local S i V) : ∀ i, Arithmetic.Layout S i :=
  fun i => Cache.layoutFromIndex (providers i).frame.index

-- Sketch: The existing block map pays only its local arithmetic
-- and the chosen cost callback. Cardinality identifies its fee.
theorem FCall_within {S : SaddleSystem} {V : Type} [Inhabited V] (d : Table S V)
    (providers : ∀ i, Local S i V) (hCost T : ℕ)
    (hc : ∀ i z, ((providers i).cost z).Within (opFee hCost) T)
    (i : Fin S.q) (r : Fiber S i → V) :
    (FCall d providers i r).Within (opFee hCost) (Oracle.blockFee (S.blockDim i) T) := by
  unfold FCall
  rw [← (providers i).frame.size_eq]
  exact blockMapM_within _ _ _ r hCost T (hc i)

variable {I : BlockInstance} {X : I.Coord→ℝ} {y : I.Row→ℝ} {st : I.Stage}
  {gC : (Fin I.J→ℝ)→Fin I.J→ℝ} {cuts : List (Finset (Fin (I.n+I.m)))}
  {h α mu : ℝ} (hyp : Hyp I X cuts gC h α mu) (hτ : 0 ≤ st.tau)
variable {eC : CoordNum I} {eP : CutNum I cuts.length} {eB : BlockNum I}

local notation "sys" => systemWith X y st gC cuts eC eP eB hyp hτ

/-- Mathematical observation of the prepared full scalar table. -/
noncomputable def sourceTable : Table sys ℝ where
  base := fun c => X (coordAt (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ c)
  linear := fun c => st.c (coordAt (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ c)
  price := fun c => I.AT y (coordAt (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ c)
  mult := fun c => I.mult (coordAt (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ c)
  h := h
  alpha := α
  tau := st.tau
  loads := fun i => isLoadKey I (blockAt (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ i)

-- Sketch: Local indexed reads are exactly the already certified
-- sourceData fields of the saddle-block arithmetic.
theorem sourceTable_local {i : Fin (sys).q} (a : Frame sys i) :
    (sourceTable (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ).localData a = sourceData (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ i a.index := rfl

-- Sketch: Substitute represented table fields and the selected
-- cost contract in the exact saddle block-map theorem.
theorem FCall_spec (d : Table sys ℝ) (hd : d = sourceTable (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ)
    (providers : ∀ i, Local sys i ℝ)
    (hc : ∀ i, CostSpec (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ i (providers i).frame.index (providers i).cost)
    (i : Fin (sys).q) : Arithmetic.FSpec sys i (FCall d providers i) := by
  rw [hd,FCall,sourceTable_local]
  exact blockMapM_spec (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ i _ _ (hc i)

variable {L : Layout I.J I.K} (hl : Valid L I.block) (ranks : Vector Nat I.J) (hr : RankRep L ranks)

/-- Source instance of the physical provider, using its represented
scalar table. Generic FCall accepts an arbitrary supplied table. -/
noncomputable def sourceFCall (calls : Calls L ℝ) : ∀ i, Arithmetic.BlockCall sys i ℝ :=
  FCall (sourceTable (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ) (localAt (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ hl ranks hr calls)

-- Sketch: Apply the exact local cost contract at every original key.
theorem sourceFCall_spec (calls : Calls L ℝ) {D : ℝ} (hcurv : CurvatureBound D I.totalCost)
    (hg : gC = costGrad I.totalCost) (hc : LocalSpec I hl ranks hr calls) (i : Fin (sys).q) :
    Arithmetic.FSpec sys i (sourceFCall (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ hl ranks hr calls i) :=
  FCall_spec (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ _ rfl _ (localAt_spec (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ hl ranks hr calls hcurv hg hc) i

-- Sketch: Every local key has the original cost allowance T;
-- the selected arithmetic map adds exactly its block-size fee.
theorem sourceFCall_within (calls : Calls L ℝ) (hCost T : ℕ)
    (hc : ∀ B z,(calls B z).Accounts (opFee hCost) (fun out t => out.cost+t ≤ T))
    (i : Fin (sys).q) (r : Fiber sys i → ℝ) :
    (sourceFCall (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ hl ranks hr calls i r).Within (opFee hCost)
      (Oracle.blockFee ((sys).blockDim i) T) :=
  FCall_within _ _ hCost T (localAt_within (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ hl ranks hr calls hCost T hc) i r

end BlockFlow.Ipm.Nonlinear.CostTable.Provider
