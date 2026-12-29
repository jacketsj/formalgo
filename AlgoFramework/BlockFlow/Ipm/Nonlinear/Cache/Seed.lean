import BlockFlow.Ipm.Nonlinear.Cache.PricePatch

/-!
# Zero-iterate initialization

The initial b_i values are the represented block dimensions.
Initialize colB from the sparse block columns, including their
actual b_i weights. All other cached values and the sum tree
are populated by the opaque scalar service.
-/

namespace BlockFlow.Ipm.Nonlinear.Cache

open Engine BlockFlow.Impl BlockFlow.Spec BlockFlow.Rbcd Finset

/-- Store a public natural dimension in the opaque scalar representation. -/
def dimensionM {V : Type} (n : ℕ) : Method (OpRet V) V :=
  Method.ask (R := OpRet V) (.const n)

-- Sketch: Exact natural-to-rational-to-real casts agree.
@[simp] theorem dimensionM_eval (n : ℕ) : evalExact (dimensionM (V := ℝ) n) = (n : ℝ) := by
  change (((n : ℚ) : ℝ)) = _
  norm_num

-- Sketch: The public dimension needs one scalar constant operation.
theorem dimensionM_within {V : Type} (n hCost : ℕ) :
    (dimensionM (V := V) n).Within (opFee hCost) 1 :=
  Method.within_ask _ _

/-- Initialize the persistent arrays and the sum-tree leaves at zero. -/
def seedM {V : Type} [Inhabited V] {N p q : ℕ} (d : Data V N p q) :
    Method (OpRet V) (State V N p q) := do
  let z ← Method.ask (R := OpRet V) (.const 0)
  let one ← Method.ask (R := OpRet V) (.const 1)
  let b ← Method.gather (fun i : Fin q => dimensionM (V := V) (d.members i).length)
  let colB ← Method.gather (fun j : Fin p => weightedSumM (d.columns j) b z)
  let P ← Method.gather (fun j : Fin p => priceValueM (d.g j) one (colB j))
  let blockW ← Method.gather (fun i : Fin q => blockValueM (b i) (d.F0 i))
  let colW ← Method.gather (fun j : Fin p => colValueM one (d.colTotal j))
  let w := Fin.addCases (Fin.addCases P blockW) colW
  let tree ← loadLeavesM w
  pure ⟨fun _ => z, fun _ => z, b, fun _ => one, fun _ => z, colB, P, z, fun _ => z, tree⟩

-- Sketch: At zero, b_i is its block dimension and a_j=1.
-- The column initialization is its exact sparse dot product.
theorem seedM_spec {S : SaddleSystem} {d : Data ℝ S.N S.p S.q} (hd : d.Rep S) :
    (evalExact (seedM d)).Rep S 0 0 := by
  let b := fun i : Fin S.q => ((d.members i).length : ℝ)
  let col := fun j : Fin S.p => evalExact (weightedSumM (d.columns j) b 0)
  let P := fun j : Fin S.p => 200*(1+|d.g j|+col j)
  let blockW := fun i : Fin S.q => 200*(b i+d.F0 i)
  let colW := fun j : Fin S.p => 200*d.colTotal j
  let w : Fin (S.p+S.q+S.p) → ℝ := Fin.addCases (Fin.addCases P blockW) colW
  let tree := evalExact (loadLeavesM w)
  have hb : b = S.bCoef 0 := by
    funext i
    unfold b
    rw [hd.members_length]
    simp [SaddleSystem.blockDim, SaddleSystem.bCoef]
  have hcol : col = Cache.colB S 0 := by
    funext j
    unfold col Cache.colB
    rw [weightedSumM_spec (hd.columns j), hb]
  have hP : P = S.priceRate 0 0 := by
    funext j
    unfold P SaddleSystem.priceRate SaddleSystem.aCoef
    rw [hd.g, hcol]
    simp [Cache.colB]
  have hblock : blockW = fun i => 200*(S.bCoef 0 i+∑ c with S.blk c=i, |S.F 0 c|) := by
    funext i
    unfold blockW
    rw [hb, hd.F0]
  have hcolW : colW = fun j => 200*S.aCoef 0 j*S.colTotal j := by
    funext j
    simp [colW, hd.colTotal, SaddleSystem.aCoef]
  have hw : w = S.leafWeight 0 0 := by
    unfold w SaddleSystem.leafWeight
    rw [hP, hblock, hcolW]
  have ht := loadLeavesM_spec w
  have he : evalExact (seedM d) =
      (⟨0, 0, b, fun _ => 1, 0, col, P, 0, 0, tree⟩ : State ℝ S.N S.p S.q) := by
    simp only [seedM, evalExact_bind, evalExact_ask, evalOp, eval_gather, evalExact_pure,
      priceValueM_eval, blockValueM_eval, colValueM_eval]
    unfold tree w P blockW colW col b
    simp [dimensionM_eval]
    exact ⟨rfl,rfl⟩
  rw [he]
  refine ⟨rfl, rfl, hb, ?_, ?_, hcol, hP, ?_, rfl, ht.1.trans hw, ht.2⟩
  · funext j
    simp [SaddleSystem.aCoef]
  · funext j
    simp [SaddleSystem.MT]
  · simp

/-- The scalar-service initialization bill includes the sparse column
entries, the explicit per-index work and the tree construction. -/
def seedFee {V : Type} {N p q : ℕ} (d : Data V N p q) : ℕ :=
  2+q+(∑ j, 2*(d.columns j).length)+5*p+3*q+3*p+4*(p+q+p)+4

-- Sketch: Each indexed gather pays the actual per-index bill; the
-- sparse columns are never padded to a dense block-price rectangle.
theorem seedM_within {V : Type} [Inhabited V] {N p q : ℕ} (d : Data V N p q) (hCost : ℕ) :
    (seedM d).Within (opFee hCost) (seedFee d) := by
  unfold seedM seedFee
  let C := ∑ j, 2*(d.columns j).length
  let T := 4*(p+q+p)+4
  refine ask_then_within (n := 1+q+C+5*p+3*q+3*p+T) (by unfold C T; simp [opFee] <;> omega) ?_
  intro z
  refine ask_then_within (n := q+C+5*p+3*q+3*p+T) (by simp [opFee] <;> omega) ?_
  intro one
  have hb : (Method.gather (fun i : Fin q => dimensionM (V := V) (d.members i).length)).Within
      (opFee hCost) q := by
    simpa using (gather_within (A := V) (hCost := hCost) (b := 1)
      (fun i : Fin q => dimensionM_within (V := V) (d.members i).length hCost))
  refine (hb.bind (m := C+5*p+3*q+3*p+T) ?_).mono (by omega)
  intro b
  have hc := gather_within_sum (fun j : Fin p => weightedSumM_within (d.columns j) b z hCost)
  refine (hc.bind (m := 5*p+3*q+3*p+T) ?_).mono (by unfold C; omega)
  intro col
  have hp := gather_within (fun j : Fin p => priceValueM_within (d.g j) one (col j) hCost)
  refine (hp.bind (m := 3*q+3*p+T) ?_).mono (by omega)
  intro P
  have hB := gather_within (fun i : Fin q => blockValueM_within (b i) (d.F0 i) hCost)
  refine (hB.bind (m := 3*p+T) ?_).mono (by omega)
  intro bW
  have hC := gather_within (fun j : Fin p => colValueM_within (V := V) one (d.colTotal j) hCost)
  refine (hC.bind (m := T) ?_).mono (by omega)
  intro cW
  exact (loadLeavesM_within (V := V) (Fin.addCases (Fin.addCases P bW) cW) hCost).bind (m := 0) fun _ =>
    Method.within_pure _ _

end BlockFlow.Ipm.Nonlinear.Cache
