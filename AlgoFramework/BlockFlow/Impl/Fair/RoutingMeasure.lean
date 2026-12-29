import BlockFlow.Impl.Fair.WeightsMeasure
import BlockFlow.Impl.Fair.Routing

/-!
# Measured sparse directed routing

Insert the actual progress row, form its sparse inverse memberships,
and obtain normalized reciprocal scales once. Then run the measured
MWU solver and mean. The setup charge covers linear row/edge/vertex
passes, and the response charge uses the actual extended membership
volume. No dense row-by-edge or row-by-vertex table is formed.
-/

namespace BlockFlow.Impl.Fair

open Engine BlockFlow.Spec

/-- Directed callback retaining its structural meter. -/
abbrev MeasuredRouteCall (V : Type) (n m : ℕ) :=
  (Fin n → V) → BoxData V m → (Fin m → V) → Vector Bool n → V →
    Method (OpRet V) (Charged (Option (Sum (Vector Bool n) (Fin m → V))))

/-- Erase a measured callback's result charge. -/
def MeasuredRouteCall.erase {V : Type} {n m : ℕ} (call : MeasuredRouteCall V n m) :
    RouteCall V n m := fun b u c S η => Charged.value <$> call b u c S η

variable {V : Type} [Inhabited V] {n m L : ℕ} (G : Digraph n m) (d : RowData n m L)

/-- Structural allowance for progress-row construction, copying row
heads, sparse transpose, width gather and row normalization scans.
The membership counts are the actual extended row sizes. -/
def routeSetupStructuralBudget (n m L vertices edges : ℕ) : ℕ :=
  32 * (n + m + L + vertices + edges + 1)

/-- Actual measured directed primitive on one supplied residual box. -/
def routingMeasured (K : ℕ) : MeasuredRouteCall V n m := fun b u c S η => do
  let ext := d.extend G S
  let members := ext.members
  let zero ← Method.ask (R := OpRet V) (.const 0)
  let one ← Method.ask (R := OpRet V) (.const 1)
  let two ← Method.ask (R := OpRet V) (.const 2)
  let three ← Method.ask (R := OpRet V) (.const 3)
  let thirtysix ← Method.ask (R := OpRet V) (.const 36)
  let ρ ← Method.ask (R := OpRet V) (.div η thirtysix)
  let width ← widthM u two
  let caps : Fin (L + 1) → Fin m → V := Fin.cases width (fun _ : Fin L => c)
  let inv ← inversesM ext zero one three b caps
  let out ← solveWeightsMeasured G ext members u b zero one ρ inv K
  pure ⟨some out.value, routeSetupStructuralBudget n m (L + 1) ext.vertexSize ext.edgeSize + out.cost⟩

-- Sketch: All setup requests and actual row representations agree.
-- Erase the measured MWU/mean result to obtain the original routingM.
theorem routingMeasured_value (K : ℕ) :
    (routingMeasured (V := V) G d K).erase = routingM G d K := by
  funext b u c S η
  unfold MeasuredRouteCall.erase routingMeasured routingM
  rw [← bind_pure_comp]
  simp only [bind_assoc, pure_bind]
  congr 1
  funext zero
  congr 1
  funext one
  congr 1
  funext two
  congr 1
  funext three
  congr 1
  funext thirtysix
  congr 1
  funext ρ
  congr 1
  funext width
  congr 1
  funext inv
  conv_rhs => rw [← solveWeightsMeasured_value, ← bind_pure_comp, bind_assoc]
  congr 1

/-- Structural route fee before enlarging the original fixed-family
membership counts by public sparse overlap bounds. -/
def routingStructuralBudget (n m L vertices edges K : ℕ) : ℕ :=
  routeSetupStructuralBudget n m (L + 1) (vertices + n) (edges + m) +
    solveWeightsStructuralBudget n m (L + 1) (vertices + n) (vertices + n) K

-- Sketch: The extended row contains at most n vertices and m
-- edges. Its inverse transpose has at most the same vertex volume.
-- Enlarge the actual setup and measured solver fees accordingly.
theorem routingMeasured_work (K : ℕ) (b : Fin n → V) (u : BoxData V m) (c : Fin m → V)
    (S : Vector Bool n) (η : V) :
    (routingMeasured G d K b u c S η).Ensures (fun out =>
      out.cost ≤ routingStructuralBudget n m L d.vertexSize d.edgeSize K) := by
  let ext := d.extend G S
  have hv : ext.vertexSize ≤ d.vertexSize + n := by
    simpa [add_comm] using extend_vertexSize G d S
  have he : ext.edgeSize ≤ d.edgeSize + m := by
    simpa [add_comm] using extend_edgeSize G d S
  have hm := (members_size ext).trans hv
  unfold routingMeasured
  simp only [Method.ensures_bind]
  apply Method.any_reply
  intro zero
  apply Method.any_reply
  intro one
  apply Method.any_reply
  intro two
  apply Method.any_reply
  intro three
  apply Method.any_reply
  intro thirtysix
  apply Method.any_reply
  intro ρ
  apply Method.any_reply
  intro width
  apply Method.any_reply
  intro inv
  refine (solveWeightsMeasured_work G ext ext.members u b zero one ρ inv K).weaken ?_
  intro out hout
  apply (Method.ensures_pure _ _).mpr
  change routeSetupStructuralBudget n m (L + 1) ext.vertexSize ext.edgeSize + out.cost ≤ _
  unfold routingStructuralBudget
  apply Nat.add_le_add
  · unfold routeSetupStructuralBudget
    gcongr
  · refine hout.trans ?_
    unfold solveWeightsStructuralBudget weightStructuralBudget responseStructuralBudget
      responseScanBudget updateScanBudget
    gcongr

end BlockFlow.Impl.Fair
