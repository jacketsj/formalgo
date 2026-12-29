import BlockFlow.Impl.Fair.MeanCorrect
import BlockFlow.Impl.Fair.InterfaceAt

/-!
# The concrete opaque directed routing provider

Insert the progress row, gather box half-widths and row reciprocal
scales, then run the actual bounded multiplicative-weights loop and
average its actions. All fixed rows retain their sparse represented
lists. The common parameters supply an explicit MWU allowance K.
-/

namespace BlockFlow.Impl.Fair

open Engine BlockFlow.Spec BlockFlow.Approx.Fair BlockFlow.Gen.CutCoords BlockFlow.Gen Finset

variable {V : Type} [Inhabited V] {n m L : ℕ}

/-- Half-widths of the currently directed box, gathered once. -/
def widthM (u : BoxData V m) (two : V) : Method (OpRet V) (Fin m → V) :=
  Method.gather (fun e => do
    let sum ← Method.ask (R := OpRet V) (.add (u.fwd e) (u.back e))
    Method.ask (R := OpRet V) (.div sum two))

-- Sketch: One addition and one division per local edge.
theorem widthM_within (u : BoxData V m) (two : V) (hCost : ℕ) :
    (widthM u two).Within (opFee hCost) (2 * m) := by
  unfold widthM
  refine (gather_within (b := 2) (hCost := hCost) ?_).mono (by omega)
  intro e
  exact fun _ _ => Nat.le_refl _

-- Sketch: The exact average of the two residual bounds is box width.
theorem widthM_eval (u : BoxData ℝ m) : evalExact (widthM u 2) = u.model.width := by
  rw [widthM, eval_gather]
  rfl

variable (G : Digraph n m) (d : RowData n m L)

/-- Actual opaque routed-flow or violated-cut response. -/
def routingM (K : ℕ) : RouteCall V n m := fun b u c S η => do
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
  let r ← solveWeightsM G ext members u b zero one ρ inv K
  pure (some r)

/-- Uniform charge for one complete residual call, including its
extra row and the K-response learning allowance. -/
def routingFee (n m L vertices edges K : ℕ) : ℕ :=
  (6 + 2 * m) + ((vertices + n) + (edges + m) + 5 * (L + 1)) +
    solveWeightsFee n m (L + 1) (vertices + n) (vertices + n) K

-- Sketch: The learning fee increases with both sparse membership counts.
theorem solveWeightsFee_mono (n m L K : ℕ) {v v' s s' : ℕ} (hv : v ≤ v') (hs : s ≤ s') :
    solveWeightsFee n m L v s K ≤ solveWeightsFee n m L v' s' K := by
  unfold solveWeightsFee weightStepFee responseFee
  gcongr

-- Sketch: The progress row adds at most n vertices and m boundary
-- entries. Its inverse transpose has at most that extended membership
-- volume. Compose the shared scalar setup, row inverse and solve fees.
theorem routingM_within (K : ℕ) (b : Fin n → V) (u : BoxData V m) (c : Fin m → V)
    (S : Vector Bool n) (η : V) (hCost : ℕ) :
    (routingM G d K b u c S η).Within (opFee hCost)
      (routingFee n m L d.vertexSize d.edgeSize K) := by
  let ext := d.extend G S
  have hv := extend_vertexSize G d S
  have he := extend_edgeSize G d S
  change ext.vertexSize ≤ n + d.vertexSize at hv
  change ext.edgeSize ≤ m + d.edgeSize at he
  have hm := (members_size ext).trans hv
  unfold routingM routingFee
  let invFee := (d.vertexSize + n) + (d.edgeSize + m) + 5 * (L + 1)
  let solveFee := solveWeightsFee n m (L + 1)
    (d.vertexSize + n) (d.vertexSize + n) K
  refine Method.Within.mono (n := 1 + (1 + (1 + (1 + (1 + (1 + (2*m + (invFee + solveFee)))))))) ?_ ?_
  · refine (Method.within_ask _ _).bind (fun zero => ?_)
    refine (Method.within_ask _ _).bind (fun one => ?_)
    refine (Method.within_ask _ _).bind (fun two => ?_)
    refine (Method.within_ask _ _).bind (fun three => ?_)
    refine (Method.within_ask _ _).bind (fun thirtysix => ?_)
    refine (Method.within_ask _ _).bind (fun ρ => ?_)
    refine (widthM_within u two hCost).bind (fun width => ?_)
    let caps : Fin (L + 1) → Fin m → V := Fin.cases width (fun _ : Fin L => c)
    have hi := inversesM_within (V := V) ext zero one three b caps hCost
    have hi' : (inversesM (V := V) ext zero one three b caps).Within (opFee hCost) invFee := by
      apply hi.mono
      dsimp [invFee]
      omega
    refine hi'.bind ?_
    intro inv
    have hs := solveWeightsM_within (V := V) G ext ext.members u b zero one ρ inv K hCost
    have hh : Buckets.size ext.members ≤ d.vertexSize + n := by omega
    have hv' : ext.vertexSize ≤ d.vertexSize + n := by omega
    exact ((hs.mono (solveWeightsFee_mono n m (L + 1) K hh hv')).bind (m := 0)
      (fun _ => Method.within_pure _ _))
  · dsimp [invFee, solveFee]
    omega

end BlockFlow.Impl.Fair
