import BlockFlow.Impl.Fair.PairMeasure
import BlockFlow.Impl.Fair.PackedProviderPlan
import BlockFlow.Impl.CMGGame.RoundMeasure

/-!
# Concrete measured packed fair providers

Instantiate both phases of the measured fair pair with the actual
sparse directed solver and their separately chosen public counts.
The returned flow is materialized into the same indexed reply
record. The game and repair closures share one actual charged
packed endpoint and row-index preparation.
-/

namespace BlockFlow.Impl.Fair

open Engine Engine.Library BlockFlow.Gen BlockFlow.Spec BlockFlow.Gen.BinaryRounding BlockFlow.Impl.CMGGame
open BlockFlow.Impl.PackedGraph

variable {V : Type} [Inhabited V] {n m L : ℕ}

/-- Actual measured fair pair from the common public counts. -/
def pairFromCountsMeasured (x : Euler.Input n m) (d : RowData n m L)
    (a : FairCounts) (c : Fin m → V) (s t : Fin n) (ε q : V) :
    Method (OpRet V) (Charged (Option (Vector Bool n × (Fin m → V)))) :=
  pairMWithMeasured x c (routingMeasured (storedGraph x) d a.residual)
    (routingMeasured (storedGraph x) d a.correction) s t ε q a.outer

-- Sketch: Erase the measured fair pair and both actual routing meters.
theorem pairFromCountsMeasured_value (x : Euler.Input n m) (d : RowData n m L)
    (a : FairCounts) (c : Fin m → V) (s t : Fin n) (ε q : V) :
    Charged.value <$> pairFromCountsMeasured x d a c s t ε q = pairFromCountsM x d a c s t ε q := by
  rw [pairFromCountsMeasured, pairMWithMeasured_value, routingMeasured_value, routingMeasured_value]
  rfl

/-- The two configured routing response counts supply the actual
structural charge of the measured fair pair. -/
def countsPairStructuralBudget (n m L vertices edges : ℕ) (a : FairCounts) : ℕ :=
  pairStructuralBudget n m a.outer (routingStructuralBudget n m L vertices edges a.residual)
    (routingStructuralBudget n m L vertices edges a.correction)

-- Sketch: Instantiate each callback's structural allowance using
-- the concrete measured directed provider bound.
theorem pairFromCountsMeasured_work (x : Euler.Input n m) (d : RowData n m L)
    (a : FairCounts) (c : Fin m → V) (s t : Fin n) (ε q : V) :
    (pairFromCountsMeasured x d a c s t ε q).Ensures (fun out =>
      out.cost ≤ countsPairStructuralBudget n m L d.vertexSize d.edgeSize a) :=
  pairMWithMeasured_work x c _ _ s t ε q a.outer _ _
    (routingMeasured_work (storedGraph x) d a.residual)
    (routingMeasured_work (storedGraph x) d a.correction)

variable {k l : ℕ}

/-- Actual measured fair reply with one charged indexed flow-vector
materialization on the successful pair branch. -/
def countsFairMeasured (x : Euler.Input (k + 3) (l + (k + (k + k))))
    (d : RowData (k + 3) (l + (k + (k + k))) L)
    (a : FairCounts) (ε q : V) : MeasuredFairCall V k l := fun cap => do
  let out ← pairFromCountsMeasured x d a cap (Fin.natAdd k 1) (Fin.natAdd k 2) ε q
  match out.value with
  | none => pure ⟨none, out.cost⟩
  | some (S, f) =>
    let reply := fairDataPlan S f
    pure ⟨some reply.value, out.cost + reply.cost⟩

-- Sketch: Remove the measured pair and reply materialization
-- charges; their actual cut and indexed flow values agree with
-- the concrete fair callback.
theorem countsFairMeasured_value (x : Euler.Input (k + 3) (l + (k + (k + k))))
    (d : RowData (k + 3) (l + (k + (k + k))) L)
    (a : FairCounts) (ε q : V) :
    (countsFairMeasured x d a ε q).erase = countsFairCall x d a ε q := by
  funext cap
  unfold MeasuredFairCall.erase countsFairMeasured countsFairCall fairReplyM
  rw [← bind_pure_comp, bind_assoc]
  conv_rhs => rw [← pairFromCountsMeasured_value, ← bind_pure_comp, bind_assoc]
  apply congrArg (fun h => pairFromCountsMeasured x d a cap (Fin.natAdd k 1) (Fin.natAdd k 2) ε q >>= h)
  funext out
  simp only [pure_bind]
  cases hv : out.value with
  | none => rfl
  | some z => cases z; rfl

/-- The measured call pays its pair allowance and one possible
indexed flow materialization. -/
def countsFairStructuralBudget (n m L vertices edges : ℕ) (a : FairCounts) : ℕ :=
  countsPairStructuralBudget n m L vertices edges a + 4 * m + 1

-- Sketch: The actual pair has the two-callback structural bound.
-- A successful result makes one charged finite vector fill; failure
-- returns its already incurred meter.
theorem countsFairMeasured_work (x : Euler.Input (k + 3) (l + (k + (k + k))))
    (d : RowData (k + 3) (l + (k + (k + k))) L)
    (a : FairCounts) (ε q : V) (cap : Fin (l + (k + (k + k))) → V) :
    (countsFairMeasured x d a ε q cap).Ensures (fun out =>
      out.cost ≤ countsFairStructuralBudget (k + 3) (l + (k + (k + k)))
        L d.vertexSize d.edgeSize a) := by
  unfold countsFairMeasured
  rw [Method.ensures_bind]
  refine (pairFromCountsMeasured_work x d a cap (Fin.natAdd k 1) (Fin.natAdd k 2) ε q).weaken ?_
  intro out hout
  cases h : out.value with
  | none =>
    apply (Method.ensures_pure _ _).mpr
    change out.cost ≤ _
    unfold countsFairStructuralBudget
    omega
  | some z =>
    obtain ⟨S, f⟩ := z
    apply (Method.ensures_pure _ _).mpr
    have hf := fairDataPlan_cost S f
    change out.cost + (fairDataPlan S f).cost ≤ _
    unfold countsFairStructuralBudget
    omega

variable {a : ℕ}

/-- Prepare one actual graph/row pair for both measured callbacks.
Unlike evaluating each closure's setup separately, the charged
packed data plan is evaluated once at the current compact parent. -/
def measuredPackedProvidersPlan (d : Data V n m a k l) (counts : FairCounts)
    (ε qRound qRepair : V) : Charged (MeasuredFairCall V k l × MeasuredFairCall V k l) :=
  (packedProviderDataPlan d).thenDo fun input =>
    Charged.pay 1 (countsFairMeasured input.1 input.2 counts ε qRound,
      countsFairMeasured input.1 input.2 counts ε qRepair)

-- Sketch: The actual shared graph/row setup is equal to the
-- original represented data. Erase each measured callback.
theorem measuredPackedProvidersPlan_value (d : Data V n m a k l) (counts : FairCounts)
    (ε qRound qRepair : V) :
    let out := (measuredPackedProvidersPlan d counts ε qRound qRepair).value
    (out.1.erase, out.2.erase) = providersFromCounts counts ε qRound qRepair d := by
  simp only [measuredPackedProvidersPlan, Charged.thenDo_value, Charged.pay_value,
    packedProviderDataPlan_value, countsFairMeasured_value, providersFromCounts]

end BlockFlow.Impl.Fair
