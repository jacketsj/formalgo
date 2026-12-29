import BlockFlow.Impl.Fair.ProviderSchedule
import BlockFlow.Impl.Fair.PackedRowPlan

/-!
# Charged construction of both providers at a represented parent

A shared integer schedule and a single charged graph/row setup
produce the two actual fair methods. Their emitted Method values
agree with the already proved packed hierarchy provider contracts.
-/

namespace BlockFlow.Impl.Fair

open Engine BlockFlow.Impl.PackedGraph BlockFlow.Impl.CMGGame
open BlockFlow.Gen BlockFlow.Gen.IncidentPack BlockFlow.Approx.Level Finset

variable {V : Type} [Inhabited V] {n m a k l : ℕ}

/-- Prepare the local shared graph and sparse rows exactly once and
retain them in both actual fair closures. -/
def packedProvidersPlan (d : Data V n m a k l)
    (counts : FairCounts) (ε qRound qRepair : V) :
    Charged (FairCall V k l × FairCall V k l) :=
  (packedProviderDataPlan d).thenDo fun input =>
    Charged.pay 1
      (countsFairCall input.1 input.2 counts ε qRound,
        countsFairCall input.1 input.2 counts ε qRepair)

/-- The charged local preparation yields exactly the certified actual
providers with the same represented graph and counts. -/
-- Sketch: Substitute the charged graph/row plan's value.
theorem packedProvidersPlan_value (d : Data V n m a k l)
    (counts : FairCounts) (ε qRound qRepair : V) :
    (packedProvidersPlan d counts ε qRound qRepair).value =
      providersFromCounts counts ε qRound qRepair d := by
  simp only [packedProvidersPlan, Charged.thenDo_value, Charged.pay_value,
    packedProviderDataPlan_value, providersFromCounts]

/-- The actual charged provider setup at an eligible parent is
near-linear in the packed local size. -/
-- Sketch: Use the represented charged data preparation bound
-- and one fixed closure-pair construction.
theorem packedProvidersPlan_cost {G : Digraph n m} {A : Finset (Fin n)}
    {d : Data V n m a k l} {p : IncidentPack G A k l} {P : Fin n → ℕ}
    {c : Fin m → V} {cuts : List (Finset (Fin n))} {L : ℕ}
    (h : Rep p d P c cuts L) (B : ℕ) (hL : L ≤ levelCountBound B)
    (counts : FairCounts) (ε qRound qRepair : V) :
    (packedProvidersPlan d counts ε qRound qRepair).cost ≤
      128 * logCount B * (k + 3 + (l + (k + (k + k))) + 1) + 1 := by
  have ha := packedProviderDataPlan_sparse_cost h B hL
  simp only [packedProvidersPlan, Charged.thenDo_cost, Charged.pay_cost]
  omega

end BlockFlow.Impl.Fair
