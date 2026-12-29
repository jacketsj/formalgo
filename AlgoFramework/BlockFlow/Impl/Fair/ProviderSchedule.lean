import BlockFlow.Impl.Fair.LevelProvider
import BlockFlow.Impl.Fair.HierarchySchedule

/-!
# Prepare a level's public fair counts once

The actual D26 provider factory can evaluate the common charged
integer schedule once before visiting any parents. Every round and
repair then closes over the retained counts. Its value agrees with
the concrete providers already certified for the hierarchy.
-/

namespace BlockFlow.Impl.Fair

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Spec
open BlockFlow.Approx.Level BlockFlow.Impl.CMGGame

variable {V : Type} [Inhabited V] {n m : ℕ}

/-- Form a packed fair callback with already prepared public counts. -/
def countsFairCall {k l L : ℕ}
    (x : Euler.Input (k + 3) (l + (k + (k + k))))
    (d : RowData (k + 3) (l + (k + (k + k))) L) (a : FairCounts) (ε q : V) :
    FairCall V k l := fun cap =>
  fairReplyM (pairFromCountsM x d a cap (Fin.natAdd k 1) (Fin.natAdd k 2) ε q)

/-- Build both local fair services using the shared stored count record. -/
def providersFromCounts (a : FairCounts) (ε qRound qRepair : V) :
    BlockFlow.Impl.Level.Providers V n m := fun d =>
  let x := (packedAuxPlan d).value
  let rows := packedRowData d
  (countsFairCall x rows a ε qRound, countsFairCall x rows a ε qRepair)

/-- Materialize the common numerical schedule once, then retain it
across all node queries. -/
def hierarchyProviderPlan (B r : ℕ) (ε qRound qRepair : V) :
    Charged (BlockFlow.Impl.Level.Providers V n m) :=
  (hierarchyCountsPlan B r).thenDo fun a =>
    Charged.pay 1 (providersFromCounts a ε qRound qRepair)

/-- Every numerical call uses exactly the certified public counts. -/
-- Sketch: Substitute the proved schedule value and unfold the
-- two provider factories. The packed computation is identical.
theorem hierarchyProviderPlan_value (B r : ℕ) (ε qRound qRepair : V) :
    Eq (α := BlockFlow.Impl.Level.Providers V n m)
      (hierarchyProviderPlan (n := n) (m := m) B r ε qRound qRepair).value
      (hierarchyProviders B r ε qRound qRepair) := by
  simp only [hierarchyProviderPlan, Charged.thenDo_value, Charged.pay_value,
    hierarchyCountsPlan_value]
  rfl

/-- A single charged schedule preparation and closure record suffice
for the complete level's provider factory. -/
-- Sketch: Apply the common two-log schedule work theorem.
theorem hierarchyProviderPlan_cost (B r : ℕ) (ε qRound qRepair : V) :
    (hierarchyProviderPlan (n := n) (m := m) B r ε qRound qRepair).cost ≤
      437 + 34 * logCount B + 12 * Nat.clog 2 (r + 8) := by
  have h := hierarchyCountsPlan_work B r
  simp only [hierarchyProviderPlan, Charged.thenDo_cost, Charged.pay_cost]
  omega

end BlockFlow.Impl.Fair
