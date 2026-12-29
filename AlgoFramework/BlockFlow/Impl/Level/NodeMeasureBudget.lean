import BlockFlow.Impl.Level.NodeMeasure

/-!
# Sparse structural allowance for one measured node

The two public fair-call schedules, measured matching and round replay
are bounded at the actual compact dimensions. The coefficient is
uniform over all scalar and tape answers.
-/

namespace BlockFlow.Impl.Level

open Engine BlockFlow.Gen BlockFlow.Gen.IncidentPack BlockFlow.Impl.PackedGraph
open BlockFlow.Impl.Fair BlockFlow.Impl.CMGGame BlockFlow.Approx.Level

/-- The measured full node's fee per compact vertex/edge record. -/
def nodeStructuralUnit (B r T : ℕ) : ℕ :=
  160 + 512 * logCount B + 4 * fairStructuralUnit B r + 2 * (T + 1) +
    T * (144 + 48 * T + 4 * fairStructuralUnit B r + 3072 * logCount B ^ 2)

/-- Polynomial envelope for the measured node coefficient. -/
def nodeStructuralPolynomial (B r : ℕ) : ℕ :=
  160 + 512 * logCount B + 4 * fairStructuralPolynomial B r + 2 * (roundBound B r + 1) +
    roundBound B r * (144 + 48 * roundBound B r + 4 * fairStructuralPolynomial B r +
      3072 * logCount B ^ 2)

-- Sketch: The polynomial envelope enlarges the actual public fair
-- fee and number of rounds, and all coefficients are nonnegative.
theorem nodeStructuralUnit_le_poly (B r T : ℕ) (hT : T ≤ roundBound B r) :
    nodeStructuralUnit B r T ≤ nodeStructuralPolynomial B r := by
  unfold nodeStructuralUnit nodeStructuralPolynomial
  have hf := fairStructuralUnit_le_poly B r
  gcongr

-- Sketch: Collect the compact scan terms, shared provider preparation,
-- bounded tape visits, optional repair, and T measured game rounds.
theorem nodeStructuralBudget_le (B r k l T : ℕ) (hk : k ≤ B) (hl : l ≤ B) :
    128 * logCount B * auxSize k l + 1 + zeroBill k l + tapeBill k l T +
      BlockFlow.Impl.Repair.splitStructuralBudget k l T
        (fairStructuralUnit B r * auxSize k l) (fairStructuralUnit B r * auxSize k l) ≤
      nodeStructuralUnit B r T * (k + l + 1) := by
  let w := k + l + 1
  let J := logCount B
  let F := fairStructuralUnit B r
  have haux : auxSize k l ≤ 4 * w := by unfold auxSize w; omega
  have hf : F * auxSize k l ≤ 4 * F * w := calc
    _ ≤ F * (4 * w) := Nat.mul_le_mul_left _ haux
    _ = _ := by ring
  have hplan : 128 * J * auxSize k l + 1 ≤ 512 * J * w + 1 := by
    apply Nat.add_le_add_right
    calc
      _ ≤ (128 * J) * (4 * w) := Nat.mul_le_mul_left _ haux
      _ = _ := by ring
  have hm := CMGPrep.matchingBudget_le B k l hk hl
  change CMGPrep.matchingBudget k l ≤ 3072 * J ^ 2 * w at hm
  have hb : balanceBill k ≤ 16 * w := by
    unfold balanceBill w
    omega
  have hr : balanceBill k + roundStructuralBudget k l T (F * auxSize k l) ≤
      (144 + 48 * T + 4 * F + 3072 * J ^ 2) * w := by
    unfold roundStructuralBudget roundLocalBudget
    change balanceBill k + (128 * w + 48 * T * w + F * auxSize k l +
      CMGPrep.matchingBudget k l) ≤ _
    calc
      _ ≤ 16 * w + (128 * w + 48 * T * w + 4 * F * w + 3072 * J ^ 2 * w) :=
        Nat.add_le_add hb (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) hf) hm)
      _ = _ := by ring
  unfold BlockFlow.Impl.Repair.splitStructuralBudget BlockFlow.Impl.Repair.prepareBill
    BlockFlow.Impl.Repair.repairBill runStructuralBudget zeroBill tapeBill nodeStructuralUnit
  change 128 * J * auxSize k l + 1 + 32 * w + 2 * (T + 1) * w +
    (32 * w + (4 + T * (balanceBill k + roundStructuralBudget k l T (F * auxSize k l))) +
      balanceBill k + 32 * w + F * auxSize k l) ≤
    (160 + 512 * J + 4 * F + 2 * (T + 1) +
      T * (144 + 48 * T + 4 * F + 3072 * J ^ 2)) * w
  calc
    _ ≤ (512 * J * w + 1) + 32 * w + 2 * (T + 1) * w +
        (32 * w + (4 + T * ((144 + 48 * T + 4 * F + 3072 * J ^ 2) * w)) +
          16 * w + 32 * w + 4 * F * w) := by
      gcongr
    _ = (112 + 512 * J + 4 * F + 2 * (T + 1) +
      T * (144 + 48 * T + 4 * F + 3072 * J ^ 2)) * w + 5 := by ring
    _ ≤ _ := by
      have hw : 5 ≤ 48 * w := by unfold w; omega
      calc
        _ ≤ (112 + 512 * J + 4 * F + 2 * (T + 1) +
          T * (144 + 48 * T + 4 * F + 3072 * J ^ 2)) * w + 48 * w :=
            Nat.add_le_add_left hw _
        _ = _ := by ring

variable {V : Type} [Inhabited V] {n m k l a L : ℕ}
variable {G : Digraph n m} {A : Finset (Fin n)} {p : IncidentPack G A k l}
variable {d : Data V n m a k l} {P : Fin n → ℕ} {c : Fin m → V}
variable {cuts : List (Finset (Fin n))}

-- Sketch: The packed representation bounds both measured
-- fair provider fees and their shared data setup.
theorem packedNodeMeasured_work (h : Rep p d P c cuts L)
    (B r : ℕ) (hk : k ≤ B) (hl : l ≤ B) (hL : L ≤ levelCountBound B)
    (φ ε qRound qRepair : V) (T : ℕ) :
    (packedNodeMeasured (publicCounts B r) φ ε qRound qRepair T d).Ensures
      (fun out => out.cost ≤ nodeStructuralUnit B r T * (k + l + 1)) := by
  let plan := measuredPackedProvidersPlan d (publicCounts B r) ε qRound qRepair
  obtain ⟨hg, hr⟩ := measuredPackedProvidersPlan_work h B r hk hl hL ε qRound qRepair
  have hp := measuredPackedProvidersPlan_cost h B hL (publicCounts B r) ε qRound qRepair
  let F := fairStructuralUnit B r * auxSize k l
  refine (nodeCoreMeasured_work d.geometry.graph d.geometry.cap d.geometry.labels
    (fun w => decide (w.val < a)) φ ε T plan F F hg hr).weaken fun _ hout => hout.trans ?_
  exact (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hp _) _) _).trans
    (nodeStructuralBudget_le B r k l T hk hl)

end BlockFlow.Impl.Level
