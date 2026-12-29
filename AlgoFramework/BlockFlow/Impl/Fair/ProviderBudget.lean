import BlockFlow.Impl.Fair.PairBudget
import BlockFlow.Impl.Level.NodePolylog

/-!
# Uniform structural fee of the actual packed measured fair providers

Under the packed family representation, the actual auxiliary row
count and both membership volumes obey the overlap envelope. Both
callbacks use the common public iteration/response counts. Their
measured setup is shared and their per-call structural allowance
is independent of the changing auxiliary capacities and all replies.
-/

namespace BlockFlow.Impl.Fair

open Engine Engine.Library BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.CutCoords
open BlockFlow.Gen.IncidentPack BlockFlow.Gen.BinaryRounding
open BlockFlow.Impl.PackedGraph BlockFlow.Approx.Level

/-- Explicit polynomial expression in the public size logarithm and
risk exponent, obtained by substituting the response-count bound. -/
def fairStructuralPolynomial (B r : ℕ) : ℕ :=
  4096 * logCount B * (729 * (r + 8) * logCount B + 2 * logCount B +
    BlockFlow.Impl.Level.responsePolynomial B r + 1)

-- Sketch: Substitute the already established call and response
-- polynomial estimates into the measured fair coefficient.
theorem fairStructuralUnit_le_poly (B r : ℕ) :
    fairStructuralUnit B r ≤ fairStructuralPolynomial B r := by
  unfold fairStructuralUnit fairStructuralPolynomial
  have h1 := fairCallsBound_monomial B r
  have h2 : fairResponsesBound B r ≤ BlockFlow.Impl.Level.responsePolynomial B r :=
    fairResponsesBound_polylog B r
  gcongr

variable {V : Type} [Inhabited V] {n m k l a L : ℕ}
variable {G : Digraph n m} {A : Finset (Fin n)}
variable {p : IncidentPack G A k l} {d : Data V n m a k l}
variable {P : Fin n → ℕ} {c : Fin m → V} {cuts : List (Finset (Fin n))}

/-- Uniform sparse auxiliary dimensions including terminals. -/
def auxSize (k l : ℕ) : ℕ := k + 3 + (l + (k + (k + k))) + 1

-- Sketch: The actual stored packed rows satisfy their overlap and
-- nonempty predicates, including on a failed randomized parent path.
-- Their row count and vertex/edge memberships therefore satisfy
-- the measured fair provider's public linear-size premises.
theorem packedCountsFairMeasured_work (h : Rep p d P c cuts L)
    (B r : ℕ) (hk : k ≤ B) (hl : l ≤ B) (hL : L ≤ levelCountBound B)
    (ε q : V) (cap : Fin (l + (k + (k + k))) → V) :
    (countsFairMeasured (packedAuxPlan d).value (packedRowData d) (publicCounts B r) ε q cap).Ensures
      (fun out => out.cost ≤ fairStructuralUnit B r * auxSize k l) := by
  let J := logCount B
  let N := k + 3
  let M := l + (k + (k + k))
  have hj : 1 ≤ J := logCount_pos B
  have hR : L + 1 ≤ 5 * J := by unfold levelCountBound at hL; omega
  have hd := packedRowData_rep h
  have hc := h.family.overlap.length_le h.family.nonempty
  rw [d.cuts_length] at hc
  have hr : d.rowCount ≤ 5 * J * N := hc.trans (Nat.mul_le_mul_right N hR)
  have hv : (packedRowData d).vertexSize ≤ 5 * J * N :=
    (hd.vertexSize_le h.family.overlap).trans (Nat.mul_le_mul_right N hR)
  have he : (packedRowData d).edgeSize ≤ 10 * J * M :=
    (hd.edgeSize_le h.family.overlap).trans (Nat.mul_le_mul_right M (by omega : 2 * (L + 1) ≤ 10 * J))
  have hlogN := auxVertexLog_le B N (by unfold N; omega)
  have hlogM := correctionDepth_le B hk hl
  have hbudget := countsFairStructuralBudget_linear B r N M d.rowCount
    (packedRowData d).vertexSize (packedRowData d).edgeSize hlogN hlogM hr hv he
  exact (countsFairMeasured_work (packedAuxPlan d).value (packedRowData d)
    (publicCounts B r) ε q cap).weaken (fun _ hz => hz.trans hbudget)

-- Sketch: The measured providers share the same actual charged
-- data preparation as the previously verified packed provider plan.
-- Substitute that linear setup bound.
theorem measuredPackedProvidersPlan_cost (h : Rep p d P c cuts L) (B : ℕ)
    (hL : L ≤ levelCountBound B) (counts : FairCounts) (ε qRound qRepair : V) :
    (measuredPackedProvidersPlan d counts ε qRound qRepair).cost ≤
      128 * logCount B * auxSize k l + 1 := by
  have hc := packedProviderDataPlan_sparse_cost h B hL
  exact Nat.add_le_add_right hc _

-- Sketch: Substitute the represented shared data-plan value in
-- each measured provider, then apply the sparse measured fee at
-- the same actual local dimensions and counts.
theorem measuredPackedProvidersPlan_work (h : Rep p d P c cuts L) (B r : ℕ)
    (hk : k ≤ B) (hl : l ≤ B) (hL : L ≤ levelCountBound B) (ε qRound qRepair : V) :
    let plan := measuredPackedProvidersPlan d (publicCounts B r) ε qRound qRepair
    (∀ caps, (plan.value.1 caps).Ensures
      (fun out => out.cost ≤ fairStructuralUnit B r * auxSize k l)) ∧
    (∀ caps, (plan.value.2 caps).Ensures
      (fun out => out.cost ≤ fairStructuralUnit B r * auxSize k l)) := by
  simp only [measuredPackedProvidersPlan, Charged.thenDo_value, Charged.pay_value,
    packedProviderDataPlan_value]
  exact ⟨packedCountsFairMeasured_work h B r hk hl hL ε qRound,
    packedCountsFairMeasured_work h B r hk hl hL ε qRepair⟩

end BlockFlow.Impl.Fair
