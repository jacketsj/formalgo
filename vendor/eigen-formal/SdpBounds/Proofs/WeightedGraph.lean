import SdpBounds.Proofs.Internal.EmbeddingSDP
import SdpBounds.Proofs.Internal.RotationSystem

/-!
# Weighted graph objects used by the finite-dimensional dual
-/

open scoped BigOperators

namespace SdpBounds
namespace Multigraph

variable (G : Multigraph)

abbrev EdgeWeight := G.Edge → ℝ

def Incident (v : G.Vertex) (e : G.Edge) : Prop :=
  G.source e = v ∨ G.target e = v

instance (v : G.Vertex) (e : G.Edge) : Decidable (G.Incident v e) := by
  unfold Incident
  infer_instance

def weightedDegree (a : G.EdgeWeight) (v : G.Vertex) : ℝ :=
  ∑ e with G.Incident v e, a e

/-- The fractional-matching polytope `W(G)`. -/
def IsFractionalMatching (a : G.EdgeWeight) : Prop :=
  (∀ e, 0 ≤ a e) ∧ (∀ v, G.weightedDegree a v ≤ 1)

noncomputable def weightedEnergy {E : Type*} [NormedAddCommGroup E]
    (a : G.EdgeWeight)
    (f : G.Vertex → E) : ℝ :=
  ∑ e, a e * normSq (f (G.source e) - f (G.target e))

theorem incident_source (e : G.Edge) : G.Incident (G.source e) e :=
  Or.inl rfl

theorem incident_target (e : G.Edge) : G.Incident (G.target e) e :=
  Or.inr rfl

theorem edgeWeight_le_one {a : G.EdgeWeight}
    (ha : G.IsFractionalMatching a) (e : G.Edge) :
    a e ≤ 1 := by
  calc
    a e ≤ G.weightedDegree a (G.source e) := by
      rw [weightedDegree]
      exact Finset.single_le_sum
        (fun i _ => ha.1 i) (Finset.mem_filter.mpr
          ⟨Finset.mem_univ e, G.incident_source e⟩)
    _ ≤ 1 := ha.2 _

theorem incidentVertices_eq (e : G.Edge) :
    (Finset.univ.filter fun v => G.Incident v e) =
      {G.source e, G.target e} := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, Incident]
  aesop

theorem sum_weightedDegree (a : G.EdgeWeight) :
    (∑ v, G.weightedDegree a v) = 2 * ∑ e, a e := by
  simp only [weightedDegree, Finset.sum_filter]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.sum_filter, G.incidentVertices_eq e]
  simp [G.loopless e]

theorem sum_edgeWeight_le_card_div_two {a : G.EdgeWeight}
    (ha : G.IsFractionalMatching a) :
    (∑ e, a e) ≤ Fintype.card G.Vertex / 2 := by
  have hsum :
      (∑ v, G.weightedDegree a v) ≤
        ∑ _v : G.Vertex, (1 : ℝ) :=
    Finset.sum_le_sum fun v _ => ha.2 v
  rw [G.sum_weightedDegree] at hsum
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at hsum
  linarith

/-- Weak duality for the finite covering LP. -/
theorem weightedEnergy_le_potentialCost
    {E : Type*} [NormedAddCommGroup E]
    (a : G.EdgeWeight) (ha : G.IsFractionalMatching a)
    (f : G.Vertex → E) (y : G.Potential)
    (hy : ∀ v, 0 ≤ y v)
    (hedge : ∀ e, normSq (f (G.source e) - f (G.target e)) ≤
      y (G.source e) + y (G.target e)) :
    G.weightedEnergy a f ≤ G.potentialCost y := by
  calc
    G.weightedEnergy a f
        ≤ ∑ e, a e * (y (G.source e) + y (G.target e)) := by
          unfold weightedEnergy
          exact Finset.sum_le_sum fun e _ =>
            mul_le_mul_of_nonneg_left (hedge e) (ha.1 e)
    _ = ∑ v, G.weightedDegree a v * y v := by
      unfold weightedDegree
      symm
      calc
        (∑ v, (∑ e with G.Incident v e, a e) * y v) =
            ∑ v, ∑ e with G.Incident v e, a e * y v := by
              apply Finset.sum_congr rfl
              intro v _
              rw [Finset.sum_mul]
        _ = ∑ e, ∑ v with G.Incident v e, a e * y v := by
              simp_rw [Finset.sum_filter]
              rw [Finset.sum_comm]
        _ = ∑ e, a e * (y (G.source e) + y (G.target e)) := by
          apply Finset.sum_congr rfl
          intro e _
          rw [G.incidentVertices_eq e]
          rw [Finset.sum_insert (by simpa using G.loopless e),
            Finset.sum_singleton]
          ring
    _ ≤ ∑ v, 1 * y v := by
      exact Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_right (ha.2 v) (hy v)
    _ = G.potentialCost y := by
      simp only [one_mul, potentialCost]

end Multigraph
end SdpBounds
