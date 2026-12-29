import SdpBounds.Proofs.WeightedGraph
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Sion

/-!
# Compact finite-dimensional minimax for the centered Gram SDP
-/

open scoped BigOperators MatrixOrder

namespace SdpBounds
namespace FiniteMinimax

open Multigraph
open Matrix

variable (G : Multigraph)

abbrev GramMatrix := Matrix G.Vertex G.Vertex ℝ

def IsCentered (X : GramMatrix G) : Prop :=
  ∀ i, ∑ j, X i j = 0

def gramTrace (X : GramMatrix G) : ℝ := ∑ i, X i i

/-- The compact Gram feasible set.  The final coordinate bound is redundant
for positive semidefinite trace-one matrices, but makes compactness completely
transparent and does not alter any Gram matrix used in the proof. -/
def GramSet (ξ : ℝ) : Set (GramMatrix G) :=
  {X | X.PosSemidef ∧ IsCentered G X ∧ gramTrace G X = 1 ∧
    (∀ i, X i i ≤ ξ / Fintype.card G.Vertex) ∧
    (∀ i j, |X i j| ≤ 1)}

def edgeForm (X : GramMatrix G) (e : G.Edge) : ℝ :=
  X (G.source e) (G.source e) +
    X (G.target e) (G.target e) -
    2 * X (G.source e) (G.target e)

def payoff (X : GramMatrix G) (a : G.EdgeWeight) : ℝ :=
  ∑ e, a e * edgeForm G X e

theorem continuous_payoff_left (a : G.EdgeWeight) :
    Continuous fun X : GramMatrix G => payoff G X a := by
  unfold payoff edgeForm
  fun_prop

theorem continuous_payoff_right (X : GramMatrix G) :
    Continuous fun a : G.EdgeWeight => payoff G X a := by
  unfold payoff
  fun_prop

def payoffLeftLinear (a : G.EdgeWeight) : GramMatrix G →ₗ[ℝ] ℝ where
  toFun X := payoff G X a
  map_add' X Y := by
    simp only [payoff, edgeForm, Matrix.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    ring
  map_smul' c X := by
    simp only [payoff, edgeForm, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring

def payoffRightLinear (X : GramMatrix G) : G.EdgeWeight →ₗ[ℝ] ℝ where
  toFun a := payoff G X a
  map_add' a b := by
    simp only [payoff, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    ring
  map_smul' c a := by
    simp only [payoff, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring

theorem isClosed_posSemidef :
    IsClosed {X : GramMatrix G | X.PosSemidef} := by
  let H : Set (GramMatrix G) :=
    {X | ∀ i j, X i j = X j i}
  let Q : Set (GramMatrix G) :=
    {X | ∀ x : G.Vertex →₀ ℝ,
      0 ≤ x.sum fun i xi => x.sum fun j xj => xi * X i j * xj}
  have hH : IsClosed H := by
    dsimp only [H]
    simp only [Set.setOf_forall]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro j
    exact isClosed_eq (by fun_prop) (by fun_prop)
  have hQ : IsClosed Q := by
    dsimp only [Q]
    simp only [Set.setOf_forall]
    apply isClosed_iInter
    intro x
    apply isClosed_le continuous_const
    simpa only [Finsupp.sum] using
      (continuous_finsetSum x.support fun i _ =>
        continuous_finsetSum x.support fun j _ => by fun_prop)
  have heq : {X : GramMatrix G | X.PosSemidef} = H ∩ Q := by
    ext X
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
    constructor
    · intro h
      refine ⟨fun i j => ?_, h.2⟩
      simpa using (h.1.apply i j).symm
    · rintro ⟨hsymm, hquad⟩
      refine ⟨?_, hquad⟩
      ext i j
      simpa using hsymm j i
  rw [heq]
  exact hH.inter hQ

theorem isClosed_GramSet (ξ : ℝ) : IsClosed (GramSet G ξ) := by
  have hc : IsClosed {X : GramMatrix G | IsCentered G X} := by
    simp only [IsCentered, Set.setOf_forall]
    apply isClosed_iInter
    intro i
    exact isClosed_eq (by fun_prop) continuous_const
  have ht : IsClosed {X : GramMatrix G | gramTrace G X = 1} :=
    isClosed_eq (by unfold gramTrace; fun_prop) continuous_const
  have hd :
      IsClosed {X : GramMatrix G |
        ∀ i, X i i ≤ ξ / Fintype.card G.Vertex} := by
    simp only [Set.setOf_forall]
    apply isClosed_iInter
    intro i
    exact isClosed_le (by fun_prop) continuous_const
  have hb :
      IsClosed {X : GramMatrix G | ∀ i j, |X i j| ≤ 1} := by
    simp only [Set.setOf_forall]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro j
    exact isClosed_le (by fun_prop) continuous_const
  simpa only [GramSet, Set.setOf_and] using
    (isClosed_posSemidef G).inter (hc.inter (ht.inter (hd.inter hb)))

theorem isCompact_GramSet (ξ : ℝ) : IsCompact (GramSet G ξ) := by
  have hbox :
      IsCompact {X : GramMatrix G | ∀ i j, X i j ∈ Set.Icc (-1 : ℝ) 1} :=
    isCompact_pi_infinite fun _ =>
      isCompact_pi_infinite fun _ => isCompact_Icc
  apply hbox.of_isClosed_subset (isClosed_GramSet G ξ)
  intro X hX i j
  exact (abs_le.mp (hX.2.2.2.2 i j))

theorem convex_GramSet (ξ : ℝ) : Convex ℝ (GramSet G ξ) := by
  intro X hX Y hY a b ha hb hab
  refine ⟨hX.1.smul ha |>.add (hY.1.smul hb), ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [IsCentered, Matrix.smul_apply, Matrix.add_apply,
      Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [hX.2.1 i, hY.2.1 i]
    simp
  · unfold gramTrace
    simp only [Matrix.smul_apply, Matrix.add_apply,
      Finset.sum_add_distrib, ← Finset.smul_sum]
    change a * gramTrace G X + b * gramTrace G Y = 1
    rw [hX.2.2.1, hY.2.2.1]
    simpa [smul_eq_mul] using hab
  · intro i
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    calc
      a * X i i + b * Y i i
          ≤ a * (ξ / Fintype.card G.Vertex) +
              b * (ξ / Fintype.card G.Vertex) :=
        add_le_add (mul_le_mul_of_nonneg_left (hX.2.2.2.1 i) ha)
          (mul_le_mul_of_nonneg_left (hY.2.2.2.1 i) hb)
      _ = ξ / Fintype.card G.Vertex := by
        rw [← add_mul, hab, one_mul]
  · intro i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    calc
      |a * X i j + b * Y i j|
          ≤ |a * X i j| + |b * Y i j| := abs_add_le ..
      _ = a * |X i j| + b * |Y i j| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hX.2.2.2.2 i j) ha)
          (mul_le_mul_of_nonneg_left (hY.2.2.2.2 i j) hb)
      _ = 1 := by simpa using hab

/-- Increasing the pointwise center parameter only relaxes the Gram set. -/
theorem GramSet_mono {ξ η : ℝ} (hξη : ξ ≤ η)
    (hn : 1 ≤ Fintype.card G.Vertex) :
    GramSet G ξ ⊆ GramSet G η := by
  intro X hX
  refine ⟨hX.1, hX.2.1, hX.2.2.1, ?_, hX.2.2.2.2⟩
  intro v
  exact (hX.2.2.2.1 v).trans
    (div_le_div_of_nonneg_right hξη (by
      positivity : (0 : ℝ) ≤ Fintype.card G.Vertex))

theorem isClosed_fractionalMatching :
    IsClosed {a : G.EdgeWeight | G.IsFractionalMatching a} := by
  have hn : IsClosed {a : G.EdgeWeight | ∀ e, 0 ≤ a e} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun e => isClosed_le continuous_const (by fun_prop)
  have hd :
      IsClosed {a : G.EdgeWeight | ∀ v, G.weightedDegree a v ≤ 1} := by
    simp only [Set.setOf_forall]
    apply isClosed_iInter
    intro v
    exact isClosed_le (by unfold Multigraph.weightedDegree; fun_prop)
      continuous_const
  exact hn.inter hd

theorem isBounded_fractionalMatching :
    Bornology.IsBounded {a : G.EdgeWeight | G.IsFractionalMatching a} := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨1, ?_⟩
  intro a ha
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro e
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨(by linarith [ha.1 e]), G.edgeWeight_le_one ha e⟩

theorem isCompact_fractionalMatching :
    IsCompact {a : G.EdgeWeight | G.IsFractionalMatching a} :=
  Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_fractionalMatching G, isBounded_fractionalMatching G⟩

theorem convex_fractionalMatching :
    Convex ℝ {a : G.EdgeWeight | G.IsFractionalMatching a} := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 e)) (mul_nonneg hb (hy.1 e))
  · intro v
    unfold Multigraph.weightedDegree
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    calc
      a * (∑ e with G.Incident v e, x e) +
          b * (∑ e with G.Incident v e, y e)
          ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.2 v) ha)
          (mul_le_mul_of_nonneg_left (hy.2 v) hb)
      _ = 1 := by simpa using hab

theorem fractionalMatching_nonempty :
    ({a : G.EdgeWeight | G.IsFractionalMatching a} : Set _).Nonempty := by
  refine ⟨0, ?_⟩
  constructor <;> simp [Multigraph.weightedDegree]

/-- A saddle point for the compact Gram/fractional-matching payoff.  This is
the attained form of the finite-dimensional minimax theorem. -/
theorem exists_gram_saddle
    (ξ : ℝ) (hKne : (GramSet G ξ).Nonempty) :
    ∃ X ∈ GramSet G ξ, ∃ a,
      G.IsFractionalMatching a ∧
      ∀ Y ∈ GramSet G ξ, ∀ b,
        G.IsFractionalMatching b →
        payoff G X b ≤ payoff G Y a := by
  obtain ⟨X, hX, a, ha, hsaddle⟩ :=
    Sion.exists_isSaddlePointOn
      hKne (convex_GramSet G ξ) (isCompact_GramSet G ξ)
      (fun y _hy =>
        (continuous_payoff_left G y).lowerSemicontinuous.lowerSemicontinuousOn _)
      (fun y _hy =>
        ((payoffLeftLinear G y).convexOn (convex_GramSet G ξ)).quasiconvexOn)
      (convex_fractionalMatching G) (fractionalMatching_nonempty G)
      (isCompact_fractionalMatching G)
      (fun x _hx =>
        (continuous_payoff_right G x).upperSemicontinuous.upperSemicontinuousOn _)
      (fun x _hx =>
        ((payoffRightLinear G x).concaveOn
          (convex_fractionalMatching G)).quasiconcaveOn)
  exact ⟨X, hX, a, ha, hsaddle⟩

/-- Sion minimax in the exact direction needed by the graph proof. -/
theorem exists_uniform_gram
    (ξ B : ℝ)
    (hpointwise :
      ∀ a, G.IsFractionalMatching a →
        ∃ X ∈ GramSet G ξ, payoff G X a ≤ B) :
    ∃ X ∈ GramSet G ξ,
      ∀ a, G.IsFractionalMatching a → payoff G X a ≤ B := by
  have hKne : (GramSet G ξ).Nonempty := by
    obtain ⟨a₀, ha₀⟩ := fractionalMatching_nonempty G
    obtain ⟨X, hX, _⟩ := hpointwise a₀ ha₀
    exact ⟨X, hX⟩
  obtain ⟨X, hX, a, ha, hsaddle⟩ :=
    Sion.exists_isSaddlePointOn
      hKne (convex_GramSet G ξ) (isCompact_GramSet G ξ)
      (fun y _hy =>
        (continuous_payoff_left G y).lowerSemicontinuous.lowerSemicontinuousOn _)
      (fun y _hy =>
        ((payoffLeftLinear G y).convexOn (convex_GramSet G ξ)).quasiconvexOn)
      (convex_fractionalMatching G) (fractionalMatching_nonempty G)
      (isCompact_fractionalMatching G)
      (fun x _hx =>
        (continuous_payoff_right G x).upperSemicontinuous.upperSemicontinuousOn _)
      (fun x _hx =>
        ((payoffRightLinear G x).concaveOn
          (convex_fractionalMatching G)).quasiconcaveOn)
  refine ⟨X, hX, fun a' ha' => ?_⟩
  obtain ⟨Y, hY, hYB⟩ := hpointwise a ha
  exact (hsaddle Y hY a' ha').trans hYB

end FiniteMinimax
end SdpBounds
