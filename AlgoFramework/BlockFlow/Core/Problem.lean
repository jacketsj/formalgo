import BlockFlow.Core.Graph
import BlockFlow.Core.Scale

/-!
# Block-convex flow instances (paper §1, Eq. (1))

Edges are partitioned into groups `Fin J` by `group`. Each edge has a
coefficient `coeff e > 0`. Groups are partitioned into blocks `Fin K` by
`block`. Each block `B` has a cost `cost B : (Fin J → ℝ) → ℝ` that may
read only the coordinates of groups in `B` (`cost_local`). This avoids
dependent subtypes. The load of group `j` is
`z_j(f) = Σ_{e ∈ S_j} a_e (f_e − ℓ_e)`.

Curvature (paper Eq. (2)) is **not** part of an instance. It is the
separate hypothesis `CurvatureBound` (module G3), so a module that needs
only convexity does not have to carry it.

Frozen (manager-written). Lemma proofs are task `C0`.
-/

namespace BlockFlow

open Finset

/-- The nonnegative orthant of `Fin J → ℝ`. -/
def Nonneg (J : ℕ) : Set (Fin J → ℝ) := {x | ∀ j, 0 ≤ x j}

/-- A block-convex flow instance (paper Eq. (1)). -/
structure BlockInstance where
  n : ℕ
  m : ℕ
  J : ℕ
  K : ℕ
  G : Digraph n m
  lower : Fin m → ℝ
  upper : Fin m → ℝ
  demand : Fin n → ℝ
  group : Fin m → Fin J
  coeff : Fin m → ℝ
  block : Fin J → Fin K
  cost : Fin K → (Fin J → ℝ) → ℝ
  lower_lt_upper : ∀ e, lower e < upper e
  coeff_pos : ∀ e, 0 < coeff e
  group_nonempty : ∀ j, ∃ e, group e = j
  cost_local : ∀ B x y, (∀ j, block j = B → x j = y j) → cost B x = cost B y
  cost_nonneg : ∀ B x, x ∈ Nonneg J → 0 ≤ cost B x
  cost_convex : ∀ B, ConvexOn ℝ (Nonneg J) (cost B)
  cost_continuous : ∀ B, ContinuousOn (cost B) (Nonneg J)

namespace BlockInstance

variable (I : BlockInstance)

/-- Group loads `z_j(f) = Σ_{e : group e = j} a_e (f_e − ℓ_e)`. -/
def load (f : Fin I.m → ℝ) (j : Fin I.J) : ℝ :=
  ∑ e with I.group e = j, I.coeff e * (f e - I.lower e)

/-- Total cost of load vector `z`: `C(z) = Σ_B C_B(z_B)`. -/
def totalCost (z : Fin I.J → ℝ) : ℝ := ∑ B, I.cost B z

/-- The objective `C(z(f))` of a flow. -/
def objective (f : Fin I.m → ℝ) : ℝ := I.totalCost (I.load f)

/-- Feasibility: bounds and exact net demands (`∂ᵀ f = b`). -/
def Feasible (f : Fin I.m → ℝ) : Prop :=
  (∀ e, I.lower e ≤ f e ∧ f e ≤ I.upper e) ∧ ∀ v, I.G.inflow f v = I.demand v

/-- Strict feasibility, as required of the supplied starting flow. -/
def StrictlyFeasible (f : Fin I.m → ℝ) : Prop :=
  (∀ e, I.lower e < f e ∧ f e < I.upper e) ∧ ∀ v, I.G.inflow f v = I.demand v

/-- The optimum value `OPT`. -/
noncomputable def OPT : ℝ := sInf (I.objective '' {f | I.Feasible f})

/-- Maximum number of groups in one block (the paper's `k`). -/
def arity : ℕ := Finset.sup Finset.univ fun B : Fin I.K => (univ.filter fun j => I.block j = B).card

/-- Edge-wise terms of the scale: `u_e`, `a_e`, `1/a_e`, `1/(f0_e − ℓ_e)`, `1/(u_e − f0_e)`
(after shifting lower bounds, so `u_e` means `u_e − ℓ_e`). -/
noncomputable def edgeScale (f0 : Fin I.m → ℝ) (e : Fin I.m) : ℝ :=
  max (max (I.upper e - I.lower e) (max (I.coeff e) (I.coeff e)⁻¹))
    (max (f0 e - I.lower e)⁻¹ (I.upper e - f0 e)⁻¹)

/-- The scale `R` of paper §1: maximum of `m`, `L`, `1/ε`, `1/δ`, the starting cost and
all edge terms. Here `m` means `|V| + |E|` as in the paper. -/
noncomputable def R (f0 : Fin I.m → ℝ) (L ε δ : ℝ) : ℝ :=
  max (max (max (I.n + I.m : ℝ) L) (max ε⁻¹ δ⁻¹))
    (max (I.objective f0) (∑ e, I.edgeScale f0 e))

/-! ## Basic facts (task C0) -/

theorem load_add_const (f : Fin I.m → ℝ) (j : Fin I.J) :
    I.load f j = (∑ e with I.group e = j, I.coeff e * f e) -
      ∑ e with I.group e = j, I.coeff e * I.lower e := by
  unfold BlockInstance.load
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem load_nonneg {f : Fin I.m → ℝ} (hf : ∀ e, I.lower e ≤ f e) (j : Fin I.J) :
    0 ≤ I.load f j := by
  unfold BlockInstance.load
  apply Finset.sum_nonneg
  intro e _
  exact mul_nonneg (le_of_lt (I.coeff_pos e)) (sub_nonneg.mpr (hf e))

theorem objective_nonneg {f : Fin I.m → ℝ} (hf : ∀ e, I.lower e ≤ f e) :
    0 ≤ I.objective f := by
  unfold BlockInstance.objective BlockInstance.totalCost
  apply Finset.sum_nonneg
  intro B _
  exact I.cost_nonneg B (I.load f) (fun j => I.load_nonneg hf j)

/-- The feasible set is compact, so a feasible instance attains `OPT`. -/
theorem exists_optimal (hfeas : ∃ f, I.Feasible f) :
    ∃ f, I.Feasible f ∧ I.objective f = I.OPT := by
  set S : Set (Fin I.m → ℝ) := {f | I.Feasible f} with hSdef
  have hSne : S.Nonempty := by
    rcases hfeas with ⟨f, hf⟩
    exact ⟨f, hf⟩
  have hcont_inflow : ∀ v : Fin I.n,
      Continuous (fun f : Fin I.m → ℝ => I.G.inflow f v) := by
    intro v
    unfold Digraph.inflow
    apply continuous_finsetSum
    intro e _
    refine Continuous.sub ?_ ?_
    · by_cases h : I.G.head e = v
      · simp [h, continuous_apply e]
      · simp [h, continuous_const]
    · by_cases h : I.G.tail e = v
      · simp [h, continuous_apply e]
      · simp [h, continuous_const]
  have hbox_closed : IsClosed (Set.univ.pi fun e : Fin I.m =>
      Set.Icc (I.lower e) (I.upper e)) :=
    isClosed_set_pi (fun e _ => isClosed_Icc)
  have hbox_compact : IsCompact (Set.univ.pi fun e : Fin I.m =>
      Set.Icc (I.lower e) (I.upper e)) :=
    isCompact_univ_pi (fun e => isCompact_Icc)
  have hCclosed : IsClosed {f : Fin I.m → ℝ | ∀ v, I.G.inflow f v = I.demand v} := by
    have hEq : {f : Fin I.m → ℝ | ∀ v, I.G.inflow f v = I.demand v}
        = ⋂ v, {f : Fin I.m → ℝ | I.G.inflow f v = I.demand v} := by
      ext f; simp
    rw [hEq]
    exact isClosed_iInter fun v => isClosed_eq (hcont_inflow v) continuous_const
  have hSeq : S = (Set.univ.pi fun e : Fin I.m => Set.Icc (I.lower e) (I.upper e)) ∩
      {f : Fin I.m → ℝ | ∀ v, I.G.inflow f v = I.demand v} := by
    ext f
    constructor
    · intro hf
      exact ⟨fun e _ => ⟨(hf.1 e).1, (hf.1 e).2⟩, hf.2⟩
    · intro hf
      exact ⟨fun e => ⟨(hf.1 e (Set.mem_univ e)).1, (hf.1 e (Set.mem_univ e)).2⟩, hf.2⟩
  have hScompact : IsCompact S := by
    rw [hSeq]
    exact hbox_compact.inter_right hCclosed
  have hcont_load : Continuous (fun f : Fin I.m → ℝ => I.load f) := by
    apply continuous_pi
    intro j
    unfold BlockInstance.load
    apply continuous_finsetSum
    intro e _
    exact continuous_const.mul ((continuous_apply e).sub continuous_const)
  have hobj_cont : ContinuousOn I.objective S := by
    have hfun : I.objective = fun f : Fin I.m → ℝ => ∑ B, I.cost B (I.load f) := by
      funext f; rfl
    rw [hfun]
    apply continuousOn_finsetSum
    intro B _
    have hmaps : Set.MapsTo (fun f : Fin I.m → ℝ => I.load f) S (Nonneg I.J) := by
      intro f hf
      show ∀ j, 0 ≤ I.load f j
      exact fun j => I.load_nonneg (fun e => (hf.1 e).1) j
    exact (I.cost_continuous B).comp hcont_load.continuousOn hmaps
  obtain ⟨x, hxS, hxmin⟩ := hScompact.exists_isMinOn hSne hobj_cont
  have hOPTle : I.OPT ≤ I.objective x := by
    unfold BlockInstance.OPT
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro y ⟨g, hg, rfl⟩
      exact I.objective_nonneg (fun e => (hg.1 e).1)
    · exact ⟨x, hxS, rfl⟩
  refine ⟨x, hxS, le_antisymm ?_ hOPTle⟩
  unfold BlockInstance.OPT
  apply le_csInf
  · exact ⟨I.objective x, x, hxS, rfl⟩
  · rintro y ⟨z, hzS, rfl⟩
    exact hxmin hzS

theorem OPT_le {f : Fin I.m → ℝ} (hf : I.Feasible f) : I.OPT ≤ I.objective f := by
  unfold BlockInstance.OPT
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro y ⟨g, hg, rfl⟩
    exact I.objective_nonneg (fun e => (hg.1 e).1)
  · exact ⟨f, hf, rfl⟩

end BlockInstance

end BlockFlow
