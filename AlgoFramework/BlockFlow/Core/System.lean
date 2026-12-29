import BlockFlow.Core.Problem

/-!
# The lifted system of paper §2

Lower bounds are shifted away (paper §1.1). Shifted flow `f' = f − ℓ`, capacity
`u' = u − ℓ`, demand `b' = b − ∂ᵀℓ`. Then the loads are `z = P f'` with
`(P f')_j = Σ_{group e = j} a_e f'_e`.

The variables are `X = (f, s, z)` indexed by `Coord I = Fin m ⊕ Fin m ⊕ Fin J`
(flow, unused capacity, load). The equations `A X = b'` are indexed by
`Row I = Fin n ⊕ Fin m ⊕ Fin J`:
* balance: `(∂ᵀ f)_v = b'_v`,
* capacity: `f_e + s_e = u'_e`,
* load: `z_j − (P f)_j = 0`.

Multiplicities: one for each flow and slack, `|S_j|` for load `j`, so `ν = 3m`.

The cost gradient is a **parameter** `gC : (Fin J → ℝ) → Fin J → ℝ` here.
Modules that need calculus link it to the true gradient (module G3,
`costGrad`). This module does no analysis.

Frozen (manager-written). Lemma proofs are task `C0`.
-/

namespace BlockFlow

open Finset

namespace BlockInstance

variable (I : BlockInstance)

/-- Shifted capacities `u − ℓ`. -/
def cap (e : Fin I.m) : ℝ := I.upper e - I.lower e

/-- Shifted demands `b − ∂ᵀℓ`. -/
def shiftedDemand (v : Fin I.n) : ℝ := I.demand v - I.G.inflow I.lower v

/-- The load map `P` on shifted flows. -/
def P (f : Fin I.m → ℝ) (j : Fin I.J) : ℝ :=
  ∑ e with I.group e = j, I.coeff e * f e

/-- Coordinates of `X = (f, s, z)`. -/
abbrev Coord := Fin I.m ⊕ Fin I.m ⊕ Fin I.J

/-- Rows of `A X = b'`. -/
abbrev Row := Fin I.n ⊕ Fin I.m ⊕ Fin I.J

/-- Flow part of `X`. -/
def flowOf (X : I.Coord → ℝ) (e : Fin I.m) : ℝ := X (.inl e)
/-- Unused-capacity part of `X`. -/
def slackOf (X : I.Coord → ℝ) (e : Fin I.m) : ℝ := X (.inr (.inl e))
/-- Load part of `X`. -/
def loadOf (X : I.Coord → ℝ) (j : Fin I.J) : ℝ := X (.inr (.inr j))

/-- Assemble `X` from its three parts. -/
def mkCoord (f s : Fin I.m → ℝ) (z : Fin I.J → ℝ) : I.Coord → ℝ
  | .inl e => f e
  | .inr (.inl e) => s e
  | .inr (.inr j) => z j

/-- Number of edges in group `j`. -/
def groupSize (j : Fin I.J) : ℕ := (univ.filter fun e => I.group e = j).card

/-- Multiplicities `k_i`. -/
def mult : I.Coord → ℝ
  | .inl _ => 1
  | .inr (.inl _) => 1
  | .inr (.inr j) => I.groupSize j

/-- `ν = Σ k_i = 3m`. -/
def nu : ℝ := 3 * I.m

/-- The operator `A`. -/
def A (X : I.Coord → ℝ) : I.Row → ℝ
  | .inl v => I.G.inflow (I.flowOf X) v
  | .inr (.inl e) => I.flowOf X e + I.slackOf X e
  | .inr (.inr j) => I.loadOf X j - I.P (I.flowOf X) j

/-- The right-hand side `b'`. -/
def rhs : I.Row → ℝ
  | .inl v => I.shiftedDemand v
  | .inr (.inl e) => I.cap e
  | .inr (.inr _) => 0

/-- The transpose `Aᵀ y`, written out coordinatewise. -/
def AT (y : I.Row → ℝ) : I.Coord → ℝ
  | .inl e =>
      (y (.inl (I.G.head e)) - y (.inl (I.G.tail e))) + y (.inr (.inl e))
        - I.coeff e * y (.inr (.inr (I.group e)))
  | .inr (.inl e) => y (.inr (.inl e))
  | .inr (.inr j) => y (.inr (.inr j))

/-- Stage parameters: the cost scale `τ > 0` and the linear term `c ≥ 0`. -/
structure Stage where
  tau : ℝ
  c : I.Coord → ℝ

/-- `G(X) = τ C(z) + cᵀ X`. -/
def Gval (st : I.Stage) (X : I.Coord → ℝ) : ℝ :=
  st.tau * I.totalCost (I.loadOf X) + ∑ i, st.c i * X i

/-- `ψ(X) = G(X) − Σ k_i log X_i`. -/
noncomputable def psi (st : I.Stage) (X : I.Coord → ℝ) : ℝ :=
  I.Gval st X - ∑ i, I.mult i * Real.log (X i)

/-- `∇ψ(X)` given a cost gradient `gC`. -/
noncomputable def gradPsi (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (st : I.Stage)
    (X : I.Coord → ℝ) : I.Coord → ℝ
  | .inl e => st.c (.inl e) - 1 / X (.inl e)
  | .inr (.inl e) => st.c (.inr (.inl e)) - 1 / X (.inr (.inl e))
  | .inr (.inr j) =>
      st.tau * gC (I.loadOf X) j + st.c (.inr (.inr j)) - I.groupSize j / X (.inr (.inr j))

/-- Residual `e = ∇ψ(X) − Aᵀ y`. -/
noncomputable def residual (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (st : I.Stage)
    (X : I.Coord → ℝ) (y : I.Row → ℝ) : I.Coord → ℝ :=
  fun i => I.gradPsi gC st X i - I.AT y i

/-- Weighted residual `‖W e‖₁` with `W = diag(X)`. -/
noncomputable def weightedResidual (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (st : I.Stage)
    (X : I.Coord → ℝ) (y : I.Row → ℝ) : ℝ :=
  ∑ i, |X i * I.residual gC st X y i|

/-- Progress measure `J(X) = ⟨∇ψ(X) − ∇ψ(X*), X − X*⟩` relative to a point `Xs`. -/
noncomputable def Jmeas (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (st : I.Stage)
    (Xs X : I.Coord → ℝ) : ℝ :=
  ∑ i, (I.gradPsi gC st X i - I.gradPsi gC st Xs i) * (X i - Xs i)

/-- Points satisfying the equations `A X = b'`. -/
def OnSlice (X : I.Coord → ℝ) : Prop := ∀ r, I.A X r = I.rhs r

/-- Strictly positive points. -/
def Pos (X : I.Coord → ℝ) : Prop := ∀ i, 0 < X i

/-! ## Basic facts (task C0) -/

theorem sum_mult : ∑ i, I.mult i = I.nu := by
  have hgroup : ∑ j : Fin I.J, I.groupSize j = I.m := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin I.m))) (t := (Finset.univ : Finset (Fin I.J)))
      (f := I.group) (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    symm
    rw [h]
    apply Finset.sum_congr rfl
    intro j _
    unfold BlockInstance.groupSize
    rfl
  have hgroupR : (∑ j : Fin I.J, (I.groupSize j : ℝ)) = (I.m : ℝ) := by
    exact_mod_cast hgroup
  simp only [Fintype.sum_sum_type, BlockInstance.mult]
  rw [hgroupR]
  simp [BlockInstance.nu]
  ring

theorem pairing_AT (X : I.Coord → ℝ) (y : I.Row → ℝ) :
    ∑ i, I.AT y i * X i = ∑ r, y r * I.A X r := by
  have hPsum : ∑ j : Fin I.J, y (.inr (.inr j)) * I.P (fun e => X (.inl e)) j
      = ∑ e : Fin I.m, I.coeff e * y (.inr (.inr (I.group e))) * X (.inl e) := by
    unfold BlockInstance.P
    simp_rw [Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_eq_single (I.group e)]
    · simp; ring
    · intro j _ hj
      simp [show I.group e ≠ j from fun h => hj h.symm]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hflow : ∑ v : Fin I.n, y (.inl v) * I.G.inflow (fun e => X (.inl e)) v
      = ∑ e : Fin I.m, (y (.inl (I.G.head e)) - y (.inl (I.G.tail e))) * X (.inl e) :=
    I.G.sum_mul_inflow (fun v => y (.inl v)) (fun e => X (.inl e))
  have hfl : I.flowOf X = fun e => X (.inl e) := rfl
  simp only [Fintype.sum_sum_type, BlockInstance.AT, BlockInstance.A, BlockInstance.flowOf,
    BlockInstance.slackOf, BlockInstance.loadOf]
  rw [hfl]
  simp only [add_mul, sub_mul, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hflow, hPsum]
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

theorem load_eq_P (f : Fin I.m → ℝ) (j : Fin I.J) :
    I.load f j = I.P (fun e => f e - I.lower e) j := by
  rfl

/-- A feasible flow of the original instance gives a point on the slice. -/
theorem onSlice_of_feasible {f : Fin I.m → ℝ} (hf : I.Feasible f) :
    I.OnSlice (I.mkCoord (fun e => f e - I.lower e) (fun e => I.upper e - f e)
      (I.load f)) := by
  intro r
  have hsub : ∀ v : Fin I.n,
      I.G.inflow (fun e : Fin I.m => f e - I.lower e) v =
        I.G.inflow f v - I.G.inflow I.lower v := by
    intro v
    have h1 : (fun e : Fin I.m => f e - I.lower e) = f + (fun e => -I.lower e) := by
      funext e; simp only [Pi.add_apply]; ring
    rw [h1, I.G.inflow_add]
    have h2 : I.G.inflow (fun e : Fin I.m => -I.lower e) v = - I.G.inflow I.lower v := by
      have h := I.G.inflow_smul (-1 : ℝ) I.lower v
      have hfun : ((-1 : ℝ) • I.lower : Fin I.m → ℝ) = fun e => -I.lower e := by
        funext e; simp
      rw [hfun] at h
      simpa using h
    rw [h2]; ring
  rcases r with v | r'
  · show I.A (I.mkCoord (fun e => f e - I.lower e) (fun e => I.upper e - f e)
        (I.load f)) (.inl v) = I.rhs (.inl v)
    simp only [BlockInstance.A, BlockInstance.rhs]
    have hflow : I.flowOf (I.mkCoord (fun e => f e - I.lower e) (fun e => I.upper e - f e)
        (I.load f)) = fun e => f e - I.lower e := by
      funext e; rfl
    rw [hflow, hsub v, hf.2 v]
    simp [BlockInstance.shiftedDemand]
  · rcases r' with e | j
    · show I.A (I.mkCoord (fun e => f e - I.lower e) (fun e => I.upper e - f e)
          (I.load f)) (.inr (.inl e)) = I.rhs (.inr (.inl e))
      simp only [BlockInstance.A, BlockInstance.rhs, BlockInstance.flowOf, BlockInstance.slackOf,
        BlockInstance.mkCoord, BlockInstance.cap]
      ring
    · show I.A (I.mkCoord (fun e => f e - I.lower e) (fun e => I.upper e - f e)
          (I.load f)) (.inr (.inr j)) = I.rhs (.inr (.inr j))
      simp only [BlockInstance.A, BlockInstance.rhs]
      have hfl : I.flowOf (I.mkCoord (fun e => f e - I.lower e) (fun e => I.upper e - f e)
          (I.load f)) = fun e => f e - I.lower e := by
        funext e; rfl
      have hld : I.loadOf (I.mkCoord (fun e => f e - I.lower e) (fun e => I.upper e - f e)
          (I.load f)) j = I.load f j := by
        rfl
      rw [hfl, hld]
      change I.load f j - I.P (fun e => f e - I.lower e) j = 0
      rw [← I.load_eq_P f j]
      ring

theorem mult_pos (i : I.Coord) : 0 < I.mult i := by
  rcases i with e | e | j
  · simp [BlockInstance.mult]
  · simp [BlockInstance.mult]
  · simp only [BlockInstance.mult]
    unfold BlockInstance.groupSize
    rcases I.group_nonempty j with ⟨e, he⟩
    have hmem : e ∈ Finset.univ.filter (fun e : Fin I.m => I.group e = j) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ e, he⟩
    have hpos : 0 < (Finset.univ.filter (fun e : Fin I.m => I.group e = j)).card :=
      Finset.card_pos.mpr ⟨e, hmem⟩
    exact_mod_cast hpos

end BlockInstance

end BlockFlow
