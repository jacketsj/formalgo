import BlockFlow.Core.Problem

/-!
# Optimality certificate and dual lower bound (paper §1.1)

For vertex prices `p` the paper defines the dual value
`dual(p) = min_{ℓ≤g≤u} C(z(g)) + ⟨p, b − ∂ᵀg⟩` (Eq. in §1.1). A feasible flow pays
no price term, hence `dual(p) ≤ OPT`. Given a candidate flow `f` (with `∂ᵀf = b`)
and the cost gradient `gC` at `z = P f`, the reduced edge gradient is
`g_e = a_e · (∇C(z))_{group e} − (∂p)_e` and the certificate value is
`𝒞 = C(Pf) + Σ_e min{−g_e f'_e, g_e (u'_e − f'_e)}`, where `f' = f − ℓ` and
`u' = u − ℓ` are the shifted flow and capacity. Convexity of the cost shows
`𝒞 ≤ dual(p)` (Eq. (3), "Validity of the lower bound"). Lower bounds are shifted
away without changing the problem, and `𝒞` is computed in `O(m)` arithmetic plus
one value-and-gradient oracle call per block.

The cost gradient `gC : (Fin J → ℝ) → Fin J → ℝ` is a parameter (as in
`Core.System`); the theorems hold for any `gC` that is a subgradient of the total
cost, so no differentiability hypothesis on the instance is needed here.

Statement stage: definitions and theorem statements with `sorry` proofs. The
substantive inequalities are the proof stage.
-/

namespace BlockFlow.Ipm.Certificate

variable (I : BlockFlow.BlockInstance)

/-- The price term `⟨p, b − ∂ᵀ g⟩` of paper §1.1. -/
def priceTerm (p : Fin I.n → ℝ) (g : Fin I.m → ℝ) : ℝ :=
  ∑ v, p v * (I.demand v - I.G.inflow g v)

/-- A flow within its lower and upper bounds (`ℓ ≤ g ≤ u`). -/
def InBounds (g : Fin I.m → ℝ) : Prop :=
  ∀ e, I.lower e ≤ g e ∧ g e ≤ I.upper e

/-- The dual value `dual(p) = min_{ℓ≤g≤u} C(z(g)) + ⟨p, b − ∂ᵀg⟩` (paper §1.1). -/
noncomputable def dual (p : Fin I.n → ℝ) : ℝ :=
  sInf ((fun g => I.objective g + priceTerm I p g) '' {g | InBounds I g})

/-- A feasible flow pays no price term (paper §1.1: "A feasible flow pays no price term"). -/
-- Sketch: Each summand has demand v − inflow f v = 0 by hf.2.
theorem priceTerm_eq_zero (p : Fin I.n → ℝ) {f : Fin I.m → ℝ} (hf : I.Feasible f) :
    priceTerm I p f = 0 := by
  unfold priceTerm
  simp [hf.2]

/-- `dual(p) ≤ OPT` (paper §1.1). -/
-- Sketch: Take an optimal f (`BlockInstance.exists_optimal`); it is InBounds; dual ≤ objective f + priceTerm f = OPT (`csInf_le`; BddBelow: objective ≥ 0 (`objective_nonneg`) and |priceTerm| ≤ Σ|p v|(|b v| + Σ_e max(|ℓ_e|,|u_e|)) on the box).
theorem dual_le_OPT (p : Fin I.n → ℝ) (hfeas : ∃ f, I.Feasible f) :
    dual I p ≤ I.OPT := by
  obtain ⟨fstar, hfstar, hfstar_obj⟩ := I.exists_optimal hfeas
  rw [← hfstar_obj]
  unfold dual
  apply csInf_le
  · let M : ℝ := ∑ e, (|I.lower e| + |I.upper e|)
    refine ⟨-(∑ v, |p v| * (|I.demand v| + 2 * M)), ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    have hload_nonneg : ∀ j, 0 ≤ I.load g j := by
      intro j
      simp only [BlockInstance.load]
      apply Finset.sum_nonneg
      intro e _
      exact mul_nonneg (le_of_lt (I.coeff_pos e)) (sub_nonneg.mpr (hg e).1)
    have hobj : 0 ≤ I.objective g := by
      unfold BlockInstance.objective BlockInstance.totalCost
      apply Finset.sum_nonneg
      intro B _
      exact I.cost_nonneg B (I.load g) hload_nonneg
    have hgabs : ∀ e, |g e| ≤ |I.lower e| + |I.upper e| := by
      intro e
      have hl := (hg e).1
      have hu := (hg e).2
      rw [abs_le]
      constructor <;>
        linarith [neg_abs_le (I.lower e), le_abs_self (I.upper e),
          abs_nonneg (I.lower e), abs_nonneg (I.upper e)]
    have hinflow_abs : ∀ v : Fin I.n, |I.G.inflow g v| ≤ 2 * M := by
      intro v
      calc |I.G.inflow g v|
          = |∑ e, ((if I.G.head e = v then g e else 0) -
              (if I.G.tail e = v then g e else 0))| := rfl
        _ ≤ ∑ e, |(if I.G.head e = v then g e else 0) -
              (if I.G.tail e = v then g e else 0)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ e, (|I.lower e| + |I.upper e|) * 2 := by
            apply Finset.sum_le_sum
            intro e _
            have h1 : |(if I.G.head e = v then g e else 0)| ≤ |g e| := by
              by_cases h : I.G.head e = v <;> simp [h]
            have h2 : |(if I.G.tail e = v then g e else 0)| ≤ |g e| := by
              by_cases h : I.G.tail e = v <;> simp [h]
            have hsub := abs_sub (if I.G.head e = v then g e else 0)
              (if I.G.tail e = v then g e else 0)
            linarith [hgabs e]
        _ = 2 * M := by
            rw [← Finset.sum_mul]
            simp only [M]
            ring
    have hbound_v : ∀ v, -( |p v| * (|I.demand v| + 2 * M)) ≤
        p v * (I.demand v - I.G.inflow g v) := by
      intro v
      have h1 : |I.demand v - I.G.inflow g v| ≤ |I.demand v| + 2 * M := by
        calc |I.demand v - I.G.inflow g v|
            ≤ |I.demand v| + |I.G.inflow g v| := abs_sub _ _
          _ ≤ |I.demand v| + 2 * M := by linarith [hinflow_abs v]
      have h2 : |p v * (I.demand v - I.G.inflow g v)| ≤
          |p v| * (|I.demand v| + 2 * M) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left h1 (abs_nonneg (p v))
      linarith [neg_abs_le (p v * (I.demand v - I.G.inflow g v))]
    have hprice_lower : -(∑ v, |p v| * (|I.demand v| + 2 * M)) ≤
        priceTerm I p g := by
      unfold priceTerm
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun v _ => hbound_v v
    linarith
  · refine ⟨fstar, hfstar.1, ?_⟩
    show I.objective fstar + priceTerm I p fstar = I.objective fstar
    rw [priceTerm_eq_zero I p hfstar]
    ring

/-- The reduced edge gradient `g_e = a_e · (∇C(z))_{group e} − (∂p)_e` (paper §1.1),
with the cost gradient `gC` as a parameter. -/
def reducedGrad (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (p : Fin I.n → ℝ)
    (f : Fin I.m → ℝ) (e : Fin I.m) : ℝ :=
  I.coeff e * gC (I.load f) (I.group e) - I.G.grad p e

/-- The certificate value `𝒞 = C(Pf) + Σ_e min{−g_e f'_e, g_e (u'_e − f'_e)}`
(paper §1.1), where `f'_e = f_e − ℓ_e` and `u'_e = u_e − ℓ_e` are the shifted flow
and capacity and `g = reducedGrad gC p f`. -/
noncomputable def certificateValue (gC : (Fin I.J → ℝ) → Fin I.J → ℝ)
    (f : Fin I.m → ℝ) (p : Fin I.n → ℝ) : ℝ :=
  I.objective f + ∑ e, min (-(reducedGrad I gC p f e * (f e - I.lower e)))
    (reducedGrad I gC p f e * (I.upper e - f e))

/-- `gC z` is a subgradient of the total cost at `z ∈ Nonneg J`: for every nonnegative
`w`, `C(z) + ⟨gC z, w − z⟩ ≤ C(w)`. This is the convexity fact used in the
lower-bound argument; for a differentiable cost `gC` is its gradient. -/
def Subgradient (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (z : Fin I.J → ℝ) : Prop :=
  (∀ j, 0 ≤ z j) ∧
    ∀ w, (∀ j, 0 ≤ w j) → I.totalCost z + ∑ j, gC z j * (w j - z j) ≤ I.totalCost w

/-- The lower-bound inequality (paper §1.1 "Validity of the lower bound"): for any
`v` in bounds, `C(Pv) + ⟨p, b − ∂ᵀv⟩ ≥ 𝒞`, so `𝒞` is a certificate for `dual(p)`. -/
-- Sketch: Fix v InBounds. Subgradient at z = load f applied to w = load v (≥ 0 by `load_nonneg`): C(load v) ≥ C(load f) + Σ_j gC z j (load v j − load f j) = C(load f) + Σ_e coeff e · gC z (group e) · (v e − f e) (regroup the sum over groups into a sum over edges: load v j − load f j = Σ_{group e = j} coeff e (v e − f e); `Finset.sum_fiberwise`). priceTerm v = Σ_v p v (demand − inflow v) = Σ_v p v (inflow f − inflow v) (hbal) = −Σ_e grad p e (v e − f e) (`Digraph.sum_mul_inflow`, `inflow_add`/linearity). So objective v + priceTerm v ≥ objective f + Σ_e reducedGrad e · (v e − f e), and each term ≥ min(−g f', g (u' − f')) since v e ∈ [ℓ e, u e] (case on the sign of g; affine in v e).
theorem certificateValue_le_priceTerm (gC : (Fin I.J → ℝ) → Fin I.J → ℝ)
    (f : Fin I.m → ℝ) (p : Fin I.n → ℝ)
    (hbal : ∀ v, I.G.inflow f v = I.demand v)
    (hsub : Subgradient I gC (I.load f)) :
    ∀ v, InBounds I v → certificateValue I gC f p ≤ I.objective v + priceTerm I p v := by
  intro v hv
  have hzv : ∀ j, 0 ≤ I.load v j := by
    intro j
    simp only [BlockInstance.load]
    apply Finset.sum_nonneg
    intro e _
    exact mul_nonneg (le_of_lt (I.coeff_pos e)) (sub_nonneg.mpr (hv e).1)
  have hload_sub : ∀ j, I.load v j - I.load f j =
      ∑ e with I.group e = j, I.coeff e * (v e - f e) := by
    intro j
    simp only [BlockInstance.load]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    ring
  have hsum1 : ∑ j, gC (I.load f) j * (I.load v j - I.load f j)
      = ∑ e, gC (I.load f) (I.group e) * (I.coeff e * (v e - f e)) := by
    calc
      ∑ j, gC (I.load f) j * (I.load v j - I.load f j)
          = ∑ j, ∑ e with I.group e = j,
              gC (I.load f) j * (I.coeff e * (v e - f e)) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [hload_sub j, Finset.mul_sum]
      _ = ∑ j, ∑ e with I.group e = j,
              gC (I.load f) (I.group e) * (I.coeff e * (v e - f e)) := by
            apply Finset.sum_congr rfl
            intro j _
            apply Finset.sum_congr rfl
            intro e he
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
            rw [he]
      _ = ∑ e, gC (I.load f) (I.group e) * (I.coeff e * (v e - f e)) := by
            simpa using (Finset.sum_fiberwise Finset.univ I.group
              (fun e => gC (I.load f) (I.group e) * (I.coeff e * (v e - f e))))
  have hsum2 : ∑ e, gC (I.load f) (I.group e) * (I.coeff e * (v e - f e))
      = ∑ e, reducedGrad I gC p f e * (v e - f e)
        + ∑ e, I.G.grad p e * (v e - f e) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    simp only [reducedGrad]
    ring
  have hpair : ∑ e, I.G.grad p e * (v e - f e) = - priceTerm I p v := by
    have h := I.G.sum_mul_inflow p (fun e => v e - f e)
    have hinflow : ∀ w : Fin I.n, I.G.inflow (fun e => v e - f e) w
        = I.G.inflow v w - I.G.inflow f w := by
      intro w
      have hneg : I.G.inflow (-f) w = - I.G.inflow f w := by
        have h := I.G.inflow_smul (-1 : ℝ) f w
        simpa using h
      have hsum : I.G.inflow (fun e => v e - f e) w = I.G.inflow (v + -f) w := rfl
      rw [hsum, I.G.inflow_add, hneg]
      ring
    calc
      ∑ e, I.G.grad p e * (v e - f e)
          = ∑ w, p w * I.G.inflow (fun e => v e - f e) w := h.symm
      _ = ∑ w, p w * (I.G.inflow v w - I.G.inflow f w) := by
            apply Finset.sum_congr rfl
            intro w _
            rw [hinflow w]
      _ = ∑ w, -(p w * (I.demand w - I.G.inflow v w)) := by
            apply Finset.sum_congr rfl
            intro w _
            rw [hbal w]
            ring
      _ = - ∑ w, p w * (I.demand w - I.G.inflow v w) := by
            rw [Finset.sum_neg_distrib]
      _ = - priceTerm I p v := rfl
  have hsubv := hsub.2 (I.load v) hzv
  have hineq : I.objective f + ∑ e, reducedGrad I gC p f e * (v e - f e)
      ≤ I.objective v + priceTerm I p v := by
    have hred : ∑ j, gC (I.load f) j * (I.load v j - I.load f j)
        = (∑ e, reducedGrad I gC p f e * (v e - f e)) - priceTerm I p v := by
      rw [hsum1, hsum2, hpair]
      ring
    rw [hred] at hsubv
    unfold BlockInstance.objective
    linarith
  have hterm : ∀ e, min (-(reducedGrad I gC p f e * (f e - I.lower e)))
      (reducedGrad I gC p f e * (I.upper e - f e))
      ≤ reducedGrad I gC p f e * (v e - f e) := by
    intro e
    by_cases hg : 0 ≤ reducedGrad I gC p f e
    · apply le_trans (min_le_left _ _)
      calc -(reducedGrad I gC p f e * (f e - I.lower e))
          = reducedGrad I gC p f e * (I.lower e - f e) := by ring
        _ ≤ reducedGrad I gC p f e * (v e - f e) :=
            mul_le_mul_of_nonneg_left (by linarith [(hv e).1]) hg
    · have hglt : reducedGrad I gC p f e < 0 := lt_of_not_ge hg
      apply le_trans (min_le_right _ _)
      exact mul_le_mul_of_nonpos_left (by linarith [(hv e).2]) (le_of_lt hglt)
  have hsum_min : ∑ e, min (-(reducedGrad I gC p f e * (f e - I.lower e)))
      (reducedGrad I gC p f e * (I.upper e - f e))
      ≤ ∑ e, reducedGrad I gC p f e * (v e - f e) :=
    Finset.sum_le_sum fun e _ => hterm e
  unfold certificateValue
  linarith

/-- `𝒞 ≤ dual(p)` (paper Eq. (3)). -/
-- Sketch: `le_csInf` (image of a nonempty set: the box contains lower) with certificateValue_le_priceTerm.
theorem certificate_le_dual (gC : (Fin I.J → ℝ) → Fin I.J → ℝ)
    (f : Fin I.m → ℝ) (p : Fin I.n → ℝ)
    (hbal : ∀ v, I.G.inflow f v = I.demand v)
    (hsub : Subgradient I gC (I.load f)) :
    certificateValue I gC f p ≤ dual I p := by
  unfold dual
  apply le_csInf
  · refine ⟨_, ⟨fun e => (I.lower e + I.upper e) / 2, ?_, rfl⟩⟩
    intro e
    have h := I.lower_lt_upper e
    constructor <;> linarith
  · rintro _ ⟨v, hv, rfl⟩
    exact certificateValue_le_priceTerm I gC f p hbal hsub v hv

/-- The certificate implies the approximation guarantee (paper Eq. (3)): if the gap
`C(Pf) ≤ (1 + ε)𝒞 + δ` holds, then `C(Pf) ≤ (1 + ε)OPT + δ`. -/
-- Sketch: certificate ≤ dual ≤ OPT (certificate_le_dual, dual_le_OPT), multiply by 1 + ε ≥ 0, linarith.
theorem objective_le_of_certificate (gC : (Fin I.J → ℝ) → Fin I.J → ℝ)
    (f : Fin I.m → ℝ) (p : Fin I.n → ℝ) (ε δ : ℝ)
    (hε : 0 ≤ ε)
    (hgap : I.objective f ≤ (1 + ε) * certificateValue I gC f p + δ)
    (hbal : ∀ v, I.G.inflow f v = I.demand v)
    (hsub : Subgradient I gC (I.load f))
    (hfeas : ∃ f, I.Feasible f) :
    I.objective f ≤ (1 + ε) * I.OPT + δ := by
  have hcert := certificate_le_dual I gC f p hbal hsub
  have hdual := dual_le_OPT I p hfeas
  have h1 : (1 + ε) * certificateValue I gC f p ≤ (1 + ε) * dual I p :=
    mul_le_mul_of_nonneg_left hcert (by linarith)
  have h2 : (1 + ε) * dual I p ≤ (1 + ε) * I.OPT :=
    mul_le_mul_of_nonneg_left hdual (by linarith)
  linarith

/-! ## Lower-bound shift (paper §1.1) -/

/-- The instance with lower bounds shifted to zero (paper §1.1): `u' = u − ℓ`,
`b' = b − ∂ᵀℓ`, with the same groups, coefficients, blocks and costs. -/
def shift : BlockFlow.BlockInstance where
  n := I.n
  m := I.m
  J := I.J
  K := I.K
  G := I.G
  lower := fun _ => 0
  upper := fun e => I.upper e - I.lower e
  demand := fun v => I.demand v - I.G.inflow I.lower v
  group := I.group
  coeff := I.coeff
  block := I.block
  cost := I.cost
  lower_lt_upper := by
    intro e
    exact sub_pos.mpr (I.lower_lt_upper e)
  coeff_pos := I.coeff_pos
  group_nonempty := I.group_nonempty
  cost_local := I.cost_local
  cost_nonneg := I.cost_nonneg
  cost_convex := I.cost_convex
  cost_continuous := I.cost_continuous

private lemma shift_inflow_sub (a b : Fin I.m → ℝ) (w : Fin I.n) :
    I.G.inflow (fun e => a e - b e) w = I.G.inflow a w - I.G.inflow b w := by
  have hneg : I.G.inflow (-b) w = - I.G.inflow b w := by
    have h := I.G.inflow_smul (-1 : ℝ) b w
    simpa using h
  have hsum : I.G.inflow (fun e => a e - b e) w = I.G.inflow (a + -b) w := rfl
  rw [hsum, I.G.inflow_add, hneg]
  ring

private lemma shift_load_add (g : Fin I.m → ℝ) :
    I.load (g + I.lower) = (shift I).load g := by
  funext j
  simp only [BlockInstance.load, shift, Pi.add_apply]
  congr 1
  funext e
  ring

private lemma shift_load_sub (f : Fin I.m → ℝ) :
    (shift I).load (fun e => f e - I.lower e) = I.load f := by
  funext j
  simp only [BlockInstance.load, shift]
  congr 1
  funext e
  ring

private lemma shift_objective_add (g : Fin I.m → ℝ) :
    I.objective (g + I.lower) = (shift I).objective g := by
  unfold BlockInstance.objective BlockInstance.totalCost
  change (∑ B : Fin I.K, I.cost B (I.load (g + I.lower))) =
    ∑ B : Fin I.K, I.cost B ((shift I).load g)
  rw [shift_load_add I g]

private lemma shift_objective_sub (f : Fin I.m → ℝ) :
    (shift I).objective (fun e => f e - I.lower e) = I.objective f := by
  unfold BlockInstance.objective BlockInstance.totalCost
  change (∑ B : Fin I.K, I.cost B ((shift I).load (fun e => f e - I.lower e))) =
    ∑ B : Fin I.K, I.cost B (I.load f)
  rw [shift_load_sub I f]

private lemma shift_priceTerm_add (p : Fin I.n → ℝ) (g : Fin I.m → ℝ) :
    priceTerm I p (g + I.lower) = priceTerm (shift I) p g := by
  unfold priceTerm
  apply Finset.sum_congr rfl
  intro v _
  change p v * (I.demand v - I.G.inflow (g + I.lower) v) =
    p v * ((I.demand v - I.G.inflow I.lower v) - I.G.inflow g v)
  rw [I.G.inflow_add]
  ring

private lemma shift_priceTerm_sub (p : Fin I.n → ℝ) (f : Fin I.m → ℝ) :
    priceTerm (shift I) p (fun e => f e - I.lower e) = priceTerm I p f := by
  unfold priceTerm
  apply Finset.sum_congr rfl
  intro v _
  change p v * ((I.demand v - I.G.inflow I.lower v) -
      I.G.inflow (fun e => f e - I.lower e) v)
    = p v * (I.demand v - I.G.inflow f v)
  rw [shift_inflow_sub I f I.lower v]
  ring

/-- The dual value is invariant under the lower-bound shift (paper §1.1). -/
-- Sketch: Bijection g ↦ g + lower between the boxes of shift I and I; objective and priceTerm agree (the private shift lemmas); `Set.image_image`, congr on sInf.
theorem shift_dual (p : Fin I.n → ℝ) : dual (shift I) p = dual I p := by
  unfold dual
  congr 1
  ext x
  constructor
  · rintro ⟨g, hg, rfl⟩
    change Fin I.m → ℝ at g
    refine ⟨g + I.lower, ?_, ?_⟩
    · intro e
      have h1 : 0 ≤ g e := (hg e).1
      have h2 : g e ≤ I.upper e - I.lower e := by simpa [shift] using (hg e).2
      simp only [Pi.add_apply]
      constructor <;> linarith
    · show I.objective (g + I.lower) + priceTerm I p (g + I.lower) =
          (shift I).objective g + priceTerm (shift I) p g
      rw [shift_objective_add I g, shift_priceTerm_add I p g]
  · rintro ⟨v, hv, rfl⟩
    refine ⟨fun e => v e - I.lower e, ?_, ?_⟩
    · intro e
      have h := hv e
      constructor
      · simp [shift]; linarith [h.1]
      · simp [shift]; linarith [h.2]
    · show (shift I).objective (fun e => v e - I.lower e) +
          priceTerm (shift I) p (fun e => v e - I.lower e) =
        I.objective v + priceTerm I p v
      rw [shift_objective_sub I v, shift_priceTerm_sub I p v]

/-- The optimum is invariant under the lower-bound shift (paper §1.1). -/
-- Sketch: Same bijection on feasible sets (inflow of g + ℓ = inflow g + inflow ℓ).
theorem shift_OPT : (shift I).OPT = I.OPT := by
  unfold BlockInstance.OPT
  congr 1
  ext x
  constructor
  · rintro ⟨g, hg, rfl⟩
    change Fin I.m → ℝ at g
    refine ⟨g + I.lower, ?_, shift_objective_add I g⟩
    constructor
    · intro e
      have h1 : 0 ≤ g e := (hg.1 e).1
      have h2 : g e ≤ I.upper e - I.lower e := by simpa [shift] using (hg.1 e).2
      simp only [Pi.add_apply]
      constructor <;> linarith
    · intro v
      have hflow : I.G.inflow g v = I.demand v - I.G.inflow I.lower v := by
        simpa [shift] using hg.2 v
      rw [I.G.inflow_add, hflow]
      ring
  · rintro ⟨f, hf, rfl⟩
    refine ⟨fun e => f e - I.lower e, ?_, shift_objective_sub I f⟩
    constructor
    · intro e
      have h := hf.1 e
      constructor
      · simp [shift]; linarith [h.1]
      · simp [shift]; linarith [h.2]
    · intro v
      change I.G.inflow (fun e => f e - I.lower e) v
        = I.demand v - I.G.inflow I.lower v
      rw [shift_inflow_sub I f I.lower v, hf.2 v]

/-- The certificate value is invariant under the lower-bound shift (paper §1.1). -/
-- Sketch: Unfold; load and reduced gradient agree under the shift (shift_load_sub); f' and u' are unchanged.
theorem shift_certificate (gC : (Fin I.J → ℝ) → Fin I.J → ℝ)
    (f : Fin I.m → ℝ) (p : Fin I.n → ℝ) :
    certificateValue (shift I) gC (fun e => f e - I.lower e) p = certificateValue I gC f p := by
  unfold certificateValue
  have hload : (shift I).load (fun e => f e - I.lower e) = I.load f := by
    funext j
    simp only [BlockInstance.load, shift]
    congr 1
    funext x
    ring
  have hobj : (shift I).objective (fun e => f e - I.lower e) = I.objective f := by
    unfold BlockInstance.objective BlockInstance.totalCost
    change (∑ B : Fin I.K, I.cost B ((shift I).load (fun e => f e - I.lower e))) =
      ∑ B : Fin I.K, I.cost B (I.load f)
    rw [hload]
  rw [hobj]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  have hg : reducedGrad (shift I) gC p (fun e => f e - I.lower e) e
      = reducedGrad I gC p f e := by
    unfold reducedGrad
    rw [hload]
    rfl
  rw [hg]
  have hleft : (fun e => f e - I.lower e) e - (shift I).lower e = f e - I.lower e := by
    simp [shift]
  have hright : (shift I).upper e - (fun e => f e - I.lower e) e = I.upper e - f e := by
    simp [shift]
  rw [hleft, hright]

/-! ## Work (paper §1.1: "Computing `𝒞` is `O(m)` + oracle calls") -/

variable {ι : Type*}

/-- Computing `certificateValue` takes `m` edge terms plus one value-and-gradient
oracle call per block (price `T` each), i.e. `m + K·T` unit operations, which is
near-linear in the size `m + K·T`. -/
theorem certificate_nearLinear (R : ι → ℝ) (numEdges numBlocks oraclePrice : ι → ℕ) :
    NearLinearIn R (fun i => numEdges i + numBlocks i * oraclePrice i)
      (fun i => numEdges i + numBlocks i * oraclePrice i) := by
  refine ⟨1, 0, fun i => ?_⟩
  simp only [pow_zero, mul_one]
  push_cast
  linarith

end BlockFlow.Ipm.Certificate
