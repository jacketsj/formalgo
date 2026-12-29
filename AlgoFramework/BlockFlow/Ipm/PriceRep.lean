import BlockFlow.Core.System
import BlockFlow.Gen.CutCoords

/-!
# Representing prices by cuts (paper Lemma 4.1), task P7 (mathematics)

**Edge splitting.** Each edge `e` gets a midpoint vertex. The split graph has vertices
`Fin (n + m)` (originals, then midpoints) and edges `Fin (m + m)`: an `f`-half
`tail e → mid e` and an `s`-half `head e → mid e`. With weights `(f, s)` from `X`, the
balance and capacity prices `y` become vertex potentials `potOf y` on the split graph, and
`Aᵀ y` on flow and slack coordinates is the potential difference on the corresponding half
(minus the load term on flows).

**Representation (paper Eq. (4)).** With a cut family on the split graph satisfying the
congestion guarantee with factor `q` (G5), every price vector is represented by cut
coefficients and load coefficients of total size `≤ (4 + 4q) ‖W Aᵀ y‖₁`, provided
`P f ≤ 3 z`. **Column bounds:** each cut column and each load column of `M = W Aᵀ Q` has
absolute sum `≤ 1`.

Assumes the original graph is connected (true in the max-flow reduction). Disconnected
graphs are a later generalization. Integer rounding of weights is done provider-side (I2).

Frozen (manager-written, PLAN D10).
-/

namespace BlockFlow.Ipm.PriceRep

open BlockFlow Finset

variable {n m : ℕ}

/-- The split graph: vertices `Fin (n + m)`, edges `Fin (m + m)` (`f`-halves, then
`s`-halves). -/
def splitGraph (G : Digraph n m) : Digraph (n + m) (m + m) where
  tail := Fin.addCases (fun e => Fin.castAdd m (G.tail e)) (fun e => Fin.castAdd m (G.head e))
  head := Fin.addCases (fun e => Fin.natAdd n e) (fun e => Fin.natAdd n e)

variable (I : BlockInstance)

/-- Split-graph weights `(f, s)` read from `X`. -/
def splitWeights (X : I.Coord → ℝ) : Fin (I.m + I.m) → ℝ :=
  Fin.addCases (fun e => I.flowOf X e) (fun e => I.slackOf X e)

/-- The potential of prices `y`: `y_v` at original vertices and `y_{head e} + y_cap(e)` at
midpoints. -/
def potOf (y : I.Row → ℝ) : Fin (I.n + I.m) → ℝ :=
  Fin.addCases (fun v => y (.inl v)) (fun e => y (.inl (I.G.head e)) + y (.inr (.inl e)))

/-- Prices of a split-graph potential: balance `P_v`, capacity `P_{mid e} − P_{head e}`,
load `0`. -/
def priceOf (P : Fin (I.n + I.m) → ℝ) : I.Row → ℝ
  | .inl v => P (Fin.castAdd I.m v)
  | .inr (.inl e) => P (Fin.natAdd I.n e) - P (Fin.castAdd I.m (I.G.head e))
  | .inr (.inr _) => 0

/-- Load prices `λ` (zero on balance and capacity rows). -/
def loadPrice (lam : Fin I.J → ℝ) : I.Row → ℝ
  | .inr (.inr j) => lam j
  | _ => 0

/-- The real indicator of a vertex set of the split graph. -/
def ind (S : Finset (Fin (I.n + I.m))) : Fin (I.n + I.m) → ℝ :=
  fun u => if u ∈ S then 1 else 0

/-- The price vector `Q (yc, yl)` built from cut coefficients `yc` and load coefficients `yl`:
`priceOf (Σ_k (yc k / W_k) 1_{C_k}) + loadPrice (yl / (4 z))`. -/
noncomputable def Qmap (X : I.Coord → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m))))
    (yc : Fin 𝒞.length → ℝ) (yl : Fin I.J → ℝ) : I.Row → ℝ :=
  fun r => priceOf I (fun u => ∑ k, yc k / (splitGraph I.G).boundary (splitWeights I X)
      (𝒞.get k) * ind I (𝒞.get k) u) r +
    loadPrice I (fun j => yl j / (4 * I.loadOf X j)) r

/-- `‖W Aᵀ y‖₁`. -/
def wnorm (X : I.Coord → ℝ) (y : I.Row → ℝ) : ℝ := ∑ i, |X i * I.AT y i|

variable {I}

-- Sketch: unfold `AT`, `potOf`, `splitGraph`, `Digraph.grad`: flow coordinate:
-- `P(mid e) − P(tail e) = y_{head} + y_cap − y_{tail}`, so `AT y (inl e) = grad(f-half) −
-- coeff e · y_load(group e)`; slack: `P(mid e) − P(head e) = y_cap = AT y (slack e)`.
/-- `Aᵀ` in terms of split-graph potential differences. -/
theorem AT_eq_grad (y : I.Row → ℝ) (e : Fin I.m) :
    I.AT y (.inl e) = (splitGraph I.G).grad (potOf I y) (Fin.castAdd I.m e) -
        I.coeff e * y (.inr (.inr (I.group e))) ∧
      I.AT y (.inr (.inl e)) = (splitGraph I.G).grad (potOf I y) (Fin.natAdd I.m e) := by
  constructor
  · simp only [BlockInstance.AT, Digraph.grad, potOf, splitGraph, Fin.addCases_left,
      Fin.addCases_right]
    ring
  · simp only [BlockInstance.AT, Digraph.grad, potOf, splitGraph, Fin.addCases_left,
      Fin.addCases_right]
    ring

-- Sketch: unfold; `Fin.addCases_left`/`Fin.addCases_right` simp lemmas; the load row of
-- priceOf is 0, so `AT (priceOf P)` at a flow coordinate is the f-half difference, at a slack
-- the s-half difference, at a load coordinate 0. Constants c add c to every P value and cancel
-- in differences.
/-- `Aᵀ (priceOf P)` is the split-graph potential difference (and `0` on loads); in
particular it is unchanged by adding a constant to `P`. -/
theorem AT_priceOf (P : Fin (I.n + I.m) → ℝ) (c : ℝ) :
    (∀ e, I.AT (priceOf I P) (.inl e) = (splitGraph I.G).grad P (Fin.castAdd I.m e)) ∧
    (∀ e, I.AT (priceOf I P) (.inr (.inl e)) = (splitGraph I.G).grad P (Fin.natAdd I.m e)) ∧
    (∀ j, I.AT (priceOf I P) (.inr (.inr j)) = 0) ∧
    I.AT (priceOf I (fun u => c + P u)) = I.AT (priceOf I P) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e
    simp only [BlockInstance.AT, priceOf, Digraph.grad, splitGraph, Fin.addCases_left]
    ring
  · intro e
    simp only [BlockInstance.AT, priceOf, Digraph.grad, splitGraph, Fin.addCases_right]
  · intro j
    simp only [BlockInstance.AT, priceOf]
  · funext i
    rcases i with e | e | j
    · simp only [BlockInstance.AT, priceOf]
      ring
    · simp only [BlockInstance.AT, priceOf]
      ring
    · simp only [BlockInstance.AT, priceOf]

private lemma splitAdj_symm (I : BlockInstance) {u v : Fin (I.n + I.m)}
    (h : (splitGraph I.G).Adj u v) : (splitGraph I.G).Adj v u := by
  rcases h with ⟨e, h | h⟩
  · exact ⟨e, Or.inr h⟩
  · exact ⟨e, Or.inl h⟩

private lemma splitAdj_tail_mid (I : BlockInstance) (e : Fin I.m) :
    (splitGraph I.G).Adj (Fin.castAdd I.m (I.G.tail e)) (Fin.natAdd I.n e) := by
  refine ⟨Fin.castAdd I.m e, Or.inl ⟨?_, ?_⟩⟩
  · simp only [splitGraph, Fin.addCases_left]
  · simp only [splitGraph, Fin.addCases_left]

private lemma splitAdj_head_mid (I : BlockInstance) (e : Fin I.m) :
    (splitGraph I.G).Adj (Fin.castAdd I.m (I.G.head e)) (Fin.natAdd I.n e) := by
  refine ⟨Fin.natAdd I.m e, Or.inl ⟨?_, ?_⟩⟩
  · simp only [splitGraph, Fin.addCases_right]
  · simp only [splitGraph, Fin.addCases_right]

private lemma splitGraph_adj_map (I : BlockInstance) {u v : Fin I.n} (h : I.G.Adj u v) :
    Relation.ReflTransGen (splitGraph I.G).Adj (Fin.castAdd I.m u) (Fin.castAdd I.m v) := by
  rcases h with ⟨e, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩
  · rw [← ht, ← hh]
    exact (Relation.ReflTransGen.single (splitAdj_tail_mid I e)).trans
      (Relation.ReflTransGen.single (splitAdj_symm I (splitAdj_head_mid I e)))
  · rw [← hh, ← ht]
    exact (Relation.ReflTransGen.single (splitAdj_head_mid I e)).trans
      (Relation.ReflTransGen.single (splitAdj_symm I (splitAdj_tail_mid I e)))

private lemma splitGraph_map_conn (I : BlockInstance) (hG : I.G.Connected) (u v : Fin I.n) :
    Relation.ReflTransGen (splitGraph I.G).Adj (Fin.castAdd I.m u) (Fin.castAdd I.m v) := by
  have h := hG u v
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.trans (splitGraph_adj_map I hbc)

-- Sketch: split graph is connected: every midpoint is adjacent to `tail e`, and an original
-- edge `e` gives a path tail e – mid e – head e, so original connectivity transfers
-- (`Relation.ReflTransGen` induction).
theorem splitGraph_connected (hG : I.G.Connected) : (splitGraph I.G).Connected := by
  intro x y
  have hsymm : ∀ {a b : Fin (I.n + I.m)},
      Relation.ReflTransGen (splitGraph I.G).Adj a b →
        Relation.ReflTransGen (splitGraph I.G).Adj b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
        exact (Relation.ReflTransGen.single (splitAdj_symm I hbc)).trans ih
  by_cases hn : I.n = 0
  · refine Fin.addCases (motive := fun x =>
      Relation.ReflTransGen (splitGraph I.G).Adj x y) ?_ ?_ x
    · intro u
      exact Fin.elim0 (hn ▸ u)
    · intro e
      exact Fin.elim0 (hn ▸ I.G.tail e)
  · have hnpos : 0 < I.n := Nat.pos_of_ne_zero hn
    let v0 : Fin I.n := ⟨0, hnpos⟩
    have hto : ∀ z : Fin (I.n + I.m),
        Relation.ReflTransGen (splitGraph I.G).Adj z (Fin.castAdd I.m v0) := by
      intro z
      refine Fin.addCases (motive := fun z =>
        Relation.ReflTransGen (splitGraph I.G).Adj z (Fin.castAdd I.m v0)) ?_ ?_ z
      · intro u
        exact splitGraph_map_conn I hG u v0
      · intro e
        have hadj : (splitGraph I.G).Adj (Fin.natAdd I.n e)
            (Fin.castAdd I.m (I.G.tail e)) := splitAdj_symm I (splitAdj_tail_mid I e)
        exact (Relation.ReflTransGen.single hadj).trans
          (splitGraph_map_conn I hG (I.G.tail e) v0)
    exact (hto x).trans (hsymm (hto y))

private lemma wnorm_eq (I : BlockInstance) (X : I.Coord → ℝ) (y : I.Row → ℝ) :
    wnorm I X y =
      (∑ e : Fin I.m, |X (.inl e) * I.AT y (.inl e)|) +
      (∑ e : Fin I.m, |X (.inr (.inl e)) * I.AT y (.inr (.inl e))|) +
      (∑ j : Fin I.J, |X (.inr (.inr j)) * I.AT y (.inr (.inr j))|) := by
  unfold wnorm
  simp only [Fintype.sum_sum_type]
  ring

private lemma AT_add (I : BlockInstance) (u v : I.Row → ℝ) :
    I.AT (fun row => u row + v row) = fun i => I.AT u i + I.AT v i := by
  funext i
  rcases i with e | e | j
  · simp only [BlockInstance.AT]
    ring
  · simp only [BlockInstance.AT]
  · simp only [BlockInstance.AT]

-- Sketch (paper L4.1): Let λ = y on load rows and r = y − loadPrice λ (zero load rows).
-- `Aᵀ r` = `Aᵀ y + (coeff e · λ_{group e})` on flows, `Aᵀ y` on slacks, `0` on loads
-- (unfold AT, loadPrice). Apply `Gen.CutCoords.exists_cut_coordinates` on the split graph
-- (connected: splitGraph_connected; weights f, s > 0 from hX) to `P := potOf r`: get c, yc
-- with `P = c + Σ (yc/W) 1_C` and `Σ|yc| ≤ q Σ_halves w |ΔP|`. By AT_eq_grad (r has zero load
-- rows): `Σ_halves w|ΔP| = Σ_e f_e |Aᵀr_e| + s_e |Aᵀr_s| ≤ wnorm y + Σ_e f_e a_e |λ_{group e}|
-- = wnorm y + Σ_j (P f)_j |λ_j| ≤ wnorm y + 3 Σ_j z_j |λ_j| ≤ 4 wnorm y` (since z_j |λ_j| is the
-- load term of wnorm: AT y at load j is λ_j). Load coefficients yl_j := 4 z_j λ_j with
-- Σ|yl| ≤ 4 wnorm y. Then `AT (Qmap yc yl) = AT (priceOf (P − c)) + AT (loadPrice λ) =
-- AT r + AT(loadPrice λ) = AT y` (AT_priceOf; AT linear: prove `AT_add` by unfolding).
/-- **Paper Lemma 4.1, Eq. (4)**: every price vector is represented with cost
`≤ (4 + 4q) ‖W Aᵀ y‖₁`. -/
theorem price_rep (hG : I.G.Connected) {X : I.Coord → ℝ} (hX : I.Pos X)
    (hPz : ∀ j, I.P (I.flowOf X) j ≤ 3 * I.loadOf X j)
    {𝒞 : List (Finset (Fin (I.n + I.m)))} {q : ℝ} (hq : 0 ≤ q)
    (hcover : ∀ u, ({u} : Finset (Fin (I.n + I.m))) ∈ 𝒞)
    (h𝒞 : Gen.CutCoords.CongestionGuarantee (splitGraph I.G) (splitWeights I X) 𝒞 q)
    (y : I.Row → ℝ) :
    ∃ (yc : Fin 𝒞.length → ℝ) (yl : Fin I.J → ℝ),
      I.AT (Qmap I X 𝒞 yc yl) = I.AT y ∧
        ∑ k, |yc k| + ∑ j, |yl j| ≤ (4 + 4 * q) * wnorm I X y := by
  let lam : Fin I.J → ℝ := fun j => y (.inr (.inr j))
  let r : I.Row → ℝ := fun row => y row - loadPrice I lam row
  have hr_bal : ∀ v : Fin I.n, r (.inl v) = y (.inl v) := by
    intro v; simp [r, loadPrice]
  have hr_cap : ∀ e : Fin I.m, r (.inr (.inl e)) = y (.inr (.inl e)) := by
    intro e; simp [r, loadPrice]
  have hr_load_zero : ∀ j : Fin I.J, r (.inr (.inr j)) = 0 := by
    intro j; simp [r, loadPrice, lam]
  have hswpos : ∀ e : Fin (I.m + I.m), 0 < splitWeights I X e := by
    intro e
    refine Fin.addCases (motive := fun e => 0 < splitWeights I X e) ?_ ?_ e
    · intro i
      simp only [splitWeights, Fin.addCases_left, BlockInstance.flowOf]
      exact hX (.inl i)
    · intro i
      simp only [splitWeights, Fin.addCases_right, BlockInstance.slackOf]
      exact hX (.inr (.inl i))
  obtain ⟨c, yc, hrepr, hyc_bound0⟩ :=
    Gen.CutCoords.exists_cut_coordinates (splitGraph I.G) (splitWeights I X) 𝒞 q
      (splitGraph_connected hG) hswpos hcover h𝒞 (potOf I r)
  let P' : Fin (I.n + I.m) → ℝ := fun u =>
    ∑ k : Fin 𝒞.length,
      yc k / (splitGraph I.G).boundary (splitWeights I X) (𝒞.get k) *
        ind I (𝒞.get k) u
  let yl : Fin I.J → ℝ := fun j => 4 * I.loadOf X j * lam j
  let lamY : Fin I.J → ℝ := fun j => yl j / (4 * I.loadOf X j)
  have hlamY : lamY = lam := by
    funext j
    have hz : I.loadOf X j ≠ 0 := ne_of_gt (hX (.inr (.inr j)))
    simp only [lamY, yl]
    field_simp
  let E : ℝ := ∑ e : Fin I.m, I.flowOf X e * (I.coeff e * |lam (I.group e)|)
  let L : ℝ := ∑ j : Fin I.J, I.loadOf X j * |lam j|
  let F : ℝ := ∑ e : Fin I.m, |X (.inl e) * I.AT y (.inl e)|
  let S : ℝ := ∑ e : Fin I.m, |X (.inr (.inl e)) * I.AT y (.inr (.inl e))|
  let Lterm : ℝ := ∑ j : Fin I.J, |X (.inr (.inr j)) * I.AT y (.inr (.inr j))|
  have hsplit_sum :
      (∑ e : Fin (I.m + I.m), splitWeights I X e *
        |(splitGraph I.G).grad (potOf I r) e|)
      = (∑ e : Fin I.m, I.flowOf X e * |I.AT r (.inl e)|) +
        (∑ e : Fin I.m, I.slackOf X e * |I.AT r (.inr (.inl e))|) := by
    rw [Fin.sum_univ_add]
    congr 1
    · apply Finset.sum_congr rfl
      intro e _
      have hsw : splitWeights I X (Fin.castAdd I.m e) = I.flowOf X e := by
        simp only [splitWeights, Fin.addCases_left, BlockInstance.flowOf]
      have hg : (splitGraph I.G).grad (potOf I r) (Fin.castAdd I.m e)
          = I.AT r (.inl e) := by
        have h := (AT_eq_grad r e).1
        rw [h, hr_load_zero (I.group e)]
        ring
      rw [hsw, hg]
    · apply Finset.sum_congr rfl
      intro e _
      have hsw : splitWeights I X (Fin.natAdd I.m e) = I.slackOf X e := by
        simp only [splitWeights, Fin.addCases_right, BlockInstance.slackOf]
      have hg : (splitGraph I.G).grad (potOf I r) (Fin.natAdd I.m e)
          = I.AT r (.inr (.inl e)) := (AT_eq_grad r e).2.symm
      rw [hsw, hg]
  have hAT_r_f (e : Fin I.m) :
      I.AT r (.inl e) = I.AT y (.inl e) + I.coeff e * lam (I.group e) := by
    simp only [BlockInstance.AT, hr_bal, hr_cap, hr_load_zero, zero_mul, sub_zero]
    ring
  have hAT_r_s (e : Fin I.m) :
      I.AT r (.inr (.inl e)) = I.AT y (.inr (.inl e)) := by
    simp only [BlockInstance.AT, hr_cap]
  have hbound_flow (e : Fin I.m) :
      I.flowOf X e * |I.AT r (.inl e)|
        ≤ |I.flowOf X e * I.AT y (.inl e)| +
          I.flowOf X e * (I.coeff e * |lam (I.group e)|) := by
    rw [hAT_r_f e]
    have hfpos : 0 < I.flowOf X e := hX (.inl e)
    calc
      I.flowOf X e * |I.AT y (.inl e) + I.coeff e * lam (I.group e)|
          = |I.flowOf X e * (I.AT y (.inl e) + I.coeff e * lam (I.group e))| := by
            rw [abs_mul, abs_of_pos hfpos]
      _ = |I.flowOf X e * I.AT y (.inl e) +
            I.flowOf X e * (I.coeff e * lam (I.group e))| := by
            congr 1; ring
      _ ≤ |I.flowOf X e * I.AT y (.inl e)| +
            |I.flowOf X e * (I.coeff e * lam (I.group e))| := abs_add_le _ _
      _ = |I.flowOf X e * I.AT y (.inl e)| +
            I.flowOf X e * (I.coeff e * |lam (I.group e)|) := by
            congr 1
            rw [show I.flowOf X e * (I.coeff e * lam (I.group e))
                = (I.flowOf X e * I.coeff e) * lam (I.group e) by ring]
            rw [abs_mul, abs_of_pos (mul_pos hfpos (I.coeff_pos e))]
            ring
  have hE_eq : E = ∑ j : Fin I.J, I.P (I.flowOf X) j * |lam j| := by
    simp only [E, BlockInstance.P, Finset.sum_mul, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_eq_single (I.group e)]
    · simp only [if_true]
      ring
    · intro j _ hne
      have hne' : I.group e ≠ j := fun h => hne h.symm
      simp [hne']
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hE_le : E ≤ 3 * L := by
    calc
      E = ∑ j : Fin I.J, I.P (I.flowOf X) j * |lam j| := hE_eq
      _ ≤ ∑ j : Fin I.J, (3 * I.loadOf X j) * |lam j| := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_right (hPz j) (abs_nonneg _)
      _ = 3 * L := by
        simp only [L]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
  have hL_term : L = Lterm := by
    apply Finset.sum_congr rfl
    intro j _
    have hz : 0 < I.loadOf X j := hX (.inr (.inr j))
    have hATload : I.AT y (.inr (.inr j)) = lam j := by
      simp [BlockInstance.AT, lam]
    have hXeq : X (.inr (.inr j)) = I.loadOf X j := rfl
    rw [hXeq, hATload, abs_mul, abs_of_pos hz]
  have hwnorm_eq : wnorm I X y = F + S + Lterm := by
    rw [wnorm_eq]
  have hL_le_wnorm : L ≤ wnorm I X y := by
    rw [hwnorm_eq, hL_term]
    have hFnonneg : 0 ≤ F := Finset.sum_nonneg (fun e _ => abs_nonneg _)
    have hSnonneg : 0 ≤ S := Finset.sum_nonneg (fun e _ => abs_nonneg _)
    have hLnonneg : 0 ≤ Lterm := Finset.sum_nonneg (fun j _ => abs_nonneg _)
    linarith
  have hflow_le : (∑ e : Fin I.m, I.flowOf X e * |I.AT r (.inl e)|) ≤ F + E := by
    calc
      (∑ e : Fin I.m, I.flowOf X e * |I.AT r (.inl e)|)
          ≤ ∑ e : Fin I.m, (|I.flowOf X e * I.AT y (.inl e)| +
              I.flowOf X e * (I.coeff e * |lam (I.group e)|)) :=
            Finset.sum_le_sum (fun e _ => hbound_flow e)
      _ = (∑ e : Fin I.m, |I.flowOf X e * I.AT y (.inl e)|) + E := by
            rw [Finset.sum_add_distrib]
      _ = F + E := by rfl
  have hslack_eq : (∑ e : Fin I.m, I.slackOf X e * |I.AT r (.inr (.inl e))|) = S := by
    apply Finset.sum_congr rfl
    intro e _
    rw [hAT_r_s e]
    have hspos : 0 < I.slackOf X e := hX (.inr (.inl e))
    change I.slackOf X e * |I.AT y (.inr (.inl e))|
        = |I.slackOf X e * I.AT y (.inr (.inl e))|
    rw [abs_mul, abs_of_pos hspos]
  have hsum_halves_le :
      (∑ e : Fin (I.m + I.m), splitWeights I X e *
        |(splitGraph I.G).grad (potOf I r) e|) ≤ 4 * wnorm I X y := by
    rw [hsplit_sum]
    have hsum_le : (∑ e : Fin I.m, I.flowOf X e * |I.AT r (.inl e)|) +
        (∑ e : Fin I.m, I.slackOf X e * |I.AT r (.inr (.inl e))|) ≤ F + S + E := by
      rw [hslack_eq]
      linarith [hflow_le]
    have hFS_le : F + S ≤ wnorm I X y := by
      rw [hwnorm_eq]
      have hLnonneg : 0 ≤ Lterm := Finset.sum_nonneg (fun j _ => abs_nonneg _)
      linarith
    calc
      (∑ e : Fin I.m, I.flowOf X e * |I.AT r (.inl e)|) +
          (∑ e : Fin I.m, I.slackOf X e * |I.AT r (.inr (.inl e))|)
          ≤ F + S + E := hsum_le
      _ ≤ wnorm I X y + E := by linarith
      _ ≤ wnorm I X y + 3 * L := by linarith [hE_le]
      _ ≤ wnorm I X y + 3 * wnorm I X y := by
            have h3 : 3 * L ≤ 3 * wnorm I X y :=
              mul_le_mul_of_nonneg_left hL_le_wnorm (by norm_num)
            linarith
      _ = 4 * wnorm I X y := by ring
  have hyc_bound : ∑ k, |yc k| ≤ 4 * q * wnorm I X y := by
    calc
      ∑ k, |yc k| ≤ q * (∑ e : Fin (I.m + I.m), splitWeights I X e *
          |(splitGraph I.G).grad (potOf I r) e|) := hyc_bound0
      _ ≤ q * (4 * wnorm I X y) :=
          mul_le_mul_of_nonneg_left hsum_halves_le hq
      _ = 4 * q * wnorm I X y := by ring
  have hyl_bound : ∑ j, |yl j| ≤ 4 * wnorm I X y := by
    have hyl_eq : (∑ j, |yl j|) = 4 * L := by
      calc
        ∑ j, |yl j| = ∑ j : Fin I.J, 4 * (I.loadOf X j * |lam j|) := by
          apply Finset.sum_congr rfl
          intro j _
          have hz : 0 < I.loadOf X j := hX (.inr (.inr j))
          simp only [yl]
          rw [show 4 * I.loadOf X j * lam j = (4 * I.loadOf X j) * lam j by ring]
          rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * I.loadOf X j)]
          ring
        _ = 4 * L := by
          simp only [L]
          rw [Finset.mul_sum]
    rw [hyl_eq]
    exact mul_le_mul_of_nonneg_left hL_le_wnorm (by norm_num)
  have hfun : (fun u => c + P' u) = potOf I r := by
    funext u
    rw [hrepr u]
    congr 1
  have hpriceP'_pot : I.AT (priceOf I P') = I.AT (priceOf I (potOf I r)) := by
    calc
      I.AT (priceOf I P') = I.AT (priceOf I (fun u => c + P' u)) :=
        (AT_priceOf P' c).2.2.2.symm
      _ = I.AT (priceOf I (potOf I r)) := by rw [hfun]
  have hAT_pricepot_r : I.AT (priceOf I (potOf I r)) = I.AT r := by
    have hATpot := AT_priceOf (potOf I r) 0
    funext i
    rcases i with e | e | j
    · rw [hATpot.1 e]
      have h := (AT_eq_grad r e).1
      rw [h, hr_load_zero (I.group e)]
      ring
    · rw [hATpot.2.1 e]
      exact (AT_eq_grad r e).2.symm
    · rw [hATpot.2.2.1 j]
      simp only [BlockInstance.AT, hr_load_zero]
  have hy_decomp : y = fun row => r row + loadPrice I lam row := by
    funext row
    simp only [r]
    ring
  have hAT_y_decomp : I.AT y =
      fun i => I.AT r i + I.AT (loadPrice I lam) i := by
    rw [hy_decomp, AT_add]
  have hAT_final : I.AT (Qmap I X 𝒞 yc yl) = I.AT y := by
    calc
      I.AT (Qmap I X 𝒞 yc yl)
          = fun i => I.AT (priceOf I P') i +
              I.AT (loadPrice I lamY) i := by
            have hQ : Qmap I X 𝒞 yc yl =
                fun row => priceOf I P' row + loadPrice I lamY row := rfl
            rw [hQ, AT_add]
      _ = fun i => I.AT (priceOf I (potOf I r)) i +
              I.AT (loadPrice I lam) i := by
            rw [hpriceP'_pot]
            have hlp : loadPrice I lamY = loadPrice I lam := by rw [hlamY]
            rw [hlp]
      _ = fun i => I.AT r i + I.AT (loadPrice I lam) i := by
            rw [hAT_pricepot_r]
      _ = I.AT y := hAT_y_decomp.symm
  refine ⟨yc, yl, hAT_final, ?_⟩
  calc
    ∑ k, |yc k| + ∑ j, |yl j|
        ≤ 4 * q * wnorm I X y + 4 * wnorm I X y :=
          add_le_add hyc_bound hyl_bound
    _ = (4 + 4 * q) * wnorm I X y := by ring

private lemma abs_ind_sub_ind_div (I : BlockInstance) (S : Finset (Fin (I.n + I.m)))
    (t h : Fin (I.n + I.m)) {W : ℝ} (hW : 0 < W) :
    |(ind I S h - ind I S t) / W|
      = if ((t ∈ S ∧ h ∉ S) ∨ (t ∉ S ∧ h ∈ S)) then 1 / W else 0 := by
  unfold ind
  by_cases ht : t ∈ S <;> by_cases hh : h ∈ S <;>
    simp [ht, hh, abs_div, abs_of_pos hW]

-- Sketch: AT_priceOf: the column `X_i (AT (priceOf (1_C / W)))_i` is `w_h · (ΔP on half h)`
-- for the half h of coordinate i, and ΔP = ±1/W on halves crossing C, 0 otherwise; summing
-- |·| gives Σ_{crossing} w_h / W = 1 (W = boundary weight; if W = 0 everything is 0).
/-- Column bound for a cut column of `M = W Aᵀ Q`. -/
theorem col_cut (X : I.Coord → ℝ) (hX : I.Pos X) (S : Finset (Fin (I.n + I.m))) :
    wnorm I X (priceOf I (fun u => ind I S u /
      (splitGraph I.G).boundary (splitWeights I X) S)) ≤ 1 := by
  set W : ℝ := (splitGraph I.G).boundary (splitWeights I X) S with hWdef
  let P : Fin (I.n + I.m) → ℝ := fun u => ind I S u / W
  change wnorm I X (priceOf I P) ≤ 1
  have hswpos : ∀ e : Fin (I.m + I.m), 0 < splitWeights I X e := by
    intro e
    refine Fin.addCases (motive := fun e => 0 < splitWeights I X e) ?_ ?_ e
    · intro i
      simp only [splitWeights, Fin.addCases_left, BlockInstance.flowOf]
      exact hX (.inl i)
    · intro i
      simp only [splitWeights, Fin.addCases_right, BlockInstance.slackOf]
      exact hX (.inr (.inl i))
  have hsw_left (e : Fin I.m) : splitWeights I X (Fin.castAdd I.m e) = X (.inl e) := by
    simp only [splitWeights, Fin.addCases_left, BlockInstance.flowOf]
  have hsw_right (e : Fin I.m) :
      splitWeights I X (Fin.natAdd I.m e) = X (.inr (.inl e)) := by
    simp only [splitWeights, Fin.addCases_right, BlockInstance.slackOf]
  by_cases hW : W = 0
  · have hPzero : P = fun _ => 0 := by
      funext u
      simp [P, hW]
    change wnorm I X (priceOf I P) ≤ 1
    rw [hPzero]
    simp [wnorm, priceOf, BlockInstance.AT]
  · have hWnonneg : 0 ≤ W := by
      rw [hWdef]
      unfold Digraph.boundary
      apply Finset.sum_nonneg
      intro e _
      by_cases hc : (splitGraph I.G).Crosses S e
      · simp only [if_pos hc]
        exact le_of_lt (hswpos e)
      · simp only [if_neg hc, le_refl]
    have hWpos : 0 < W := lt_of_le_of_ne hWnonneg (Ne.symm hW)
    have hAT := AT_priceOf P 0
    have hflow : (∑ e : Fin I.m, |X (.inl e) * I.AT (priceOf I P) (.inl e)|)
        = (∑ e : Fin I.m,
            if (splitGraph I.G).Crosses S (Fin.castAdd I.m e) then
              splitWeights I X (Fin.castAdd I.m e) else 0) * (1 / W) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      rw [hAT.1 e]
      have hgrad : (splitGraph I.G).grad P (Fin.castAdd I.m e)
          = (ind I S (Fin.natAdd I.n e) - ind I S (Fin.castAdd I.m (I.G.tail e))) / W := by
        simp only [Digraph.grad, P, splitGraph, Fin.addCases_left, Fin.addCases_right]
        ring
      rw [hgrad, abs_mul, abs_of_pos (hX (.inl e))]
      rw [abs_ind_sub_ind_div I S (Fin.castAdd I.m (I.G.tail e)) (Fin.natAdd I.n e) hWpos]
      have hcond : ((Fin.castAdd I.m (I.G.tail e) ∈ S ∧ Fin.natAdd I.n e ∉ S) ∨
          (Fin.castAdd I.m (I.G.tail e) ∉ S ∧ Fin.natAdd I.n e ∈ S)) ↔
          (splitGraph I.G).Crosses S (Fin.castAdd I.m e) := by
        simp only [Digraph.Crosses, splitGraph, Fin.addCases_left, Fin.addCases_right]
      rw [if_congr hcond rfl rfl, ← hsw_left e]
      by_cases hc : (splitGraph I.G).Crosses S (Fin.castAdd I.m e) <;> simp [hc]
    have hslack : (∑ e : Fin I.m,
        |X (.inr (.inl e)) * I.AT (priceOf I P) (.inr (.inl e))|)
        = (∑ e : Fin I.m,
            if (splitGraph I.G).Crosses S (Fin.natAdd I.m e) then
              splitWeights I X (Fin.natAdd I.m e) else 0) * (1 / W) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      rw [hAT.2.1 e]
      have hgrad : (splitGraph I.G).grad P (Fin.natAdd I.m e)
          = (ind I S (Fin.natAdd I.n e) - ind I S (Fin.castAdd I.m (I.G.head e))) / W := by
        simp only [Digraph.grad, P, splitGraph, Fin.addCases_left, Fin.addCases_right]
        ring
      rw [hgrad, abs_mul, abs_of_pos (hX (.inr (.inl e)))]
      rw [abs_ind_sub_ind_div I S (Fin.castAdd I.m (I.G.head e)) (Fin.natAdd I.n e) hWpos]
      have hcond : ((Fin.castAdd I.m (I.G.head e) ∈ S ∧ Fin.natAdd I.n e ∉ S) ∨
          (Fin.castAdd I.m (I.G.head e) ∉ S ∧ Fin.natAdd I.n e ∈ S)) ↔
          (splitGraph I.G).Crosses S (Fin.natAdd I.m e) := by
        simp only [Digraph.Crosses, splitGraph, Fin.addCases_left, Fin.addCases_right]
      rw [if_congr hcond rfl rfl, ← hsw_right e]
      by_cases hc : (splitGraph I.G).Crosses S (Fin.natAdd I.m e) <;> simp [hc]
    have hload : (∑ j : Fin I.J,
        |X (.inr (.inr j)) * I.AT (priceOf I P) (.inr (.inr j))|) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [hAT.2.2.1 j]
      simp
    let A : ℝ := ∑ e : Fin I.m,
      if (splitGraph I.G).Crosses S (Fin.castAdd I.m e) then
        splitWeights I X (Fin.castAdd I.m e) else 0
    let B : ℝ := ∑ e : Fin I.m,
      if (splitGraph I.G).Crosses S (Fin.natAdd I.m e) then
        splitWeights I X (Fin.natAdd I.m e) else 0
    have hbound : W = A + B := by
      rw [hWdef]
      unfold Digraph.boundary
      rw [Fin.sum_univ_add]
    have hinv : W * (1 / W) = 1 := by
      field_simp
    rw [wnorm_eq, hflow, hslack, hload]
    change A * (1 / W) + B * (1 / W) + 0 ≤ 1
    have hAB : A + B = W := hbound.symm
    calc
      A * (1 / W) + B * (1 / W) + 0 = (A + B) * (1 / W) := by ring
      _ = W * (1 / W) := by rw [hAB]
      _ = 1 := hinv
      _ ≤ 1 := le_refl 1

-- Sketch: `AT (loadPrice (e_j/(4z_j)))`: load coordinate j: 1/(4 z_j), times X_z = z_j gives
-- 1/4; flow coordinates e in group j: −a_e/(4 z_j), times f_e; sum Σ a_e f_e/(4z_j) =
-- (P f)_j/(4 z_j) ≤ 3/4. All other coordinates 0. Total ≤ 1.
/-- Column bound for a load column of `M = W Aᵀ Q` (uses `P f ≤ 3 z`). -/
theorem col_load {X : I.Coord → ℝ} (hX : I.Pos X)
    (hPz : ∀ j, I.P (I.flowOf X) j ≤ 3 * I.loadOf X j) (j : Fin I.J) :
    wnorm I X (loadPrice I (fun j' => if j' = j then 1 / (4 * I.loadOf X j) else 0)) ≤ 1 := by
  set z : ℝ := I.loadOf X j with hz
  have hzpos : 0 < z := by
    rw [hz]; exact hX (.inr (.inr j))
  let lam : Fin I.J → ℝ := fun j' => if j' = j then 1 / (4 * z) else 0
  have hflow : (∑ e : Fin I.m, |X (.inl e) * I.AT (loadPrice I lam) (.inl e)|)
      = I.P (I.flowOf X) j / (4 * z) := by
    simp only [BlockInstance.P, Finset.sum_div, Finset.sum_filter, BlockInstance.flowOf]
    apply Finset.sum_congr rfl
    intro e _
    have hAT : I.AT (loadPrice I lam) (.inl e) = -I.coeff e * lam (I.group e) := by
      simp [BlockInstance.AT, loadPrice]
    rw [hAT]
    by_cases hg : I.group e = j
    · simp only [lam, if_pos hg]
      have harg : X (.inl e) * (-I.coeff e * (1 / (4 * z)))
          = -(I.coeff e * X (.inl e) / (4 * z)) := by
        rw [div_eq_mul_inv]
        ring
      have hnonneg : 0 ≤ I.coeff e * X (.inl e) / (4 * z) := by
        apply div_nonneg (mul_nonneg (le_of_lt (I.coeff_pos e)) (le_of_lt (hX (.inl e))))
        positivity
      rw [harg, abs_neg, abs_of_nonneg hnonneg]
    · simp [lam, hg]
  have hslack : (∑ e : Fin I.m,
      |X (.inr (.inl e)) * I.AT (loadPrice I lam) (.inr (.inl e))|) = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    simp [BlockInstance.AT, loadPrice]
  have hload : (∑ j' : Fin I.J,
      |X (.inr (.inr j')) * I.AT (loadPrice I lam) (.inr (.inr j'))|) = 1 / 4 := by
    rw [Finset.sum_eq_single j]
    · have hATj : I.AT (loadPrice I lam) (.inr (.inr j)) = 1 / (4 * z) := by
        simp [BlockInstance.AT, loadPrice, lam]
      have hXz : X (.inr (.inr j)) = z := by simp [hz, BlockInstance.loadOf]
      rw [hATj, hXz]
      have hprod : z * (1 / (4 * z)) = 1 / 4 := by
        field_simp
      rw [hprod]
      norm_num
    · intro b _ hbj
      have hATb : I.AT (loadPrice I lam) (.inr (.inr b)) = 0 := by
        simp [BlockInstance.AT, loadPrice, lam, hbj]
      simp [hATb]
    · intro h
      exact absurd (Finset.mem_univ j) h
  rw [wnorm_eq, hflow, hslack, hload]
  have hPz' : I.P (I.flowOf X) j ≤ 3 * z := by simpa [hz] using hPz j
  have hPle : I.P (I.flowOf X) j / (4 * z) ≤ 3 / 4 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * z)]
    have hmul : (3 / 4 : ℝ) * (4 * z) = 3 * z := by ring
    rw [hmul]
    exact hPz'
  linarith

end BlockFlow.Ipm.PriceRep
