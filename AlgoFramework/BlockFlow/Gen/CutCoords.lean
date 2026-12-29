import Mathlib
import BlockFlow.Core.Graph

/-!
# Static cut coordinates from a congestion approximator (PLAN §3 G5, paper Eq. (4))

Let `G : Digraph n m` be a directed multigraph whose orientation we ignore, and
`w : Fin m → ℝ` positive edge weights. A *demand* is a function `d : Fin n → ℝ` with
`∑ d = 0`; a signed flow `f` routes `d` when `G.inflow f = d` (our convention: the net
inflow equals the demand). A *cut family* `𝒞 : List (Finset (Fin n))` together with a
factor `q` has the *approximator guarantee* (`CongestionGuarantee`) when, for every
zero-sum demand `d`, the cut inequalities `|d(C)| ≤ w(∂C)` on the sets `C ∈ 𝒞` already
force the same bound, scaled by `q`, on *every* vertex set `S`.

The main theorem (`exists_cut_coordinates`, paper Eq. (4), the half-page LP-duality
argument of the brief) says that on a connected graph with positive weights every
potential `P : Fin n → ℝ` has *cut coordinates*: a constant `c` and coefficients
`y : Fin 𝒞.length → ℝ` with

  `P = c • 1 + Σᵢ (yᵢ / w(∂Cᵢ)) • 1_{Cᵢ}`  and
  `Σᵢ |yᵢ| ≤ q · Σₑ wₑ · |P(head e) − P(tail e)|`,

provided `𝒞` contains every singleton (so every potential is representable). This is
existence only: no algorithm or work bound belongs here.
-/

namespace BlockFlow

namespace Gen

namespace CutCoords

open scoped BigOperators
open scoped Pointwise

variable {n m : ℕ}

/-- The demand of a vertex set: `d(S) = ∑_{v ∈ S} d v`. -/
def cutDemand (d : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ v ∈ S, d v

/-- A demand is zero-sum when its total over all vertices vanishes. -/
def ZeroSum (d : Fin n → ℝ) : Prop :=
  ∑ v, d v = 0

/-- The real indicator of a vertex set: `indicator S v = 1` iff `v ∈ S`, else `0`. -/
def indicator (S : Finset (Fin n)) : Fin n → ℝ :=
  fun v => if v ∈ S then 1 else 0

variable (G : Digraph n m)

/-- A signed flow `f` routes the demand `d` when its net inflow at every vertex equals
`d` (convention: `G.inflow f = d`). -/
def Routes (f : Fin m → ℝ) (d : Fin n → ℝ) : Prop :=
  G.inflow f = d

/-- The optimal congestion `opt d` of a demand `d` (contract §1): the infimum over signed
flows `f` routing `d` of `max_e |f e| / w e`. This module never needs max-flow/min-cut,
so this definition is provided only for reference; the approximator enters through
`CongestionGuarantee`. -/
noncomputable def opt (w : Fin m → ℝ) (d : Fin n → ℝ) : ℝ :=
  sInf { r : ℝ | ∃ f : Fin m → ℝ, Routes G f d ∧ ∀ e : Fin m, |f e| / w e ≤ r }

/-- The cut-to-cut form of a congestion approximator (PLAN G5): the family `𝒞` with
factor `q` certifies every cut `S`, in that any zero-sum demand `d` satisfying the cut
inequalities `|d(C)| ≤ w(∂C)` on all `C ∈ 𝒞` already satisfies `|d(S)| ≤ q · w(∂S)` for
*every* vertex set `S`. This is what an approximator delivers after one application of
max-flow/min-cut, and it keeps this module free of flows. -/
def CongestionGuarantee (w : Fin m → ℝ) (𝒞 : List (Finset (Fin n))) (q : ℝ) : Prop :=
  ∀ d : Fin n → ℝ, ZeroSum d →
    (∀ C : Finset (Fin n), C ∈ 𝒞 → |cutDemand d C| ≤ G.boundary w C) →
    ∀ S : Finset (Fin n), |cutDemand d S| ≤ q * G.boundary w S

/-- An adjacent pair on opposite sides of a cut yields an edge crossing the cut. -/
private lemma exists_crossing_of_adj (G : Digraph n m) {S : Finset (Fin n)} {u v : Fin n}
    (h : G.Adj u v) (hu : u ∈ S) (hv : v ∉ S) : ∃ e : Fin m, G.Crosses S e := by
  rcases h with ⟨e, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩
  · exact ⟨e, Or.inl ⟨by rw [ht]; exact hu, by rw [hh]; exact hv⟩⟩
  · exact ⟨e, Or.inr ⟨by rw [ht]; exact hv, by rw [hh]; exact hu⟩⟩

/-- A path whose endpoints lie on opposite sides of a cut uses an edge crossing the cut. -/
private lemma exists_crossing_of_reflTransGen_adj (G : Digraph n m) {S : Finset (Fin n)}
    {x y : Fin n} (hxy : Relation.ReflTransGen G.Adj x y) :
    x ∈ S → y ∉ S → ∃ e : Fin m, G.Crosses S e := by
  induction hxy with
  | refl =>
      intro hx hy
      exact absurd hx hy
  | @tail b c _ hbc ih =>
      intro hx hy
      by_cases hb : b ∈ S
      · exact exists_crossing_of_adj G hbc hb hy
      · exact ih hx hb

/-- In a connected graph with positive weights, every nonempty proper vertex set has
strictly positive boundary weight. -/
-- Sketch: Pick u ∈ S, v ∉ S; connectivity gives ReflTransGen Adj u v; exists_crossing_of_reflTransGen_adj gives a crossing edge e; boundary ≥ w e > 0 (`Finset.single_le_sum` with nonneg terms).
theorem boundary_pos_of_connected (w : Fin m → ℝ) (hconn : G.Connected)
    (hw : ∀ e, 0 < w e) {S : Finset (Fin n)} (hne : S.Nonempty) (hproper : S ≠ Finset.univ) :
    0 < G.boundary w S := by
  obtain ⟨x, hxS⟩ := hne
  have hnotuniv : ∃ y, y ∉ S := by
    by_contra h
    apply hproper
    apply Finset.eq_univ_of_forall
    intro y
    by_contra hy
    exact h ⟨y, hy⟩
  obtain ⟨y, hyS⟩ := hnotuniv
  obtain ⟨e, he⟩ := exists_crossing_of_reflTransGen_adj G (hconn x y) hxS hyS
  unfold Digraph.boundary
  refine Finset.sum_pos' ?_ ⟨e, Finset.mem_univ e, ?_⟩
  · intro e' _
    split_ifs with h
    · exact le_of_lt (hw e')
    · exact le_refl 0
  · rw [if_pos he]
    exact hw e

private lemma cutDemand_eq_sum_mul_indicator (d : Fin n → ℝ) (S : Finset (Fin n)) :
    cutDemand d S = ∑ v, d v * indicator S v := by
  unfold cutDemand indicator
  symm
  calc
    ∑ v, d v * (if v ∈ S then (1 : ℝ) else 0)
        = ∑ v, (if v ∈ S then d v else 0) := by
          apply Finset.sum_congr rfl
          intro v _
          by_cases hv : v ∈ S <;> simp [hv]
    _ = ∑ v ∈ S, d v := by
          simp [Finset.sum_ite_mem]

private lemma boundary_eq_sum_mul_cross (w : Fin m → ℝ) (S : Finset (Fin n)) :
    G.boundary w S = ∑ e, w e * (if G.Crosses S e then (1 : ℝ) else 0) := by
  unfold Digraph.boundary
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : G.Crosses S e <;> simp [h]

private lemma boundary_nonneg (w : Fin m → ℝ) (hw : ∀ e, 0 < w e)
    (S : Finset (Fin n)) : 0 ≤ G.boundary w S := by
  unfold Digraph.boundary
  apply Finset.sum_nonneg
  intro e _
  split_ifs
  · exact le_of_lt (hw e)
  · exact le_refl 0

private lemma cutDemand_eq_zero_of_boundary_eq_zero (w : Fin m → ℝ)
    (hconn : G.Connected) (hw : ∀ e, 0 < w e) {d : Fin n → ℝ} (hd : ZeroSum d)
    {C : Finset (Fin n)} (hC : G.boundary w C = 0) : cutDemand d C = 0 := by
  by_cases hne : C.Nonempty
  · by_cases hproper : C = Finset.univ
    · subst hproper
      simpa [cutDemand, ZeroSum] using hd
    · have hpos := boundary_pos_of_connected G w hconn hw hne hproper
      linarith
  · have hCempty : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst hCempty
    simp [cutDemand]

private lemma layer_cake_pointwise {k : ℕ} (hk : 0 < k) (a : Fin k ↪o ℝ) (r : Fin k) :
    a r = a ⟨0, hk⟩ + ∑ j : Fin (k - 1),
      (a ⟨j.val + 1, by omega⟩ - a ⟨j.val, by omega⟩) *
        (if (⟨j.val + 1, by omega⟩ : Fin k) ≤ r then (1 : ℝ) else 0) := by
  let f : ℕ → ℝ := fun i => if h : i < k then a ⟨i, h⟩ else 0
  have hf (i : ℕ) (hi : i < k) : f i = a ⟨i, hi⟩ := by
    simp [f, hi]
  let H : ℕ → ℝ := fun j => if j < r.val then (f (j + 1) - f j) else 0
  have hsum : ∑ j : Fin (k - 1),
      (a ⟨j.val + 1, by omega⟩ - a ⟨j.val, by omega⟩) *
        (if (⟨j.val + 1, by omega⟩ : Fin k) ≤ r then (1 : ℝ) else 0)
      = ∑ j ∈ Finset.range (k - 1), H j := by
    rw [← Fin.sum_univ_eq_sum_range H (k - 1)]
    apply Finset.sum_congr rfl
    intro j _
    have hjk1 : j.val < k - 1 := j.isLt
    have hjk : j.val < k := by omega
    have hj1k : j.val + 1 < k := by omega
    have hcond : ((⟨j.val + 1, hj1k⟩ : Fin k) ≤ r) ↔ (j.val < r.val) := by
      simp only [Fin.le_iff_val_le_val]
      omega
    simp only [H]
    rw [hf (j.val + 1) hj1k, hf j.val hjk]
    by_cases hjr : j.val < r.val
    · have hle : (⟨j.val + 1, hj1k⟩ : Fin k) ≤ r := hcond.mpr hjr
      simp [hjr, hle]
    · have hnle : ¬ ((⟨j.val + 1, hj1k⟩ : Fin k) ≤ r) := fun h => hjr (hcond.mp h)
      simp [hjr, hnle]
  have hfilter : (Finset.range (k - 1)).filter (fun j => j < r.val) = Finset.range r.val := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hsum2 : ∑ j ∈ Finset.range (k - 1), H j = a r - a ⟨0, hk⟩ := by
    calc
      ∑ j ∈ Finset.range (k - 1), H j
          = ∑ j ∈ (Finset.range (k - 1)).filter (fun j => j < r.val),
              (f (j + 1) - f j) := by
            rw [← Finset.sum_filter]
      _ = ∑ j ∈ Finset.range r.val, (f (j + 1) - f j) := by rw [hfilter]
      _ = f r.val - f 0 := Finset.sum_range_sub f r.val
      _ = a r - a ⟨0, hk⟩ := by rw [hf r.val r.isLt, hf 0 hk]
  rw [hsum, hsum2]
  ring

private lemma layer_cake_dual (w : Fin m → ℝ) (𝒞 : List (Finset (Fin n))) (q : ℝ)
    (hconn : G.Connected) (hw : ∀ e, 0 < w e)
    (h𝒞 : CongestionGuarantee G w 𝒞 q)
    {P : Fin n → ℝ} (hn : 0 < n) {d : Fin n → ℝ} (hd0 : ZeroSum d)
    (hcut : ∀ C : Finset (Fin n), C ∈ 𝒞 → |cutDemand d C| ≤ G.boundary w C) :
    ∑ v, d v * P v ≤ q * ∑ e, w e * |G.grad P e| := by
  let V : Finset ℝ := Finset.univ.image P
  have hVnonempty : V.Nonempty := by
    refine ⟨P ⟨0, hn⟩, ?_⟩
    simp [V]
  let k := V.card
  have hk : 0 < k := Finset.card_pos.mpr hVnonempty
  let e := V.orderIsoOfFin (rfl : V.card = k)
  let a : Fin k ↪o ℝ := V.orderEmbOfFin (rfl : V.card = k)
  let rank : Fin n → Fin k := fun v => e.symm ⟨P v, by simp [V]⟩
  have ha_rank (v : Fin n) : a (rank v) = P v := by
    simp [a, rank, e, Finset.orderEmbOfFin]
  let succI : Fin (k - 1) → Fin k := fun j => ⟨j.val + 1, by omega⟩
  let predI : Fin (k - 1) → Fin k := fun j => ⟨j.val, by omega⟩
  let coeff : Fin (k - 1) → ℝ := fun j => a (succI j) - a (predI j)
  let X : Fin (k - 1) → Finset (Fin n) :=
    fun j => Finset.univ.filter (fun v => a (succI j) ≤ P v)
  have hcoeff_pos (j : Fin (k - 1)) : 0 < coeff j := by
    unfold coeff
    apply sub_pos.mpr
    apply a.strictMono
    change (j.val : ℕ) < j.val + 1
    omega
  have hpoint (v : Fin n) :
      P v = a ⟨0, hk⟩ + ∑ j : Fin (k - 1), coeff j * indicator (X j) v := by
    rw [← ha_rank v]
    rw [layer_cake_pointwise hk a (rank v)]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp only [coeff, succI, predI, X, indicator, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← ha_rank v]
    by_cases hj : (⟨j.val + 1, by omega⟩ : Fin k) ≤ rank v
    · have hle : a ⟨j.val + 1, by omega⟩ ≤ a (rank v) := a.monotone hj
      simp [hj, hle]
    · have hnle : ¬ a ⟨j.val + 1, by omega⟩ ≤ a (rank v) := fun h =>
        hj (a.le_iff_le.mp h)
      simp [hj, hnle]
  have hsplit : ∑ v, d v * P v
      = a ⟨0, hk⟩ * (∑ v, d v)
        + ∑ j : Fin (k - 1), coeff j * cutDemand d (X j) := by
    simp_rw [hpoint]
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      ring
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [cutDemand_eq_sum_mul_indicator d (X j)]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      ring
  have hcutX (j : Fin (k - 1)) :
      cutDemand d (X j) ≤ q * G.boundary w (X j) := by
    calc
      cutDemand d (X j) ≤ |cutDemand d (X j)| := le_abs_self _
      _ ≤ q * G.boundary w (X j) := h𝒞 d hd0 hcut (X j)
  have hedge (edge : Fin m) :
      |G.grad P edge| = ∑ j : Fin (k - 1),
        coeff j * (if G.Crosses (X j) edge then (1 : ℝ) else 0) := by
    let s : Fin (k - 1) → ℝ := fun j =>
      indicator (X j) (G.head edge) - indicator (X j) (G.tail edge)
    have hgrad_eq : G.grad P edge = ∑ j : Fin (k - 1), coeff j * s j := by
      unfold Digraph.grad
      rw [hpoint (G.head edge), hpoint (G.tail edge)]
      rw [add_sub_add_left_eq_sub]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_sub]
    have hsabs (j : Fin (k - 1)) :
        |s j| = if G.Crosses (X j) edge then (1 : ℝ) else 0 := by
      unfold s indicator Digraph.Crosses
      by_cases hh : G.head edge ∈ X j <;>
        by_cases ht : G.tail edge ∈ X j <;> simp [hh, ht]
    have hstep : |G.grad P edge|
        = ∑ j : Fin (k - 1), coeff j * |s j| := by
      rw [hgrad_eq]
      rcases le_total (P (G.head edge)) (P (G.tail edge)) with hle | hle
      · have hs_nonpos (j : Fin (k - 1)) : s j ≤ 0 := by
          unfold s indicator
          by_cases hh : G.head edge ∈ X j
          · have ht : G.tail edge ∈ X j := by
              simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
              exact le_trans hh hle
            simp [hh, ht]
          · by_cases ht : G.tail edge ∈ X j <;> simp [hh, ht]
        have hterm_nonpos (j : Fin (k - 1)) : coeff j * s j ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hcoeff_pos j)) (hs_nonpos j)
        have hsum_nonpos : ∑ j : Fin (k - 1), coeff j * s j ≤ 0 :=
          Finset.sum_nonpos (fun j _ => hterm_nonpos j)
        rw [abs_of_nonpos hsum_nonpos, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [abs_of_nonpos (hs_nonpos j)]
        ring
      · have hs_nonneg (j : Fin (k - 1)) : 0 ≤ s j := by
          unfold s indicator
          by_cases ht : G.tail edge ∈ X j
          · have hh : G.head edge ∈ X j := by
              simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
              exact le_trans ht hle
            simp [hh, ht]
          · by_cases hh : G.head edge ∈ X j <;> simp [hh, ht]
        have hterm_nonneg (j : Fin (k - 1)) : 0 ≤ coeff j * s j :=
          mul_nonneg (le_of_lt (hcoeff_pos j)) (hs_nonneg j)
        rw [Finset.abs_sum_of_nonneg (fun j _ => hterm_nonneg j)]
        apply Finset.sum_congr rfl
        intro j _
        rw [abs_of_nonneg (hs_nonneg j)]
    rw [hstep]
    apply Finset.sum_congr rfl
    intro j _
    rw [hsabs j]
  have hcoarea : ∑ j : Fin (k - 1), coeff j * G.boundary w (X j)
      = ∑ edge, w edge * |G.grad P edge| := by
    calc
      ∑ j : Fin (k - 1), coeff j * G.boundary w (X j)
          = ∑ j : Fin (k - 1), coeff j *
              ∑ edge, w edge * (if G.Crosses (X j) edge then (1 : ℝ) else 0) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [boundary_eq_sum_mul_cross]
      _ = ∑ j : Fin (k - 1), ∑ edge, coeff j *
              (w edge * (if G.Crosses (X j) edge then (1 : ℝ) else 0)) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [Finset.mul_sum]
      _ = ∑ edge, ∑ j : Fin (k - 1), coeff j *
              (w edge * (if G.Crosses (X j) edge then (1 : ℝ) else 0)) :=
            Finset.sum_comm
      _ = ∑ edge, w edge * |G.grad P edge| := by
            apply Finset.sum_congr rfl
            intro edge _
            rw [hedge edge]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
  calc
    ∑ v, d v * P v
        = ∑ j : Fin (k - 1), coeff j * cutDemand d (X j) := by
          have hd0' : ∑ v, d v = 0 := hd0
          rw [hsplit, hd0']
          simp
    _ ≤ ∑ j : Fin (k - 1), coeff j * (q * G.boundary w (X j)) := by
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_left (hcutX j) (le_of_lt (hcoeff_pos j))
    _ = q * ∑ j : Fin (k - 1), coeff j * G.boundary w (X j) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
    _ = q * ∑ edge, w edge * |G.grad P edge| := by rw [hcoarea]

/-- Static cut coordinates (paper Eq. (4), [Wic26 L3.2]). Under connectivity, positive
weights and the approximator guarantee, and provided `𝒞` contains every singleton (so a
representation exists at all), each potential `P` is a constant plus a combination of the
cut indicators with bounded coefficients: there are `c : ℝ` and `y : Fin 𝒞.length → ℝ`
with `P = c • 1 + Σᵢ (yᵢ / w(∂Cᵢ)) • 1_{Cᵢ}` and
`Σᵢ |yᵢ| ≤ q · Σₑ wₑ · |P(head e) − P(tail e)|`. Existence only. -/
-- Sketch: Let B = q · Σ_e w e |grad P e|, u_i = indicator C_i / w(∂C_i) (zero if the boundary is 0). Goal: P ∈ K := {c • 1 + Σ_i y_i • u_i | Σ|y_i| ≤ B}. (1) Layer-cake lemma (prove separately): for every zero-sum d satisfying the cut inequalities on 𝒞, Σ_v d v · P v ≤ B. Proof: sort the distinct values p_1 < … < p_k of P (use `Finset.image P univ` and induction on its card, or induct on the number of distinct values); P = p_1 • 1 + Σ_j (p_j − p_{j−1}) • indicator X_j with X_j = {v | p_j ≤ P v}; zero-sum kills the constant; |d(X_j)| ≤ q w(∂X_j) by the guarantee; Σ_j (p_j − p_{j−1}) w(∂X_j) = Σ_e w e |P(head e) − P(tail e)| (each edge is cut by exactly the levels between its endpoint values). An alternative to sorting: the coarea identity Σ_e w_e |P u − P v| = ∫ over thresholds t of w(∂{P ≥ t}), which needs integrals — prefer the finite sorted version. (2) Separation: K is closed and convex (image of the compact ℓ1 ball under a linear map, plus the line ℝ • 1; `IsCompact.add` with a closed subspace is closed, or show K = image of a closed set under a linear map of finite-dimensional spaces with compact ℓ1 part). If P ∉ K, `geometric_hahn_banach_point_closed` (Mathlib, Analysis/NormedSpace/HahnBanach/Separation) gives a continuous linear f with f P > sup_K f. Write f as d (coordinates). Since K contains c • 1 for all c, f 1 = 0, i.e. d is zero-sum. sup_K f = B · max_i |f u_i| = B · max_i |d(C_i)|/w(∂C_i) =: B · μ. If μ = 0, singletons give d v = 0 for all v (if w(∂{v}) > 0, which holds by boundary_pos_of_connected when n ≥ 2; n ≤ 1 is trivial), contradiction with f P > 0 ≥ … . Otherwise scale d by 1/μ: then |d(C_i)| ≤ w(∂C_i) on 𝒞 and Σ d·P > B, contradicting (1). The case n = 0 or n = 1 is trivial (P constant).
theorem exists_cut_coordinates (w : Fin m → ℝ) (𝒞 : List (Finset (Fin n))) (q : ℝ)
    (hconn : G.Connected) (hw : ∀ e, 0 < w e)
    (hcover : ∀ v : Fin n, ({v} : Finset (Fin n)) ∈ 𝒞)
    (h𝒞 : CongestionGuarantee G w 𝒞 q) (P : Fin n → ℝ) :
    ∃ c : ℝ, ∃ y : Fin 𝒞.length → ℝ,
      (∀ v : Fin n,
        P v = c + ∑ i : Fin 𝒞.length,
          (y i / G.boundary w (𝒞.get i)) * indicator (𝒞.get i) v) ∧
        ∑ i : Fin 𝒞.length, |y i| ≤ q * ∑ e, w e * |G.grad P e| := by
  by_cases hn2 : 2 ≤ n
  · -- main case n ≥ 2
    have hnpos : 0 < n := by omega
    let v0 : Fin n := ⟨0, hnpos⟩
    have hsing_proper : ∀ v : Fin n, ({v} : Finset (Fin n)) ≠ Finset.univ := by
      intro v h
      have hcard : ({v} : Finset (Fin n)).card = n := by
        rw [h, Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_singleton] at hcard
      omega
    let B : ℝ := q * ∑ e, w e * |G.grad P e|
    have hq_nonneg : 0 ≤ q := by
      have hcut0 : ∀ C : Finset (Fin n), C ∈ 𝒞 →
          |cutDemand (fun _ : Fin n => (0 : ℝ)) C| ≤ G.boundary w C := by
        intro C _
        simp [cutDemand, boundary_nonneg G w hw C]
      have hguar := h𝒞 (fun _ : Fin n => (0 : ℝ)) (by simp [ZeroSum]) hcut0
          ({v0} : Finset (Fin n))
      have hqb : 0 ≤ q * G.boundary w ({v0} : Finset (Fin n)) := by
        simpa [cutDemand] using hguar
      have hbpos : 0 < G.boundary w ({v0} : Finset (Fin n)) :=
        boundary_pos_of_connected G w hconn hw (Finset.singleton_nonempty v0)
          (hsing_proper v0)
      exact nonneg_of_mul_nonneg_left hqb hbpos
    have hsum_nonneg : 0 ≤ ∑ e, w e * |G.grad P e| := by
      apply Finset.sum_nonneg
      intro e _
      exact mul_nonneg (le_of_lt (hw e)) (abs_nonneg _)
    have hB_nonneg : 0 ≤ B := mul_nonneg hq_nonneg hsum_nonneg
    let k := 𝒞.length
    let u : Fin k → (Fin n → ℝ) := fun i =>
      (1 / G.boundary w (𝒞.get i)) • indicator (𝒞.get i)
    let Tlin : (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      ∑ i : Fin k, (LinearMap.proj i).smulRight (u i)
    have hTlin_apply (y : Fin k → ℝ) : Tlin y = ∑ i, y i • u i := by
      simp [Tlin]
    let ballSet : Set (Fin k → ℝ) := {y | ∑ i, |y i| ≤ B}
    let W : Set (Fin n → ℝ) := Set.range (fun c : ℝ => c • (1 : Fin n → ℝ))
    let K : Set (Fin n → ℝ) :=
      {Q : Fin n → ℝ | ∃ (c : ℝ) (y : Fin k → ℝ), Q = c • (1 : Fin n → ℝ) + Tlin y ∧ y ∈ ballSet}
    have hK_convex : Convex ℝ K := by
      rw [convex_iff_forall_pos]
      intro x hx y hy a b ha hb hab
      rcases hx with ⟨c1, y1, hx_eq, hy1⟩
      rcases hy with ⟨c2, y2, hy_eq, hy2⟩
      refine ⟨a * c1 + b * c2, a • y1 + b • y2, ?_, ?_⟩
      · rw [hx_eq, hy_eq]
        rw [smul_add, smul_add, smul_smul, smul_smul]
        rw [add_smul]
        rw [map_add, map_smul, map_smul]
        abel
      · change ∑ i, |(a • y1 + b • y2) i| ≤ B
        have h1 : ∀ i, |(a • y1 + b • y2) i| ≤ a * |y1 i| + b * |y2 i| := by
          intro i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          calc
            |a * y1 i + b * y2 i| ≤ |a * y1 i| + |b * y2 i| := abs_add_le _ _
            _ = a * |y1 i| + b * |y2 i| := by
                  rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
        have hy1' : ∑ i, |y1 i| ≤ B := hy1
        have hy2' : ∑ i, |y2 i| ≤ B := hy2
        calc
          ∑ i, |(a • y1 + b • y2) i|
              ≤ ∑ i, (a * |y1 i| + b * |y2 i|) :=
                Finset.sum_le_sum (fun i _ => h1 i)
          _ = a * (∑ i, |y1 i|) + b * (∑ i, |y2 i|) := by
                rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          _ ≤ a * B + b * B := by
                exact add_le_add (mul_le_mul_of_nonneg_left hy1' ha.le)
                  (mul_le_mul_of_nonneg_left hy2' hb.le)
          _ = B := by rw [← add_mul, hab, one_mul]
    have hK_closed : IsClosed K := by
      have hK_eq : K = W + (Tlin '' ballSet) := by
        ext Q
        constructor
        · rintro ⟨c, y, rfl, hy⟩
          refine ⟨c • (1 : Fin n → ℝ), ⟨c, rfl⟩, Tlin y, ⟨y, hy, rfl⟩, ?_⟩
          simp
        · rintro ⟨w, ⟨c, rfl⟩, z, ⟨y, hy, rfl⟩, hsum⟩
          refine ⟨c, y, ?_, hy⟩
          rw [← hsum]
      have hWclosed : IsClosed W := by
        have hWset : W = {Q : Fin n → ℝ | ∀ v : Fin n, Q v = Q v0} := by
          ext Q
          constructor
          · rintro ⟨c, rfl⟩
            intro v
            simp
          · intro hQ
            refine ⟨Q v0, ?_⟩
            ext v
            simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
            exact (hQ v).symm
        rw [hWset]
        have hset : {Q : Fin n → ℝ | ∀ v : Fin n, Q v = Q v0} =
            ⋂ v : Fin n, {Q : Fin n → ℝ | Q v = Q v0} := by
          ext Q
          simp
        rw [hset]
        exact isClosed_iInter (fun v =>
          isClosed_eq (f := fun Q : Fin n → ℝ => Q v) (g := fun Q => Q v0)
            (continuous_apply v) (continuous_apply v0))
      have hball_closed : IsClosed ballSet := by
        change IsClosed {y : Fin k → ℝ | ∑ i, |y i| ≤ B}
        exact isClosed_le
          (continuous_finsetSum _ (fun i _ => (continuous_apply i).abs))
          continuous_const
      have hball_compact : IsCompact ballSet := by
        have hpi : IsCompact (Set.univ.pi (fun _ : Fin k => Set.Icc (-B) B)) :=
          isCompact_univ_pi (fun _ => isCompact_Icc)
        refine hpi.of_isClosed_subset hball_closed ?_
        intro y hy
        have hy' : ∑ i, |y i| ≤ B := hy
        simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
        intro i
        have hle : |y i| ≤ ∑ j, |y j| :=
          Finset.single_le_sum (fun j _ => abs_nonneg (y j)) (Finset.mem_univ i)
        exact abs_le.mp (le_trans hle hy')
      have hT_cont : Continuous (fun y : Fin k → ℝ => Tlin y) :=
        Tlin.continuous_of_finiteDimensional
      have himage_compact : IsCompact (Tlin '' ballSet) :=
        hball_compact.image hT_cont
      rw [hK_eq]
      exact hWclosed.add_right_of_isCompact himage_compact
    have h0K : (0 : Fin n → ℝ) ∈ K := by
      refine ⟨0, 0, ?_, ?_⟩
      · simp [Tlin]
      · change ∑ i, |(0 : Fin k → ℝ) i| ≤ B
        simpa using hB_nonneg
    have hK_neg : ∀ Q ∈ K, -Q ∈ K := by
      rintro Q ⟨c, y, hQ, hy⟩
      refine ⟨-c, -y, ?_, ?_⟩
      · rw [hQ]
        simp only [hTlin_apply, neg_add, smul_neg, Pi.neg_apply, neg_smul,
          Finset.sum_neg_distrib]
      · change ∑ i, |(-y) i| ≤ B
        have hy' : ∑ i, |y i| ≤ B := hy
        simpa using hy' 
    have hPK : P ∈ K := by
      by_contra hnot
      obtain ⟨f, sep, hfP_lt, hfK_gt⟩ :=
        geometric_hahn_banach_point_closed hK_convex hK_closed hnot
      have hf1 : f (1 : Fin n → ℝ) = 0 := by
        by_contra hf1ne
        let cc : ℝ := (sep - 1) / f (1 : Fin n → ℝ)
        have hc_mem : cc • (1 : Fin n → ℝ) ∈ K := by
          refine ⟨cc, 0, ?_, ?_⟩
          · simp [Tlin]
          · change ∑ i, |(0 : Fin k → ℝ) i| ≤ B
            simpa using hB_nonneg
        have hsep_c := hfK_gt _ hc_mem
        have hval : f (cc • (1 : Fin n → ℝ)) = sep - 1 := by
          rw [map_smul, smul_eq_mul]
          dsimp [cc]
          field_simp [hf1ne]
        linarith
      let g : StrongDual ℝ (Fin n → ℝ) := -f
      have hg_apply (Q : Fin n → ℝ) : g Q = -f Q := by
        simp [g]
      have hgP_gt : -sep < g P := by
        rw [hg_apply]; linarith
      have hgb_lt : ∀ b ∈ K, g b < -sep := by
        intro b hb
        rw [hg_apply]
        linarith [hfK_gt b hb]
      have hsep_neg : sep < 0 := by
        simpa using hfK_gt 0 h0K
      let d : Fin n → ℝ := fun v => g (Pi.single v (1 : ℝ))
      have hg_eq (Q : Fin n → ℝ) : g Q = ∑ v, d v * Q v := by
        conv_lhs => rw [← Finset.univ_sum_single Q]
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro v _
        have hsingle : (Pi.single v (Q v) : Fin n → ℝ) =
            Q v • (Pi.single v (1 : ℝ)) := by
          ext u
          by_cases h : u = v <;> simp [Pi.single_apply, h]
        rw [hsingle, map_smul, smul_eq_mul]
        dsimp [d]
        ring
      have hd0 : ZeroSum d := by
        have h1 : g (1 : Fin n → ℝ) = 0 := by
          rw [hg_apply, hf1, neg_zero]
        have h2 := hg_eq (1 : Fin n → ℝ)
        rw [h1] at h2
        simp only [Pi.one_apply, mul_one] at h2
        exact h2.symm
      have hg_ind (S : Finset (Fin n)) :
          g (indicator S) = cutDemand d S := by
        rw [hg_eq (indicator S)]
        exact (cutDemand_eq_sum_mul_indicator d S).symm
      let ai : Fin k → ℝ := fun i => g (u i)
      have hai (i : Fin k) :
          ai i = cutDemand d (𝒞.get i) / G.boundary w (𝒞.get i) := by
        dsimp [ai, u]
        rw [map_smul, hg_ind, smul_eq_mul]
        rw [div_eq_mul_inv, div_eq_mul_inv]
        ring
      have hkpos : 0 < k := by
        rcases List.mem_iff_get.mp (hcover v0) with ⟨i0, _⟩
        exact lt_of_le_of_lt (Nat.zero_le i0.val) i0.isLt
      let vals : Finset ℝ := Finset.univ.image (fun i : Fin k => |ai i|)
      have hvals_nonempty : vals.Nonempty := by
        refine ⟨|ai ⟨0, hkpos⟩|, ?_⟩
        simp [vals]
      let μ : ℝ := vals.max' hvals_nonempty
      have hmu_upper (i : Fin k) : |ai i| ≤ μ := by
        apply Finset.le_max'
        simp [vals]
      have hmu_mem : ∃ j : Fin k, |ai j| = μ := by
        have hmem : μ ∈ vals := Finset.max'_mem vals hvals_nonempty
        rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
        exact ⟨j, hj⟩
      have hmu_nonneg : 0 ≤ μ := by
        obtain ⟨j, hj⟩ := hmu_mem
        rw [← hj]
        exact abs_nonneg _
      have hsep_bound : B * μ < g P := by
        obtain ⟨j, hj⟩ := hmu_mem
        let sgn : ℝ := if 0 ≤ ai j then 1 else -1
        have hsgn : sgn * ai j = |ai j| := by
          dsimp [sgn]
          split_ifs with h
          · simp [abs_of_nonneg h]
          · have hneg : ai j < 0 := lt_of_not_ge h
            rw [abs_of_neg hneg]
            ring
        let y : Fin k → ℝ := fun i => if i = j then B * sgn else 0
        have hyball : y ∈ ballSet := by
          change ∑ i, |y i| ≤ B
          have hsum : ∑ i, |y i| = B * |sgn| := by
            rw [Finset.sum_eq_single j]
            · simp only [y, if_pos rfl, abs_mul, abs_of_nonneg hB_nonneg]
            · intro b _ hbj
              simp [y, hbj]
            · intro hjnot
              exact absurd (Finset.mem_univ j) hjnot
          have hsgn_abs : |sgn| = 1 := by
            dsimp [sgn]
            split_ifs <;> norm_num
          rw [hsum, hsgn_abs, mul_one]
        have hmemK : Tlin y ∈ K := ⟨0, y, by simp, hyball⟩
        have hgb := hgb_lt _ hmemK
        have hgT : g (Tlin y) = B * μ := by
          rw [hTlin_apply]
          simp only [map_sum, map_smul, smul_eq_mul, ai]
          rw [Finset.sum_eq_single j]
          · simp only [y, if_pos rfl]
            rw [mul_assoc, ← hj, hsgn]
          · intro b _ hbj
            simp [y, hbj]
          · intro hjnot
            exact absurd (Finset.mem_univ j) hjnot
        rw [hgT] at hgb
        linarith
      by_cases hμ0 : μ = 0
      · have hgP_pos : 0 < g P := by
          have hz : B * μ = 0 := by simp [hμ0]
          linarith
        have hd_zero : ∀ v, d v = 0 := by
          intro v
          rcases List.mem_iff_get.mp (hcover v) with ⟨i, hi⟩
          have hai0 : ai i = 0 := by
            have hle : |ai i| ≤ 0 := by simpa [hμ0] using hmu_upper i
            have := le_antisymm hle (abs_nonneg (ai i))
            exact abs_eq_zero.mp this
          have hbpos : 0 < G.boundary w ({v} : Finset (Fin n)) :=
            boundary_pos_of_connected G w hconn hw (Finset.singleton_nonempty v)
              (hsing_proper v)
          have hval := hai i
          rw [hi] at hval
          have hcut0 : cutDemand d ({v} : Finset (Fin n)) = 0 := by
            rw [hai0] at hval
            have hbne : G.boundary w ({v} : Finset (Fin n)) ≠ 0 := ne_of_gt hbpos
            have := (div_eq_zero_iff.mp hval.symm).resolve_right hbne
            exact this
          simpa [cutDemand] using hcut0
        have hgP_zero : g P = 0 := by
          rw [hg_eq]
          apply Finset.sum_eq_zero
          intro v _
          rw [hd_zero v, zero_mul]
        linarith
      · have hμpos : 0 < μ := lt_of_le_of_ne hmu_nonneg (Ne.symm hμ0)
        let d' : Fin n → ℝ := fun v => d v / μ
        have hd'0 : ZeroSum d' := by
          change ∑ v, d v / μ = 0
          rw [← Finset.sum_div]
          have hd0' : ∑ v, d v = 0 := hd0
          rw [hd0']
          simp
        have hcut' : ∀ C : Finset (Fin n), C ∈ 𝒞 →
            |cutDemand d' C| ≤ G.boundary w C := by
          intro C hC
          rcases List.mem_iff_get.mp hC with ⟨i, hi⟩
          have hb_nonneg : 0 ≤ G.boundary w C := boundary_nonneg G w hw C
          have hC' : cutDemand d' C = cutDemand d C / μ := by
            unfold cutDemand d'
            rw [Finset.sum_div]
          by_cases hb0 : G.boundary w C = 0
          · have hcut0 : cutDemand d C = 0 :=
              cutDemand_eq_zero_of_boundary_eq_zero G w hconn hw hd0 hb0
            simp [hC', hcut0, hb0]
          · have hbpos : 0 < G.boundary w C :=
              lt_of_le_of_ne hb_nonneg (Ne.symm hb0)
            have hval : |cutDemand d C / G.boundary w C| ≤ μ := by
              have h := hai i
              rw [hi] at h
              rw [← h]
              exact hmu_upper i
            rw [abs_div, abs_of_pos hbpos] at hval
            rw [hC', abs_div, abs_of_pos hμpos]
            rw [div_le_iff₀ hbpos] at hval
            rw [div_le_iff₀ hμpos]
            simpa [mul_comm] using hval
        have hlayer := layer_cake_dual G w 𝒞 q hconn hw h𝒞 (P := P) hnpos hd'0 hcut'
        have hrel : ∑ v, d' v * P v = g P / μ := by
          rw [hg_eq P, Finset.sum_div]
          apply Finset.sum_congr rfl
          intro v _
          dsimp [d']
          ring
        rw [hrel] at hlayer
        have hg_le : g P ≤ B * μ := (div_le_iff₀ hμpos).mp hlayer
        linarith
    rcases hPK with ⟨c, y, hPeq, hy⟩
    refine ⟨c, y, ?_, ?_⟩
    · intro v
      have hv := congrFun hPeq v
      rw [hv]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, hTlin_apply,
        Finset.sum_apply, u, Pi.smul_apply, smul_eq_mul]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro i _
        rw [div_eq_mul_inv]
        ring
    · have hy' : ∑ i, |y i| ≤ B := hy
      exact hy'
  · -- small cases n = 0 or n = 1
    by_cases hn0 : n = 0
    · subst n
      refine ⟨0, 0, ?_, ?_⟩
      · intro v
        exact Fin.elim0 v
      · have hz : ∑ e : Fin m, w e * |G.grad P e| = 0 := by
          apply Finset.sum_eq_zero
          intro e _
          exact Fin.elim0 (G.tail e)
        simp [hz]
    · have hn1 : n = 1 := by omega
      subst n
      refine ⟨P 0, 0, ?_, ?_⟩
      · intro v
        have hv : v = 0 := Subsingleton.elim v 0
        subst hv
        simp
      · have hz : ∑ e : Fin m, w e * |G.grad P e| = 0 := by
          apply Finset.sum_eq_zero
          intro e _
          have hht : G.head e = G.tail e := Subsingleton.elim _ _
          simp [Digraph.grad, hht]
        simp [hz]

/-- Amplification (PLAN G5, used by I1): adjoining extra cut tests only restricts the
admissible demands, so a guarantee for `𝒞₁` holds for `𝒞₁ ++ 𝒞₂` at the same factor. -/
-- Sketch: Unfold; the hypothesis for 𝒞₁ ++ 𝒞₂ implies the one for 𝒞₁ (`List.mem_append`).
theorem congestion_guarantee_of_append (w : Fin m → ℝ) (𝒞₁ 𝒞₂ : List (Finset (Fin n)))
    (q : ℝ) (h₁ : CongestionGuarantee G w 𝒞₁ q) :
    CongestionGuarantee G w (𝒞₁ ++ 𝒞₂) q := by
  intro d hd hcut S
  refine h₁ d hd ?_ S
  intro C hC
  exact hcut C (List.mem_append_left 𝒞₂ hC)

end CutCoords

end Gen

end BlockFlow
