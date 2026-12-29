import BlockFlow.Approx.FlowMatrix

/-!
# Cut-matching: small potential implies mixing (LRW Lemma A.2) — task X4c

Split into (i) entrywise closeness from the potential, (ii) row mass inside the active set
(Claims `sum-Ft`, `sum-Ft-2`), (iii) mixing from a near-product routable flow-matrix. Source:
`briefs/sources/LRW25_appendix.tex.txt` §A.1. Index sets are finsets of vertices; `F u v` is the
quantity of commodity `u` at `v`.

Frozen (manager-written).
-/

namespace BlockFlow.Approx

open BlockFlow BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ}

/-- The weighted average flow-vector `μ` over the active set `At`. -/
noncomputable def fmMean (d : Fin n → ℝ) (F : Fin n → Fin n → ℝ) (At : Finset (Fin n)) (v : Fin n) :
    ℝ :=
  (∑ u ∈ At, F u v) / ∑ u ∈ At, d u

/-- The potential `ψ = Σ_{u ∈ At} d(u) ‖F(u)/d(u) − μ‖²`. -/
noncomputable def fmPot (d : Fin n → ℝ) (F : Fin n → Fin n → ℝ) (At : Finset (Fin n)) : ℝ :=
  ∑ u ∈ At, d u * ∑ v, (F u v / d u - fmMean d F At v) ^ 2

-- Sketch: d(u)(F(u,v)/d(u) − μ(v))² ≤ ψ, so (F/d − μ)² ≤ ψ/d(u) ≤ ζ; take square roots, multiply
-- by d(u).
/-- (i) Entrywise closeness. -/
theorem fm_close (d : Fin n → ℝ) (hd : ∀ v, 1 ≤ d v) (F : Fin n → Fin n → ℝ)
    (At : Finset (Fin n)) {ζ : ℝ} (hψ : fmPot d F At ≤ ζ) (u : Fin n) (hu : u ∈ At) (v : Fin n) :
    |F u v - d u * fmMean d F At v| ≤ d u * Real.sqrt ζ := by
  have hdpos : ∀ x, 0 < d x := fun x => lt_of_lt_of_le zero_lt_one (hd x)
  have hpot_nonneg : 0 ≤ fmPot d F At := by
    unfold fmPot
    apply Finset.sum_nonneg
    intro x _
    exact mul_nonneg (le_of_lt (hdpos x))
      (Finset.sum_nonneg fun y _ => sq_nonneg _)
  have hζ0 : 0 ≤ ζ := le_trans hpot_nonneg hψ
  have hterm : d u * ∑ y, (F u y / d u - fmMean d F At y) ^ 2 ≤ ζ := by
    calc
      d u * ∑ y, (F u y / d u - fmMean d F At y) ^ 2
          ≤ ∑ x ∈ At, d x * ∑ y, (F x y / d x - fmMean d F At y) ^ 2 := by
            apply Finset.single_le_sum (f := fun x => d x * ∑ y, (F x y / d x - fmMean d F At y) ^ 2)
            · intro x _
              exact mul_nonneg (le_of_lt (hdpos x))
                (Finset.sum_nonneg fun y _ => sq_nonneg _)
            · exact hu
      _ = fmPot d F At := rfl
      _ ≤ ζ := hψ
  have hsq_inner : (F u v / d u - fmMean d F At v) ^ 2 ≤ ζ / d u := by
    have hdu : 0 < d u := hdpos u
    have hsingle : (F u v / d u - fmMean d F At v) ^ 2 ≤
        ∑ y, (F u y / d u - fmMean d F At y) ^ 2 := by
      exact Finset.single_le_sum (f := fun y => (F u y / d u - fmMean d F At y) ^ 2)
        (fun y _ => sq_nonneg _) (Finset.mem_univ v)
    have hmul : d u * (F u v / d u - fmMean d F At v) ^ 2 ≤ ζ := by
      exact le_trans (mul_le_mul_of_nonneg_left hsingle (le_of_lt hdu)) hterm
    rw [mul_comm] at hmul
    exact (le_div_iff₀ hdu).2 hmul
  have hsq : (F u v / d u - fmMean d F At v) ^ 2 ≤ ζ := by
    have hdu1 : 1 ≤ d u := hd u
    have hdq : ζ / d u ≤ ζ := by
      rw [div_le_iff₀ (hdpos u)]
      nlinarith
    exact le_trans hsq_inner hdq
  have hinner : |F u v / d u - fmMean d F At v| ≤ Real.sqrt ζ :=
    Real.abs_le_sqrt hsq
  have hdu : 0 < d u := hdpos u
  have heq : F u v - d u * fmMean d F At v =
      d u * (F u v / d u - fmMean d F At v) := by
    have hdne : d u ≠ 0 := ne_of_gt hdu
    field_simp [hdne]
  rw [heq, abs_mul, abs_of_pos hdu]
  exact mul_le_mul_of_nonneg_left hinner (le_of_lt hdu)

-- Sketch (Claims sum-Ft, sum-Ft-2): F(At, At) = d(At) − Σ_{u∈At, v∉At} F ≥ (1 − 1/(6T))d(A) −
-- d(A)/3 ≥ d(A)/3; Σ_{v ∈ At} μ(v) = F(At,At)/d(At) ≥ 1/3; by (i), Σ_{v∈At} F(u,v) ≥
-- d(u)/3 − |At|·d(u)·√ζ ≥ d(u)/4 when |At|√ζ ≤ 1/12.
/-- (ii) Row mass inside the active set. -/
theorem fm_row_mass (d : Fin n → ℝ) (hd : ∀ v, 1 ≤ d v) (F : Fin n → Fin n → ℝ)
    (hF0 : ∀ u v, 0 ≤ F u v) (A At : Finset (Fin n)) (hAt : At ⊆ A) (hrow : ∀ u, ∑ v, F u v = d u)
    (hsupp : ∀ u ∈ A, ∀ v, v ∉ A → F u v = 0)
    {T : ℕ} (hT : 1 ≤ T) (hR : ∑ v ∈ A \ At, d v ≤ (∑ v ∈ A, d v) / (6 * T))
    (hcross : ∑ u ∈ At, ∑ v ∈ A \ At, F u v ≤ (∑ v ∈ A, d v) / 3)
    {ζ : ℝ} (hζ : 0 ≤ ζ) (hψ : fmPot d F At ≤ ζ) (hsmall : (At.card : ℝ) * Real.sqrt ζ ≤ 1 / 12)
    (u : Fin n) (hu : u ∈ At) :
    d u / 4 ≤ ∑ v ∈ At, F u v := by
  have hdpos : ∀ x, 0 < d x := fun x => lt_of_lt_of_le zero_lt_one (hd x)
  set D : ℝ := ∑ v ∈ A, d v with hD
  have huA : u ∈ A := hAt hu
  have hDpos : 0 < D := by
    have hmem : d u ≤ D := Finset.single_le_sum (f := d) (fun x _ => le_of_lt (hdpos x)) huA
    linarith [hdpos u]
  have hnonnegD : ∀ x ∈ A, 0 ≤ d x := fun x _ => le_of_lt (hdpos x)
  have hRle : ∑ v ∈ A \ At, d v ≤ D / 6 := by
    refine le_trans hR ?_
    have hTpos : (0 : ℝ) < 6 * T := by positivity
    have h1 : D / (6 * T) ≤ D / 6 := by
      apply div_le_div_of_nonneg_left (le_of_lt hDpos) (by positivity)
      have hTreal : (1 : ℝ) ≤ T := by exact_mod_cast hT
      nlinarith
    simpa using h1
  have hdAt_ge : 5 * D / 6 ≤ ∑ v ∈ At, d v := by
    have hsplit := Finset.sum_sdiff (s₁ := At) (s₂ := A) (f := d) hAt
    -- sum_sdiff : ∑ x ∈ A \ At, f x + ∑ x ∈ At, f x = ∑ x ∈ A, f x? check orientation
    have hsum : (∑ v ∈ A \ At, d v) + (∑ v ∈ At, d v) = D := by
      simpa [hD] using hsplit
    linarith
  have hrowA : ∀ x ∈ At, ∑ v ∈ A, F x v = d x := by
    intro x hx
    rw [← hrow x]
    exact Finset.sum_subset (Finset.subset_univ A) (by
      intro v _ hv
      exact hsupp x (hAt hx) v (by simpa using hv))
  have hmatr : ∑ x ∈ At, ∑ v ∈ A, F x v = ∑ x ∈ At, d x := by
    apply Finset.sum_congr rfl
    intro x hx
    exact hrowA x hx
  have hsplitAt : ∑ x ∈ At, ∑ v ∈ A, F x v =
      (∑ x ∈ At, ∑ v ∈ At, F x v) + ∑ x ∈ At, ∑ v ∈ A \ At, F x v := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    have h := Finset.sum_sdiff (s₁ := At) (s₂ := A) (f := fun v => F x v) hAt
    linarith
  have hFAt : D / 3 ≤ ∑ x ∈ At, ∑ v ∈ At, F x v := by
    linarith
  have hdAt_pos : 0 < ∑ v ∈ At, d v := by
    have := Finset.single_le_sum (f := d) (fun x _ => le_of_lt (hdpos x)) hu
    linarith [hdpos u]
  have hsumMean : ∑ v ∈ At, fmMean d F At v =
      (∑ x ∈ At, ∑ v ∈ At, F x v) / ∑ v ∈ At, d v := by
    unfold fmMean
    rw [← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
  have hmean_ge : (1 : ℝ) / 3 ≤ ∑ v ∈ At, fmMean d F At v := by
    rw [hsumMean]
    have hdenpos : 0 < ∑ v ∈ At, d v := hdAt_pos
    have hdenle : ∑ v ∈ At, d v ≤ D := by
      have hsplit := Finset.sum_sdiff (s₁ := At) (s₂ := A) (f := d) hAt
      have hnonneg : 0 ≤ ∑ v ∈ A \ At, d v :=
        Finset.sum_nonneg fun v _ => le_of_lt (hdpos v)
      linarith
    -- from hFAt and hdenle
    rw [le_div_iff₀ hdenpos]
    nlinarith
  have hclose := fun v => fm_close d hd F At hψ u hu v
  have hupper : ∑ v ∈ At, (d u * Real.sqrt ζ) = (At.card : ℝ) * (d u * Real.sqrt ζ) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hsum_abs : ∑ v ∈ At, |F u v - d u * fmMean d F At v| ≤ d u * (1 / 12) := by
    calc
      ∑ v ∈ At, |F u v - d u * fmMean d F At v|
          ≤ ∑ v ∈ At, (d u * Real.sqrt ζ) := Finset.sum_le_sum (fun v _ => hclose v)
      _ = (At.card : ℝ) * (d u * Real.sqrt ζ) := hupper
      _ = d u * ((At.card : ℝ) * Real.sqrt ζ) := by ring
      _ ≤ d u * (1 / 12) := by
            apply mul_le_mul_of_nonneg_left hsmall (le_of_lt (hdpos u))
  have hmain : ∑ v ∈ At, F u v ≥
      d u * (∑ v ∈ At, fmMean d F At v) - ∑ v ∈ At, |F u v - d u * fmMean d F At v| := by
    have hterm : ∀ v ∈ At, d u * fmMean d F At v - |F u v - d u * fmMean d F At v| ≤ F u v := by
      intro v _
      have h := neg_le_abs (F u v - d u * fmMean d F At v)
      linarith [h]
    calc
      d u * (∑ v ∈ At, fmMean d F At v) - ∑ v ∈ At, |F u v - d u * fmMean d F At v|
          = ∑ v ∈ At, (d u * fmMean d F At v - |F u v - d u * fmMean d F At v|) := by
            rw [Finset.mul_sum, Finset.sum_sub_distrib]
      _ ≤ ∑ v ∈ At, F u v := Finset.sum_le_sum hterm
  have hfirst : d u * (1 / 3) ≤ d u * (∑ v ∈ At, fmMean d F At v) := by
    apply mul_le_mul_of_nonneg_left hmean_ge (le_of_lt (hdpos u))
  have hdupos : 0 < d u := hdpos u
  linarith

private lemma pairDemand_add' (a b c w : Fin n) :
    pairDemand a b w + pairDemand b c w = pairDemand a c w := by
  unfold pairDemand
  by_cases hab : w = b <;> by_cases hbc : w = c <;> by_cases hac : w = a <;>
    simp [hab, hbc, hac]

private lemma inflow_single_edge {m n : ℕ} (G : Digraph n m) (e : Fin m) (a : ℝ) (w : Fin n) :
    G.inflow (fun e' => if e' = e then a else 0) w =
      a * ((if G.head e = w then 1 else 0) - (if G.tail e = w then 1 else 0)) := by
  unfold Digraph.inflow
  rw [Finset.sum_sub_distrib]
  have hhead : (∑ e' : Fin m, if G.head e' = w then (if e' = e then a else 0) else 0) =
      if G.head e = w then a else 0 := by
    rw [Finset.sum_eq_single e]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; simp at h
  have htail : (∑ e' : Fin m, if G.tail e' = w then (if e' = e then a else 0) else 0) =
      if G.tail e = w then a else 0 := by
    rw [Finset.sum_eq_single e]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; simp at h
  rw [hhead, htail]
  by_cases hh : G.head e = w <;> by_cases ht : G.tail e = w <;> simp [hh, ht] <;> ring

private def digraphSimple {n m : ℕ} (G : Digraph n m) : SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ u ≠ v
  symm := ⟨by
    intro u v ⟨h, hne⟩
    refine ⟨?_, hne.symm⟩
    rcases h with ⟨e, hor⟩
    refine ⟨e, ?_⟩
    rcases hor with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · exact Or.inr ⟨ht, hh⟩
    · exact Or.inl ⟨ht, hh⟩⟩
  loopless := ⟨by
    intro u h
    exact h.2 rfl⟩

private noncomputable def arcEdge {n m : ℕ} (G : Digraph n m) {u v : Fin n}
    (h : G.Adj u v) : Fin m := Classical.choose h

private lemma arcEdge_spec {n m : ℕ} (G : Digraph n m) {u v : Fin n}
    (h : G.Adj u v) :
    (G.tail (arcEdge G h) = u ∧ G.head (arcEdge G h) = v) ∨
    (G.tail (arcEdge G h) = v ∧ G.head (arcEdge G h) = u) :=
  Classical.choose_spec h

private noncomputable def arcFlow {n m : ℕ} (G : Digraph n m) {u v : Fin n}
    (h : G.Adj u v) : Fin m → ℝ :=
  if h1 : G.tail (arcEdge G h) = u ∧ G.head (arcEdge G h) = v then
    fun e => if e = arcEdge G h then 1 else 0
  else
    fun e => if e = arcEdge G h then -1 else 0

private lemma arcFlow_apply {n m : ℕ} (G : Digraph n m) {u v : Fin n}
    (h : G.Adj u v) (e : Fin m) :
    arcFlow G h e =
      (if G.tail (arcEdge G h) = u ∧ G.head (arcEdge G h) = v then (1 : ℝ) else -1) *
        (if e = arcEdge G h then 1 else 0) := by
  unfold arcFlow
  by_cases h1 : G.tail (arcEdge G h) = u ∧ G.head (arcEdge G h) = v <;> simp [h1]

private lemma arcFlow_inflow {n m : ℕ} (G : Digraph n m) {u v : Fin n}
    (h : G.Adj u v) (w : Fin n) :
    G.inflow (arcFlow G h) w = pairDemand u v w := by
  have hspec := arcEdge_spec G h
  by_cases h1 : G.tail (arcEdge G h) = u ∧ G.head (arcEdge G h) = v
  · have hflow : arcFlow G h = fun e => if e = arcEdge G h then (1 : ℝ) else 0 := by
      funext e; simp [arcFlow, h1]
    rw [hflow, inflow_single_edge]
    rcases h1 with ⟨ht, hh⟩
    unfold pairDemand
    rw [ht, hh]
    by_cases hv : v = w <;> by_cases hu : u = w <;> simp [hv, hu, eq_comm]
  · have h2 : G.tail (arcEdge G h) = v ∧ G.head (arcEdge G h) = u := by
      rcases hspec with hs | hs
      · exact absurd hs h1
      · exact hs
    have hflow : arcFlow G h = fun e => if e = arcEdge G h then (-1 : ℝ) else 0 := by
      funext e; simp [arcFlow, h1]
    rw [hflow, inflow_single_edge]
    rcases h2 with ⟨ht, hh⟩
    unfold pairDemand
    rw [ht, hh]
    by_cases hv : v = w <;> by_cases hu : u = w <;> simp [hv, hu, eq_comm]

private noncomputable def walkFlow {n m : ℕ} (G : Digraph n m) :
    {a b : Fin n} → (digraphSimple G).Walk a b → (Fin m → ℝ)
  | _, _, .nil => 0
  | _, _, .cons h p => arcFlow G h.1 + walkFlow G p

private lemma inflow_walkFlow {n m : ℕ} (G : Digraph n m) {a b : Fin n}
    (p : (digraphSimple G).Walk a b) :
    G.inflow (walkFlow G p) = pairDemand a b := by
  induction p with
  | nil =>
      funext w
      simp only [walkFlow, Digraph.inflow, Pairwise, pairDemand]
      simp
  | @cons a b c h p ih =>
      have hstep : G.inflow (arcFlow G h.1) = pairDemand a b :=
        funext (arcFlow_inflow G h.1)
      funext w
      change G.inflow (arcFlow G h.1 + walkFlow G p) w = pairDemand a c w
      rw [G.inflow_add, congrFun hstep w, congrFun ih w, pairDemand_add']

private lemma arcFlow_eq_zero_of_ne {n m : ℕ} (G : Digraph n m) {u v : Fin n}
    (h : G.Adj u v) {e : Fin m} (he : e ≠ arcEdge G h) : arcFlow G h e = 0 := by
  rw [arcFlow_apply]
  simp [he]

private lemma arcEdge_endpoints_mem {n m : ℕ} (G : Digraph n m) {u v : Fin n}
    (h : G.Adj u v) :
    (G.tail (arcEdge G h) = u ∧ G.head (arcEdge G h) = v) ∨
    (G.tail (arcEdge G h) = v ∧ G.head (arcEdge G h) = u) :=
  arcEdge_spec G h

private lemma walkFlow_mem_support {n m : ℕ} (G : Digraph n m) {a b : Fin n}
    (p : (digraphSimple G).Walk a b) (e : Fin m)
    (hne : walkFlow G p e ≠ 0) :
    G.tail e ∈ p.support ∧ G.head e ∈ p.support := by
  induction p with
  | nil =>
      simp [walkFlow] at hne
  | @cons a b c h p ih =>
      have hsum : walkFlow G (SimpleGraph.Walk.cons h p) e =
          arcFlow G h.1 e + walkFlow G p e := rfl
      rw [hsum] at hne
      by_cases h1 : arcFlow G h.1 e ≠ 0
      · have he : e = arcEdge G h.1 := by
          by_contra hne'
          exact h1 (arcFlow_eq_zero_of_ne G h.1 hne')
        subst he
        rcases arcEdge_endpoints_mem G (h := h.1) with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · rw [ht, hh]
          simp [SimpleGraph.Walk.support, SimpleGraph.Walk.start_mem_support]
        · rw [ht, hh]
          simp [SimpleGraph.Walk.support, SimpleGraph.Walk.start_mem_support]
      · have hzero1 : arcFlow G h.1 e = 0 := not_not.mp h1
        have h2 : walkFlow G p e ≠ 0 := by
          intro hz
          apply hne
          rw [hzero1, hz, add_zero]
        have hmem := ih h2
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
        exact ⟨Or.inr hmem.1, Or.inr hmem.2⟩

private lemma walkFlow_bound_pos {n m : ℕ} (G : Digraph n m) {a b : Fin n}
    (p : (digraphSimple G).Walk a b) (hp : p.IsPath) (e : Fin m) :
    |walkFlow G p e| ≤ 1 := by
  induction p with
  | nil =>
      simp [walkFlow]
  | @cons a b c h p ih =>
      have hp' : p.IsPath := hp.of_cons
      have hnot : a ∉ p.support := by
        have hnod := hp.support_nodup
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnod
        exact hnod.1
      have hsum : walkFlow G (SimpleGraph.Walk.cons h p) e =
          arcFlow G h.1 e + walkFlow G p e := rfl
      rw [hsum]
      have hrest_zero : walkFlow G p (arcEdge G h.1) = 0 := by
        by_contra hne
        have hmem := walkFlow_mem_support G p (arcEdge G h.1) hne
        rcases arcEdge_endpoints_mem G (h := h.1) with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · have ha_mem : a ∈ p.support := by
            have htail : G.tail (arcEdge G h.1) = a := ht
            rw [← htail]
            exact hmem.1
          exact hnot ha_mem
        · have ha_mem : a ∈ p.support := by
            have hhead : G.head (arcEdge G h.1) = a := hh
            rw [← hhead]
            exact hmem.2
          exact hnot ha_mem
      by_cases he : e = arcEdge G h.1
      · subst he
        rw [arcFlow_apply]
        simp [hrest_zero]
        split_ifs <;> norm_num
      · have haf0 : arcFlow G h.1 e = 0 := arcFlow_eq_zero_of_ne G h.1 he
        rw [haf0, zero_add]
        exact ih hp'

private lemma inflow_sum {n m : ℕ} {ι : Type*} [Fintype ι] (G : Digraph n m)
    (F : ι → Fin m → ℝ) (w : Fin n) :
    G.inflow (fun e => ∑ i, F i e) w = ∑ i, G.inflow (F i) w := by
  unfold Digraph.inflow
  have hrewrite : (∑ e : Fin m,
      ((if G.head e = w then ∑ i, F i e else 0) -
       (if G.tail e = w then ∑ i, F i e else 0))) =
      ∑ e : Fin m, ∑ i : ι,
        ((if G.head e = w then F i e else 0) -
         (if G.tail e = w then F i e else 0)) := by
    apply Finset.sum_congr rfl
    intro e _
    by_cases hh : G.head e = w <;> by_cases ht : G.tail e = w <;>
      simp [hh, ht, Finset.sum_sub_distrib]
  rw [hrewrite, Finset.sum_comm]

private lemma inflow_finset_sum {n m : ℕ} {ι : Type*} (G : Digraph n m) (s : Finset ι)
    (F : ι → Fin m → ℝ) (w : Fin n) :
    G.inflow (fun e => ∑ i ∈ s, F i e) w = ∑ i ∈ s, G.inflow (F i) w := by
  unfold Digraph.inflow
  have hrewrite : (∑ e : Fin m,
      ((if G.head e = w then ∑ i ∈ s, F i e else 0) -
       (if G.tail e = w then ∑ i ∈ s, F i e else 0))) =
      ∑ e : Fin m, ∑ i ∈ s,
        ((if G.head e = w then F i e else 0) -
         (if G.tail e = w then F i e else 0)) := by
    apply Finset.sum_congr rfl
    intro e _
    by_cases hh : G.head e = w <;> by_cases ht : G.tail e = w <;>
      simp [hh, ht, Finset.sum_sub_distrib]
  rw [hrewrite, Finset.sum_comm]

private lemma reachable_walk_tail {n m : ℕ} (G : Digraph n m) {u b d : Fin n}
    (ih : Nonempty ((digraphSimple G).Walk u b)) (hbc : G.Adj b d) :
    Nonempty ((digraphSimple G).Walk u d) := by
  by_cases h : b = d
  · subst h
    exact ih
  · classical
    exact ⟨(Classical.choice ih).concat ⟨hbc, h⟩⟩

private lemma connected_routable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)
    (hc : ∀ e, 1 ≤ c e) (hconn : G.Connected)
    {L : ℝ} (hL : 0 ≤ L) (r : Fin n → ℝ) (hr0 : ZeroSum r)
    (hrb : ∀ v, |r v| ≤ L) (hnL : (n : ℝ) * L ≤ 1) :
    Routable G c r 1 := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro v
      exact Fin.elim0 v
    · intro e
      simp only [abs_zero]
      linarith [hc e]
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  let H : SimpleGraph (Fin n) := digraphSimple G
  let root : Fin n := ⟨0, hnpos⟩
  haveI : Nonempty (Fin n) := ⟨root⟩
  have hHconn : H.Connected := by
    apply SimpleGraph.Connected.mk
    intro u v
    induction hconn u v with
    | refl => exact ⟨SimpleGraph.Walk.nil⟩
    | tail hprev hbc ih => exact reachable_walk_tail G ih hbc
  have hpath : ∀ v : Fin n, ∃ p : H.Walk root v, p.IsPath := by
    intro v
    obtain ⟨p, hp, _⟩ := (hHconn root v).exists_path_of_dist
    exact ⟨p, hp⟩
  let path : ∀ v : Fin n, H.Walk root v := fun v => Classical.choose (hpath v)
  have hpathP : ∀ v : Fin n, (path v).IsPath := fun v => (Classical.choose_spec (hpath v))
  let g : Fin m → ℝ := fun e => ∑ v : Fin n, r v * walkFlow G (path v) e
  have hinflow : ∀ w : Fin n, G.inflow g w = r w := by
    intro w
    change G.inflow (fun e => ∑ v : Fin n, r v * walkFlow G (path v) e) w = r w
    rw [inflow_sum G (fun v e => r v * walkFlow G (path v) e) w]
    have hstep : ∀ v : Fin n,
        G.inflow (fun e => r v * walkFlow G (path v) e) w =
          r v * pairDemand root v w := by
      intro v
      have hsmul : (fun e => r v * walkFlow G (path v) e) =
          r v • walkFlow G (path v) := by
        funext e
        simp [Pi.smul_apply, smul_eq_mul]
      rw [hsmul, G.inflow_smul, congrFun (inflow_walkFlow G (path v)) w]
    rw [Finset.sum_congr rfl (fun v _ => hstep v)]
    have hsplit : ∀ v : Fin n, r v * pairDemand root v w =
        r v * (if w = v then 1 else 0) - r v * (if w = root then 1 else 0) := by
      intro v
      unfold pairDemand
      ring
    rw [Finset.sum_congr rfl (fun v _ => hsplit v), Finset.sum_sub_distrib]
    have h1 : (∑ v : Fin n, r v * (if w = v then (1 : ℝ) else 0)) = r w := by
      rw [Finset.sum_eq_single w]
      · simp
      · intro b _ hb
        simp [show w ≠ b from fun h => hb h.symm]
      · intro h
        simp at h
    have h2 : (∑ v : Fin n, r v * (if w = root then (1 : ℝ) else 0)) = 0 := by
      have hzero : (∑ v : Fin n, r v) = 0 := hr0
      by_cases hw : w = root
      · simp [hw, hzero]
      · simp [hw]
    rw [h1, h2, sub_zero]
  refine ⟨g, hinflow, ?_⟩
  intro e
  have hsumabs : |g e| ≤ ∑ v : Fin n, |r v| * |walkFlow G (path v) e| := by
    calc
      |g e| = |∑ v : Fin n, r v * walkFlow G (path v) e| := rfl
      _ ≤ ∑ v : Fin n, |r v * walkFlow G (path v) e| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ v : Fin n, |r v| * |walkFlow G (path v) e| := by
            apply Finset.sum_congr rfl
            intro v _
            rw [abs_mul]
  have hsumL : (∑ v : Fin n, |r v| * |walkFlow G (path v) e|) ≤ (n : ℝ) * L := by
    have hterm : ∀ v : Fin n, |r v| * |walkFlow G (path v) e| ≤ L := by
      intro v
      have hw := walkFlow_bound_pos G (path v) (hpathP v) e
      simpa using mul_le_mul (hrb v) hw (abs_nonneg _) hL
    calc
      (∑ v : Fin n, |r v| * |walkFlow G (path v) e|) ≤ ∑ v : Fin n, L :=
        Finset.sum_le_sum (fun v _ => hterm v)
      _ = (n : ℝ) * L := by
        simp [Finset.sum_const, nsmul_eq_mul]
  have hle1 : |g e| ≤ 1 := le_trans hsumabs (le_trans hsumL hnL)
  calc
    |g e| ≤ 1 := hle1
    _ ≤ 1 * c e := by rw [one_mul]; exact hc e

-- Sketch (end of App. A.1): route f'_{u,v} = f_{u,v} · b(u)/row(u) (row(u) = Σ_{v∈At} F(u,v) ≥
-- d(u)/4, so |f'| ≤ 4|f|: congestion 4κ); each v ∈ At then receives Σ_u (F(u,v)/row(u)) b(u),
-- which differs from (Σ_u b(u))·μ(v)/(F(At,At)/d(At)) = 0 by at most `lefto` (closeness); route the
-- zero-sum leftover on a spanning tree of the connected graph (capacities ≥ 1): congestion ≤ 1.
/-- (iii) Mixing from a near-product routable flow-matrix. -/
theorem fm_mixes (G : Digraph n m) (c : Fin m → ℝ) (hc : ∀ e, 1 ≤ c e) (hconn : G.Connected)
    (d : Fin n → ℝ) (hd : ∀ v, 1 ≤ d v) (F : Fin n → Fin n → ℝ) (hF0 : ∀ u v, 0 ≤ F u v)
    (At : Finset (Fin n)) {κ : ℝ} (hκ : 0 ≤ κ) (hFr : PairRoutable G c F κ)
    (hmass : ∀ u ∈ At, d u / 4 ≤ ∑ v ∈ At, F u v)
    {lefto : ℝ} (hlefto : ∀ b : Fin n → ℝ, (∀ v, v ∉ At → b v = 0) → ZeroSum b →
      (∀ v, |b v| ≤ d v) → ∀ v ∈ At,
        |∑ u ∈ At, F u v / (∑ w ∈ At, F u w) * b u| ≤ lefto)
    (hleft : (n : ℝ) * lefto ≤ 1) :
    ∀ b : Fin n → ℝ, ZeroSum b → (∀ v, |b v| ≤ if v ∈ At then d v else 0) →
      Routable G c b (4 * κ + 1) := by
  intro b hb0 hbsupp
  have hb_out : ∀ v, v ∉ At → b v = 0 := by
    intro v hv
    have h := hbsupp v
    simp [hv] at h
    exact h
  have hb_d : ∀ v, |b v| ≤ d v := by
    intro v
    by_cases hv : v ∈ At
    · simpa [hv] using hbsupp v
    · rw [hb_out v hv, abs_zero]
      linarith [hd v]
  by_cases hAt_empty : At = ∅
  · have hbfun : ∀ v, b v = 0 := by
      intro v
      exact hb_out v (by simp [hAt_empty])
    have hbzero : b = fun _ => 0 := funext hbfun
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro v
      rw [hbzero]
      show G.inflow (0 : Fin m → ℝ) v = 0
      simp [Digraph.inflow]
    · intro e
      change |(0 : ℝ)| ≤ (4 * κ + 1) * c e
      rw [abs_zero]
      nlinarith [hc e, hκ]
  · obtain ⟨u0, hu0⟩ := Finset.nonempty_iff_ne_empty.mpr hAt_empty
    have hlefto0 : 0 ≤ lefto := by
      have h := hlefto (fun _ : Fin n => (0 : ℝ))
        (by intro v hv; rfl) (by simp [ZeroSum])
        (by intro v; rw [abs_zero]; linarith [hd v]) u0 hu0
      simpa using h
    let row : Fin n → ℝ := fun u => ∑ w ∈ At, F u w
    have hrowpos : ∀ u ∈ At, 0 < row u := by
      intro u hu
      have hm := hmass u hu
      have hdu : 1 ≤ d u := hd u
      dsimp [row]
      linarith
    let rho : Fin n → ℝ := fun v => ∑ u ∈ At, F u v / row u * b u
    let r : Fin n → ℝ := fun v => if v ∈ At then rho v else 0
    have hr_abs : ∀ v, |r v| ≤ lefto := by
      intro v
      by_cases hv : v ∈ At
      · have h := hlefto b hb_out hb0 hb_d v hv
        have h' : |r v| = |∑ u ∈ At, F u v / row u * b u| := by
          simp [r, rho, row, hv]
        rw [h']
        exact h
      · simp [r, hv, hlefto0]
    have hr0 : ZeroSum r := by
      unfold ZeroSum
      have hsum_r : (∑ v : Fin n, r v) = ∑ v ∈ At, rho v := by
        have h1 : (∑ v : Fin n, r v) = ∑ v ∈ At, r v := by
          symm
          refine Finset.sum_subset (Finset.subset_univ At) ?_
          intro v hvmem hvnot
          simp [r, hvnot]
        rw [h1]
        apply Finset.sum_congr rfl
        intro v hv
        simp [r, hv]
      rw [hsum_r]
      have hswap : (∑ v ∈ At, rho v) =
          ∑ u ∈ At, ∑ v ∈ At, F u v / row u * b u := by
        unfold rho
        rw [Finset.sum_comm]
      rw [hswap]
      have hinner : ∀ u ∈ At, (∑ v ∈ At, F u v / row u * b u) = b u := by
        intro u hu
        have hru : row u ≠ 0 := ne_of_gt (hrowpos u hu)
        have hterm : ∀ v, F u v / row u * b u = F u v * (b u / row u) := by
          intro v
          ring
        rw [Finset.sum_congr rfl (fun v _ => hterm v), ← Finset.sum_mul]
        change row u * (b u / row u) = b u
        field_simp [hru]
      rw [Finset.sum_congr rfl hinner]
      have hsum_b : (∑ u ∈ At, b u) = (∑ u : Fin n, b u) := by
        exact Finset.sum_subset (Finset.subset_univ At) (by
          intro v _ hv
          exact hb_out v hv)
      rw [hsum_b]
      exact hb0
    obtain ⟨g2, hg2_inflow, hg2_edge⟩ :=
      connected_routable G c hc hconn hlefto0 r hr0 hr_abs hleft
    rcases hFr with ⟨f, hfdiv, hfedge⟩
    let f1 : Fin m → ℝ := fun e =>
      ∑ u ∈ At, ∑ v ∈ At, ((-b u) / row u) * f u v e
    have hinflow_f1 : ∀ w : Fin n, G.inflow f1 w =
        ∑ u ∈ At, ∑ v ∈ At, ((-b u) / row u) * (F u v * pairDemand u v w) := by
      intro w
      change G.inflow (fun e => ∑ u ∈ At, ∑ v ∈ At, ((-b u) / row u) * f u v e) w = _
      rw [inflow_finset_sum G At _ w]
      apply Finset.sum_congr rfl
      intro u hu
      rw [inflow_finset_sum G At _ w]
      apply Finset.sum_congr rfl
      intro v hv
      have hsmul : (fun e => ((-b u) / row u) * f u v e) =
          ((-b u) / row u) • f u v := by
        funext e
        simp [Pi.smul_apply, smul_eq_mul]
      rw [hsmul, G.inflow_smul, hfdiv u v w]
    have hinflow_f1_eq : ∀ w : Fin n, G.inflow f1 w = b w - r w := by
      intro w
      rw [hinflow_f1]
      have hinner : ∀ u ∈ At,
          (∑ v ∈ At, ((-b u) / row u) * (F u v * pairDemand u v w))
          = ((-b u) / row u) *
              ((if w ∈ At then F u w else 0) - (if w = u then row u else 0)) := by
        intro u hu
        rw [← Finset.mul_sum]
        congr 1
        have hfirst : (∑ v ∈ At, F u v * (if w = v then (1 : ℝ) else 0)) =
            if w ∈ At then F u w else 0 := by
          by_cases hw : w ∈ At
          · rw [if_pos hw]
            rw [Finset.sum_eq_single w]
            · simp
            · intro v _ hv
              simp [show w ≠ v from fun h => hv h.symm]
            · intro h
              exact absurd hw h
          · rw [if_neg hw]
            apply Finset.sum_eq_zero
            intro v hv
            have hwv : w ≠ v := by
              intro h
              apply hw
              rw [h]
              exact hv
            simp [hwv]
        have hsecond : (∑ v ∈ At, F u v * (if w = u then (1 : ℝ) else 0)) =
            if w = u then row u else 0 := by
          by_cases hwu : w = u
          · simp [hwu, row]
          · simp [hwu]
        have hsplit : (∑ v ∈ At, F u v * pairDemand u v w) =
            (∑ v ∈ At, F u v * (if w = v then (1 : ℝ) else 0)) -
              (∑ v ∈ At, F u v * (if w = u then (1 : ℝ) else 0)) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro v _
          unfold pairDemand
          ring
        rw [hsplit, hfirst, hsecond]
      rw [Finset.sum_congr rfl hinner]
      have hsum1 : (∑ u ∈ At, ((-b u) / row u) * (if w ∈ At then F u w else 0)) =
          if w ∈ At then -rho w else 0 := by
        by_cases hw : w ∈ At
        · rw [if_pos hw]
          simp only [if_pos hw]
          have hneg : (∑ u ∈ At, ((-b u) / row u) * F u w) = -rho w := by
            unfold rho
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro u hu
            have hru : row u ≠ 0 := ne_of_gt (hrowpos u hu)
            field_simp [hru]
          simpa using hneg
        · rw [if_neg hw]
          apply Finset.sum_eq_zero
          intro u _
          simp [hw]
      have hsum2 : (∑ u ∈ At, ((-b u) / row u) * (if w = u then row u else 0)) =
          if w ∈ At then -b w else 0 := by
        by_cases hw : w ∈ At
        · rw [if_pos hw]
          rw [Finset.sum_eq_single w]
          · rw [if_pos rfl]
            have hru : row w ≠ 0 := ne_of_gt (hrowpos w hw)
            field_simp [hru]
          · intro u hu huw
            have hwu : w ≠ u := fun h => huw h.symm
            simp [hwu]
          · intro h
            exact absurd hw h
        · rw [if_neg hw]
          apply Finset.sum_eq_zero
          intro u hu
          have hwu : w ≠ u := by
            intro h
            apply hw
            rw [h]
            exact hu
          simp [hwu]
      have hsplitSum : (∑ u ∈ At, ((-b u) / row u) *
            ((if w ∈ At then F u w else 0) - (if w = u then row u else 0))) =
          (∑ u ∈ At, ((-b u) / row u) * (if w ∈ At then F u w else 0)) -
            (∑ u ∈ At, ((-b u) / row u) * (if w = u then row u else 0)) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro u _
        ring
      rw [hsplitSum, hsum1, hsum2]
      by_cases hw : w ∈ At
      · simp only [if_pos hw, r]
        ring
      · have hbw : b w = 0 := hb_out w hw
        simp [r, hw, hbw]
    have hf1_bound : ∀ e : Fin m, |f1 e| ≤ 4 * κ * c e := by
      intro e
      have hcoef : ∀ u ∈ At, |(-b u) / row u| ≤ 4 := by
        intro u hu
        have hrow := hrowpos u hu
        have hm := hmass u hu
        have hb := hb_d u
        have hdu : 1 ≤ d u := hd u
        have h1 : |(-b u) / row u| = |b u| / row u := by
          rw [abs_div, abs_neg, abs_of_pos hrow]
        have h2 : |b u| / row u ≤ d u / row u :=
          div_le_div_of_nonneg_right hb (le_of_lt hrow)
        have h3 : d u / row u ≤ 4 := by
          rw [div_le_iff₀ hrow]
          nlinarith
        linarith
      have h1 : |f1 e| ≤
          ∑ u ∈ At, ∑ v ∈ At, |((-b u) / row u) * f u v e| := by
        change |∑ u ∈ At, ∑ v ∈ At, ((-b u) / row u) * f u v e| ≤ _
        calc
          |∑ u ∈ At, ∑ v ∈ At, ((-b u) / row u) * f u v e|
              ≤ ∑ u ∈ At, |∑ v ∈ At, ((-b u) / row u) * f u v e| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ u ∈ At, ∑ v ∈ At, |((-b u) / row u) * f u v e| := by
                apply Finset.sum_le_sum
                intro u _
                exact Finset.abs_sum_le_sum_abs _ _
      have h2 : (∑ u ∈ At, ∑ v ∈ At, |((-b u) / row u) * f u v e|) ≤
          ∑ u ∈ At, ∑ v ∈ At, 4 * |f u v e| := by
        apply Finset.sum_le_sum
        intro u hu
        apply Finset.sum_le_sum
        intro v _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hcoef u hu) (abs_nonneg _)
      have h3 : (∑ u ∈ At, ∑ v ∈ At, 4 * |f u v e|) ≤
          4 * ∑ u : Fin n, ∑ v : Fin n, |f u v e| := by
        have hsubset : (∑ u ∈ At, ∑ v ∈ At, |f u v e|) ≤
            ∑ u : Fin n, ∑ v : Fin n, |f u v e| := by
          calc
            (∑ u ∈ At, ∑ v ∈ At, |f u v e|)
                ≤ ∑ u ∈ At, ∑ v : Fin n, |f u v e| := by
                  apply Finset.sum_le_sum
                  intro u _
                  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ At)
                    (fun v _ _ => abs_nonneg _)
            _ ≤ ∑ u : Fin n, ∑ v : Fin n, |f u v e| :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ At)
                    (fun u _ _ => Finset.sum_nonneg (fun v _ => abs_nonneg _))
        calc
          (∑ u ∈ At, ∑ v ∈ At, 4 * |f u v e|)
              = 4 * ∑ u ∈ At, ∑ v ∈ At, |f u v e| := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro u _
                rw [Finset.mul_sum]
          _ ≤ 4 * ∑ u : Fin n, ∑ v : Fin n, |f u v e| :=
                mul_le_mul_of_nonneg_left hsubset (by norm_num)
      calc
        |f1 e| ≤ ∑ u ∈ At, ∑ v ∈ At, |((-b u) / row u) * f u v e| := h1
        _ ≤ ∑ u ∈ At, ∑ v ∈ At, 4 * |f u v e| := h2
        _ ≤ 4 * ∑ u : Fin n, ∑ v : Fin n, |f u v e| := h3
        _ ≤ 4 * (κ * c e) := mul_le_mul_of_nonneg_left (hfedge e) (by norm_num)
        _ = 4 * κ * c e := by ring
    let fTot : Fin m → ℝ := fun e => f1 e + g2 e
    refine ⟨fTot, ?_, ?_⟩
    · intro w
      have h1 := hinflow_f1_eq w
      have hg := hg2_inflow w
      change G.inflow (f1 + g2) w = b w
      rw [G.inflow_add, h1, hg]
      ring
    · intro e
      have hf1 := hf1_bound e
      have hg := hg2_edge e
      have htri : |fTot e| ≤ |f1 e| + |g2 e| := by
        change |f1 e + g2 e| ≤ _
        exact abs_add_le _ _
      calc
        |fTot e| ≤ |f1 e| + |g2 e| := htri
        _ ≤ 4 * κ * c e + 1 * c e := add_le_add hf1 hg
        _ = (4 * κ + 1) * c e := by ring

end BlockFlow.Approx
