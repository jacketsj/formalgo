import BlockFlow.Approx.Repair.Setting

/-!
# Restricting a fair-pair flow to the original edges outside its cut

The common flow argument of LRW App. A.2 and App. B (D22). Recall that
`auxGraph` uses one input edge per original edge followed by the x-, s-,
and t-terminal edges. Discard all flows incident to the cut B = S ∩ A.
The remaining original flows retain their capacity bound. The removed
boundary flow and the source edge both certify net outflow, up to the x-
and t-edge capacities. This lemma is agnostic to the choice of sw and tw.
-/

namespace BlockFlow.Approx.Repair

open BlockFlow Finset

variable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)

/-- The original-edge flow after all edges incident to B have been removed. -/
noncomputable def restrictOrig (B : Finset (Fin n))
    (f : Fin (m + (n + (n + n))) → ℝ) : Fin m → ℝ :=
  fun e => if G.tail e ∈ B ∨ G.head e ∈ B then 0 else f (x4e_oEdge n m e)

-- Sketch: The auxiliary capacity of an original edge is its induced capacity.
private theorem original_cap (P : Fin n → ℕ) (A : Finset (Fin n))
    (γ : ℝ) (sw tw : Fin n → ℝ) (e : Fin m) :
    auxCap G c P A γ sw tw (x4e_oEdge n m e) = indCap G c A e := by
  rw [x4e_auxCap_oEdge]
  rfl

-- Sketch: A feasible fair-pair flow has the induced capacity bound on original edges;
-- replacing some entries by zero only reduces the absolute edge flow.
theorem restrictOrig_cap {P : Fin n → ℕ} {A : Finset (Fin n)} {γ α : ℝ}
    {sw tw : Fin n → ℝ} {S : Finset (Fin (n + 3))} {f : Fin (m + (n + (n + n))) → ℝ}
    (h : FairPair (auxGraph G) (auxCap G c P A γ sw tw)
      (Fin.natAdd n 1) (Fin.natAdd n 2) α S f) (B : Finset (Fin n)) (e : Fin m) :
    |restrictOrig G B f e| ≤ indCap G c A e := by
  have hc := h.2.2.1 (x4e_oEdge n m e)
  rw [original_cap] at hc
  unfold restrictOrig
  split_ifs
  · rw [abs_zero]
    exact (abs_nonneg _).trans hc
  · exact hc

-- Sketch: The retained flow is zero on edges outside A and on every edge incident to B.
-- Therefore no nonzero contribution to inflow is possible outside A ∖ B.
theorem restrictOrig_zero_outside {P : Fin n → ℕ} {A : Finset (Fin n)} {γ α : ℝ}
    {sw tw : Fin n → ℝ} {S : Finset (Fin (n + 3))} {f : Fin (m + (n + (n + n))) → ℝ}
    (h : FairPair (auxGraph G) (auxCap G c P A γ sw tw)
      (Fin.natAdd n 1) (Fin.natAdd n 2) α S f) (B : Finset (Fin n))
    {v : Fin n} (hv : v ∉ A \ B) : G.inflow (restrictOrig G B f) v = 0 := by
  have hzero : ∀ e, G.tail e = v ∨ G.head e = v → restrictOrig G B f e = 0 := by
    intro e he
    by_cases hvA : v ∈ A
    · have hvB : v ∈ B := by
        by_contra hh
        exact hv (Finset.mem_sdiff.mpr ⟨hvA, hh⟩)
      have heB : G.tail e ∈ B ∨ G.head e ∈ B := by
        rcases he with ht | hh
        · exact Or.inl (ht ▸ hvB)
        · exact Or.inr (hh ▸ hvB)
      simp [restrictOrig, heB]
    · have heA : ¬ (G.tail e ∈ A ∧ G.head e ∈ A) := by
        intro ha
        rcases he with ht | hh
        · exact hvA (ht ▸ ha.1)
        · exact hvA (hh ▸ ha.2)
      have hcap := restrictOrig_cap G c h B e
      rw [show indCap G c A e = 0 by simp [indCap, heA]] at hcap
      exact abs_eq_zero.mp (le_antisymm hcap (abs_nonneg _))
  unfold Digraph.inflow
  apply Finset.sum_eq_zero
  intro e _
  by_cases ht : G.tail e = v
  · simp [hzero e (Or.inl ht)]
  · by_cases hh : G.head e = v
    · simp [hzero e (Or.inr hh)]
    · simp [ht, hh]

-- Sketch: A surviving vertex lost only original edges from B. Each of those edges
-- provided inflow of at least its capacity divided by α, by fairness. Compare the
-- two incident-edge sums directly, so the statement also handles zero capacities.
private theorem inflow_lost_boundary {P : Fin n → ℕ} {A : Finset (Fin n)} {γ α : ℝ}
    {sw tw : Fin n → ℝ} {S : Finset (Fin (n + 3))} {f : Fin (m + (n + (n + n))) → ℝ}
    (h : FairPair (auxGraph G) (auxCap G c P A γ sw tw)
      (Fin.natAdd n 1) (Fin.natAdd n 2) α S f)
    {v : Fin n} (hv : v ∈ A \ trimB A S) :
    G.inflow (restrictOrig G (trimB A S) f) v + capTo G (indCap G c A) (trimB A S) v / α ≤
      G.inflow (fun e => f (x4e_oEdge n m e)) v := by
  classical
  let B := trimB A S
  let cap := indCap G c A
  let g := restrictOrig G B f
  let fi := fun e => f (x4e_oEdge n m e)
  have hvB : v ∉ B := (Finset.mem_sdiff.mp hv).2
  have hvS : Fin.castAdd 3 v ∉ S := fun hS =>
    hvB (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1, hS⟩)
  have hcap_eq : capTo G cap B v / α =
      ∑ e, if (G.tail e = v ∧ G.head e ∈ B) ∨ (G.head e = v ∧ G.tail e ∈ B)
        then cap e / α else 0 := by
    unfold capTo
    rw [Finset.sum_div, Finset.sum_filter]
    simp [hvB]
  change G.inflow g v + capTo G cap B v / α ≤ G.inflow fi v
  rw [hcap_eq]
  unfold Digraph.inflow
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  by_cases ht : G.tail e = v <;> by_cases hh : G.head e = v
  · simp [ht, hh, hvB]
  · by_cases hhB : G.head e ∈ B
    · have hhS : Fin.castAdd 3 (G.head e) ∈ S := (Finset.mem_filter.mp hhB).2
      have hfair := (h.2.2.2.2 (x4e_oEdge n m e)).2
        (by simpa [x4e_head_oEdge] using hhS)
        (by simpa [x4e_tail_oEdge, ht] using hvS)
      rw [original_cap] at hfair
      simp [ht, hh, hhB, g, fi, restrictOrig, cap] at ⊢
      exact hfair
    · simp [ht, hh, hvB, hhB, g, fi, restrictOrig]
  · by_cases htB : G.tail e ∈ B
    · have htS : Fin.castAdd 3 (G.tail e) ∈ S := (Finset.mem_filter.mp htB).2
      have hfair := (h.2.2.2.2 (x4e_oEdge n m e)).1
        (by simpa [x4e_tail_oEdge] using htS)
        (by simpa [x4e_head_oEdge, hh] using hvS)
      rw [original_cap] at hfair
      simp [ht, hh, htB, g, fi, restrictOrig, cap] at ⊢
      exact hfair
    · simp [ht, hh, htB, hvB, g, fi, restrictOrig]
  · simp [ht, hh]

-- Sketch: At an original surviving vertex, conservation in H gives inflow on the
-- original edges equal to minus the three terminal flows. The s-edge enters from S,
-- so is at least sw/α by fairness. The x- and t-edge flows have magnitude at most
-- γdW and tw respectively. The removed original boundary loses another capTo(B)/α.
theorem restrictOrig_inflow_le {P : Fin n → ℕ} {A : Finset (Fin n)} {γ α : ℝ}
    {sw tw : Fin n → ℝ} {S : Finset (Fin (n + 3))} {f : Fin (m + (n + (n + n))) → ℝ}
    (h : FairPair (auxGraph G) (auxCap G c P A γ sw tw)
      (Fin.natAdd n 1) (Fin.natAdd n 2) α S f)
    {v : Fin n} (hv : v ∈ A \ trimB A S) :
    G.inflow (restrictOrig G (trimB A S) f) v ≤
      γ * dW G c P A v + tw v - sw v / α - capTo G (indCap G c A) (trimB A S) v / α := by
  have hvA := (Finset.mem_sdiff.mp hv).1
  have hvS : Fin.castAdd 3 v ∉ S := fun hS =>
    (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨hvA, hS⟩)
  have hB := inflow_lost_boundary G c h hv
  obtain ⟨hsS, _, hcap, hcons, hfair⟩ := h
  have hcons0 := hcons (Fin.castAdd 3 v) (x4e_castAdd_ne_natAdd v 1) (x4e_castAdd_ne_natAdd v 2)
  rw [x4e_auxGraph_inflow_cast] at hcons0
  have hfx := hcap (x4e_xEdge n m v)
  have hft := hcap (x4e_tEdge n m v)
  rw [x4e_auxCap_xEdge] at hfx
  rw [x4e_auxCap_tEdge, if_pos hvA] at hft
  have hfx' : -f (x4e_xEdge n m v) ≤ γ * dW G c P A v :=
    (neg_le_abs _).trans (by simpa [dW, hvA] using hfx)
  have hft' : -f (x4e_tEdge n m v) ≤ tw v := (neg_le_abs _).trans hft
  have hfs := (hfair (x4e_sEdge n m v)).1
    (by simpa [x4e_tail_sEdge] using hsS) (by simpa [x4e_head_sEdge] using hvS)
  rw [x4e_auxCap_sEdge, if_pos hvA] at hfs
  linarith only [hB, hcons0, hfx', hft', hfs]

end BlockFlow.Approx.Repair
