import BlockFlow.Approx.Repair.Setting

/-!
# Cut size and boundary bounds for the D22 final fair cut

LRW App. B's singleton-source comparison, with the D22 repair parameters.
The sum of the outer source degrees is precisely the original induced
boundary of R. A fair cut in the auxiliary graph costs at most 1+ε times
the source singleton, while its original-edge and t-edge contributions
bound respectively the boundary of B and the weight of B ∖ R.
-/

namespace BlockFlow.Approx.Repair

open BlockFlow BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)

-- Sketch: Swap sums over edges and surviving vertices. Each crossing induced edge has
-- exactly one outer endpoint in A ∖ R and contributes its capacity there; every other
-- edge contributes zero.
theorem outer_sum_boundary (A R : Finset (Fin n)) :
    cutDemand (outer G c A R) A = G.boundary (indCap G c A) R := by
  classical
  unfold cutDemand outer
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.sdiff_subset]
  unfold capTo Digraph.boundary
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hA : G.tail e ∈ A ∧ G.head e ∈ A
  · have hcap : indCap G c A e = c e := by simp [indCap, hA]
    rw [hcap]
    by_cases ht : G.tail e ∈ R <;> by_cases hh : G.head e ∈ R
    · simp [Digraph.Crosses, ht, hh]
      apply Finset.sum_eq_zero
      intro v hv
      have hvR := (Finset.mem_sdiff.mp hv).2
      have ht' : G.tail e ≠ v := fun h => hvR (h ▸ ht)
      have hh' : G.head e ≠ v := fun h => hvR (h ▸ hh)
      simp [ht', hh']
    · have hmem : G.head e ∈ A \ R := Finset.mem_sdiff.mpr ⟨hA.2, hh⟩
      rw [if_pos (show G.Crosses R e by exact Or.inl ⟨ht, hh⟩)]
      have heq : ∀ v ∈ A \ R,
          ((G.tail e = v ∧ G.head e ∈ R ∧ v ∉ R) ∨
            (G.head e = v ∧ G.tail e ∈ R ∧ v ∉ R)) ↔ G.head e = v := by
        intro v hv
        simp [ht, hh, (Finset.mem_sdiff.mp hv).2]
      calc
        _ = ∑ v ∈ A \ R, if G.head e = v then c e else 0 := by
          exact Finset.sum_congr rfl (fun v hv => by simp [heq v hv])
        _ = c e := by simp [hmem]
    · have hmem : G.tail e ∈ A \ R := Finset.mem_sdiff.mpr ⟨hA.1, ht⟩
      rw [if_pos (show G.Crosses R e by exact Or.inr ⟨ht, hh⟩)]
      have heq : ∀ v ∈ A \ R,
          ((G.tail e = v ∧ G.head e ∈ R ∧ v ∉ R) ∨
            (G.head e = v ∧ G.tail e ∈ R ∧ v ∉ R)) ↔ G.tail e = v := by
        intro v hv
        simp [ht, hh, (Finset.mem_sdiff.mp hv).2]
      calc
        _ = ∑ v ∈ A \ R, if G.tail e = v then c e else 0 := by
          exact Finset.sum_congr rfl (fun v hv => by simp [heq v hv])
        _ = c e := by simp [hmem]
    · simp [Digraph.Crosses, ht, hh]
  · simp [indCap, hA]

-- Sketch: The total source budget is the original boundary of R plus the extra degree term.
theorem source_sum (P : Fin n → ℕ) (A R : Finset (Fin n)) (ε φ : ℝ) :
    cutDemand (source G c P A R ε φ) A =
      G.boundary (indCap G c A) R + ε * φ * cutDemand (dW G c P A) A := by
  unfold cutDemand source
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact congrArg (fun x => x + ε * φ * ∑ v ∈ A, dW G c P A v) (outer_sum_boundary G c A R)

-- Sketch: On a subset B of A the sink capacities are 12φd exactly on B ∖ R.
theorem sink_sum (P : Fin n → ℕ) (A R B : Finset (Fin n)) (φ : ℝ) (hBA : B ⊆ A) :
    cutDemand (sink G c P A R φ) B = 12 * φ * cutDemand (dW G c P A) (B \ R) := by
  unfold cutDemand sink
  rw [Finset.sum_ite_mem, ← Finset.mul_sum]
  have heq : B ∩ (A \ R) = B \ R := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hBA h.1, h.2⟩⟩
  rw [heq]

-- Sketch: Apply `fair_mincut` with the source singleton and substitute its total source
-- budget. Decompose the cut's four edge types; its original-edge and t-edge summands
-- lower-bound the asserted terms and the other summands are nonnegative.
theorem repair_cut {P : Fin n → ℕ} {A R : Finset (Fin n)} {ε φ : ℝ}
    {S : Finset (Fin (n + 3))} {f : Fin (m + (n + (n + n))) → ℝ}
    (h : Setting G c P A R ε φ S f) :
    G.boundary (indCap G c A) (trimB A S) +
      12 * φ * cutDemand (dW G c P A) (trimB A S \ R) ≤
      (1 + ε) * (G.boundary (indCap G c A) R + ε * φ * cutDemand (dW G c P A) A) := by
  classical
  let sw := source G c P A R ε φ
  let tw := sink G c P A R φ
  let γ := ε * φ / 2
  let cap := auxCap G c P A γ sw tw
  have hc : ∀ e, 0 ≤ cap e := x4e_auxCap_nonneg G c h.hc P A
    (div_nonneg (mul_nonneg h.hε0.le h.hφ.le) (by norm_num))
    (source_nonneg G c h.hc P A R h.hε0.le h.hφ.le)
    (sink_nonneg G c h.hc P A R h.hφ.le)
  have hmin := fair_mincut (auxGraph G) cap (by linarith [h.hε0] : 1 ≤ 1 + ε)
    hc h.fair {Fin.natAdd n 1} (by simp) (by simp)
  rw [show (auxGraph G).boundary cap {Fin.natAdd n 1} = cutDemand sw A from
    x4e_boundary_singleton_s G c P A γ sw tw] at hmin
  change (auxGraph G).boundary cap S ≤ (1 + ε) * cutDemand (source G c P A R ε φ) A at hmin
  rw [source_sum] at hmin
  have hsplit : (auxGraph G).boundary cap S =
      (∑ e : Fin m, if (auxGraph G).Crosses S (x4e_oEdge n m e) then cap (x4e_oEdge n m e) else 0) +
      (∑ v : Fin n, if (auxGraph G).Crosses S (x4e_xEdge n m v) then cap (x4e_xEdge n m v) else 0) +
      (∑ v : Fin n, if (auxGraph G).Crosses S (x4e_sEdge n m v) then cap (x4e_sEdge n m v) else 0) +
      (∑ v : Fin n, if (auxGraph G).Crosses S (x4e_tEdge n m v) then cap (x4e_tEdge n m v) else 0) :=
    x4e_sum_edges (fun e => if (auxGraph G).Crosses S e then cap e else 0)
  rw [hsplit] at hmin
  have ho := x4e_boundary_orig G c P A γ sw tw S
  have ht := x4e_boundary_t G c P A γ sw tw S h.fair.2.1
  change (∑ e : Fin m, if (auxGraph G).Crosses S (x4e_oEdge n m e)
    then cap (x4e_oEdge n m e) else 0) = _ at ho
  change (∑ v : Fin n, if (auxGraph G).Crosses S (x4e_tEdge n m v)
    then cap (x4e_tEdge n m v) else 0) = ∑ v ∈ trimB A S, tw v at ht
  rw [ho, ht] at hmin
  have htw : (∑ v ∈ trimB A S, tw v) = 12 * φ * cutDemand (dW G c P A) (trimB A S \ R) :=
    sink_sum G c P A R (trimB A S) φ (Finset.filter_subset _ _)
  rw [htw] at hmin
  have hx : 0 ≤ ∑ v : Fin n,
      if (auxGraph G).Crosses S (x4e_xEdge n m v) then cap (x4e_xEdge n m v) else 0 :=
    Finset.sum_nonneg (fun v _ => by split_ifs; exact hc _; exact le_rfl)
  have hs : 0 ≤ ∑ v : Fin n,
      if (auxGraph G).Crosses S (x4e_sEdge n m v) then cap (x4e_sEdge n m v) else 0 :=
    Finset.sum_nonneg (fun v _ => by split_ifs; exact hc _; exact le_rfl)
  linarith only [hmin, hx, hs]

-- Sketch: A crossing edge of the entire removed union crosses either R or B.
theorem repair_boundary_union {P : Fin n → ℕ} {A R : Finset (Fin n)} {ε φ : ℝ}
    {S : Finset (Fin (n + 3))} {f : Fin (m + (n + (n + n))) → ℝ}
    (h : Setting G c P A R ε φ S f) :
    G.boundary (indCap G c A) (R ∪ trimB A S) ≤
      G.boundary (indCap G c A) R + G.boundary (indCap G c A) (trimB A S) :=
  cmg_boundary_union_le G (indCap G c A) (cmg_indCap_nonneg G c (fun e => (h.hc e).le) A) _ _

end BlockFlow.Approx.Repair
