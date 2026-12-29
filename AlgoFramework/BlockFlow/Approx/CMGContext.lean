import BlockFlow.Approx.CMGRound

/-!
# Cut-matching context and positive-weight active vertices

LRW App. A initialization and round parameters (D18). The actual degree dW is
zero on vertices outside A and may be zero on vertices in A. Those vertices
remain in the removed-set bookkeeping and fair-cut graph. Only positive-weight
vertices enter the projection partition and the potential. The flow matrix on
all Fin n indices uses the padded weighting max(1,dW), equal to the true
weight on all active vertices of an integral-capacity instance.
-/

namespace BlockFlow.Approx

open BlockFlow BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

/-- Fixed parameters of a cut-matching game. Positive degree is at least one,
as holds for capacities at least one. -/
structure CMGContext (G : Digraph n m) (c : Fin m → ℝ) where
  Ptop : Fin n → ℕ
  A : Finset (Fin n)
  T : ℕ
  φ : ℝ
  cap_pos : ∀ e, 0 < c e
  degree_gap : ∀ v, 0 < dW G c Ptop A v → 1 ≤ dW G c Ptop A v
  rounds_ge : 3 ≤ T
  phi_pos : 0 < φ

namespace CMGContext

variable (C : CMGContext G c)

/-- The fixed vertex weighting of the game. -/
noncomputable def weight : Fin n → ℝ := dW G c C.Ptop C.A

/-- Pad zero-weight indices for the flow-matrix algebra. -/
noncomputable def padded : Fin n → ℝ := fun v => max 1 (C.weight v)

/-- The positive-weight vertices still active after the removal R. -/
noncomputable def active (R : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact (C.A \ R).filter fun v => 0 < C.weight v

/-- The true weight of a vertex set. -/
noncomputable def volume (R : Finset (Fin n)) : ℝ := cutDemand C.weight R

/-- Fairness error chosen for T rounds, as in LRW's round parameters. -/
noncomputable def ε : ℝ := 1 / (18 * (C.T : ℝ) ^ 2)

/-- The balance threshold, at which the algorithm returns the removed set. -/
def balanced (R : Finset (Fin n)) : Prop := C.volume C.A / (6 * C.T) ≤ C.volume R

-- Sketch: The actual degree is a sum of nonnegative edge capacities.
theorem weight_nonneg (v : Fin n) : 0 ≤ C.weight v :=
  x4e_dW_nonneg G c C.cap_pos C.Ptop C.A v

-- Sketch: The actual degree is defined to be zero outside A.
theorem weight_outside {v : Fin n} (hv : v ∉ C.A) : C.weight v = 0 := by
  simp [weight, dW, hv]

-- Sketch: A maximum with one is always at least one.
theorem padded_ge_one (v : Fin n) : 1 ≤ C.padded v := le_max_left _ _

-- Sketch: Unfold the filter on positive-degree vertices.
theorem mem_active {R : Finset (Fin n)} {v : Fin n} :
    v ∈ C.active R ↔ v ∈ C.A ∧ v ∉ R ∧ 0 < C.weight v := by
  simp [active, and_assoc]

-- Sketch: Every active vertex lies in the remaining set.
theorem active_subset {R : Finset (Fin n)} : C.active R ⊆ C.A \ R := by
  intro v hv
  have h := C.mem_active.mp hv
  exact Finset.mem_sdiff.mpr ⟨h.1, h.2.1⟩

-- Sketch: Removing another set deletes exactly its active vertices.
theorem active_union (R S : Finset (Fin n)) : C.active (R ∪ S) = C.active R \ S := by
  ext v
  simp [mem_active, and_assoc]
  tauto

-- Sketch: The positive-degree assumption makes padding inactive on every active index.
theorem padded_eq {R : Finset (Fin n)} {v : Fin n} (hv : v ∈ C.active R) :
    C.padded v = C.weight v := max_eq_right (C.degree_gap v (C.mem_active.mp hv).2.2)

-- Sketch: Nonnegative weight, no positivity, and membership in the remaining set imply zero.
theorem weight_zero_of_inactive {R : Finset (Fin n)} {v : Fin n}
    (hv : v ∈ C.A \ R) (h : v ∉ C.active R) : C.weight v = 0 := by
  have hn : ¬ 0 < C.weight v := fun hpos =>
    h (C.mem_active.mpr ⟨(Finset.mem_sdiff.mp hv).1, (Finset.mem_sdiff.mp hv).2, hpos⟩)
  exact le_antisymm (le_of_not_gt hn) (C.weight_nonneg v)

-- Sketch: Remove the zero-weight vertices and use equality of actual and padded weight
-- on the remaining terms. This also transfers the balance and per-round cut bounds.
theorem active_mass (R S : Finset (Fin n)) :
    cutDemand C.padded (S ∩ C.active R) = C.volume (S ∩ (C.A \ R)) := by
  unfold cutDemand volume
  calc
    (∑ v ∈ S ∩ C.active R, C.padded v) = ∑ v ∈ S ∩ C.active R, C.weight v := by
      exact Finset.sum_congr rfl (fun v hv => C.padded_eq (Finset.mem_inter.mp hv).2)
    _ = ∑ v ∈ S ∩ (C.A \ R), C.weight v := by
      refine Finset.sum_subset ?_ ?_
      · intro v hv
        exact Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp hv).1, C.active_subset (Finset.mem_inter.mp hv).2⟩
      · intro v hv hn
        exact C.weight_zero_of_inactive (Finset.mem_inter.mp hv).2
          (fun ha => hn (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, ha⟩))

-- Sketch: The padded active weighting agrees pointwise with the restricted true weighting,
-- including zero-degree vertices in A ∖ R.
theorem restrict_active (R : Finset (Fin n)) :
    (fun v => if v ∈ C.active R then C.padded v else 0) =
      (fun v => if v ∈ C.A \ R then C.weight v else 0) := by
  funext v
  by_cases hv : v ∈ C.active R
  · simp [hv, C.active_subset hv, C.padded_eq hv]
  · by_cases h : v ∈ C.A \ R
    · simp [hv, h, C.weight_zero_of_inactive h hv]
    · simp [hv, h]

-- Sketch: Every actual volume is nonnegative.
theorem volume_nonneg (S : Finset (Fin n)) : 0 ≤ C.volume S :=
  x4e_cutDemand_nonneg C.weight_nonneg S

-- Sketch: A positive round budget makes the prescribed ε positive and no larger than 1/18.
theorem ε_pos : 0 < C.ε := by
  unfold ε
  have ht : (3 : ℝ) ≤ C.T := by exact_mod_cast C.rounds_ge
  have hpos : (0 : ℝ) < C.T := by linarith
  positivity

-- Sketch: Use T ≥ 3, hence T² ≥ 1, in the denominator.
theorem ε_le : C.ε ≤ 1 / 18 := by
  unfold ε
  have ht : (3 : ℝ) ≤ C.T := by exact_mod_cast C.rounds_ge
  have hpos : (0 : ℝ) < C.T := by linarith
  rw [div_le_iff₀ (by positivity : 0 < 18 * (C.T : ℝ) ^ 2)]
  nlinarith

-- Sketch: Substitute the chosen ε and simplify the factors.
theorem ε_cut : 3 * C.ε * C.φ = C.φ / (6 * (C.T : ℝ) ^ 2) := by
  unfold ε
  ring

-- Sketch: If no active vertex remains, then d(A ∖ R)=0 and d(R)=d(A), which meets the
-- balance threshold since T≥3. Thus every unbalanced state has an active partition.
theorem active_nonempty {R : Finset (Fin n)} (hRA : R ⊆ C.A) (hbal : ¬ C.balanced R) :
    (C.active R).Nonempty := by
  by_contra h
  have hempty := Finset.not_nonempty_iff_eq_empty.mp h
  have hm := C.active_mass R univ
  have hzero : C.volume (C.A \ R) = 0 := by simpa [hempty, cutDemand] using hm.symm
  have hsum : C.volume (C.A \ R) + C.volume R = C.volume C.A :=
    x4e_cutDemand_sdiff_add C.weight_nonneg hRA
  rw [hzero, zero_add] at hsum
  apply hbal
  unfold balanced
  rw [← hsum]
  have ht : (3 : ℝ) ≤ C.T := by exact_mod_cast C.rounds_ge
  rw [div_le_iff₀ (by positivity : 0 < 6 * (C.T : ℝ))]
  nlinarith [C.volume_nonneg R]

end CMGContext

-- Sketch: A positive dW is a nonempty weighted degree sum. Any edge in that sum contributes
-- at least one. The context can therefore be instantiated with the original integral capacities.
theorem cmg_degree_gap_of_cap_one (G : Digraph n m) (c : Fin m → ℝ) (hc : ∀ e, 1 ≤ c e)
    (Ptop : Fin n → ℕ) (A : Finset (Fin n)) (v : Fin n) (h : 0 < dW G c Ptop A v) :
    1 ≤ dW G c Ptop A v := by
  classical
  unfold dW at h ⊢
  split_ifs at h ⊢
  · unfold degIn at h ⊢
    set E := univ.filter (fun e => (CrossP G Ptop e ∨ CrossS G A e) ∧
      ((G.tail e = v ∧ G.head e ≠ v) ∨ (G.head e = v ∧ G.tail e ≠ v)))
    have hne : E.Nonempty := by
      by_contra hn
      simp [Finset.not_nonempty_iff_eq_empty.mp hn] at h
    obtain ⟨e, he⟩ := hne
    exact (hc e).trans (Finset.single_le_sum (fun e _ => (zero_le_one.trans (hc e))) he)
  · linarith

end BlockFlow.Approx
