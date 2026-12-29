import Bench.Metric
import Bench.Rounding

namespace PaddingTrial

open scoped BigOperators
open MetricTrial RoundingTrial

private theorem firstCenter_support {n D : ℕ} (y : Fin n → Fin n → ℕ)
    (zs : List (Fin n × Fin D)) {i v : Fin n}
    (h : firstCenter y v zs = some i) : 0 < y i v := by
  induction zs with
  | nil => simp [firstCenter] at h
  | cons z zs ih =>
    by_cases capture : z.2.val < y z.1 v
    · have eq : z.1 = i := by simpa [firstCenter, capture] using h
      subst i
      omega
    · exact ih (by simpa [firstCenter, capture] using h)

open Classical in
/-- Each sequence of draws determines a radius-bounded partition. Every vertex
has its half-radius ball contained in a single block with probability at least
q/4 under n independent uniform draws. -/
theorem grid_padded_decomposition {n D : ℕ} (hn : 0 < n) (hD : 0 < D)
    (d : Fin n → Fin n → ℚ) (r Δ : ℚ)
    (hr : 0 ≤ r) (hΔ : 0 ≤ Δ) (diag : ∀ j, d j j = 0)
    (symm : ∀ u v, d u v = d v u)
    (triangle : ∀ u v w, d u w ≤ d u v + d v w)
    (x y : Fin n → Fin n → ℕ) (hx : ∀ i j, x i j ≤ D)
    (consistent : ∀ i v j, d v j ≤ r → y i v ≤ x i j)
    (support : ∀ i j, 0 < x i j → d i j ≤ Δ)
    (budget : ∀ j, (∑ i, (x i j : ℚ)) ≤ D)
    {q : ℚ} (hq : 0 ≤ q) (coverage : ∀ j, q * D ≤ ∑ i, (y i j : ℚ)) :
    ∃ label : List (Fin n × Fin D) → Fin n → Fin n ⊕ Fin n,
      (∀ zs v i, label zs v = Sum.inl i → d i v ≤ Δ) ∧
      (∀ zs v i, label zs v = Sum.inr i → v = i ∧ d i v ≤ Δ) ∧
      ∀ j, q / 4 ≤ independent (gridWeight n D) n (fun zs =>
        if ∀ v, d j v ≤ r / 2 → label zs v = label zs j then 1 else 0) := by
  classical
  have locality (zs : List (Fin n × Fin D)) (v i : Fin n)
      (ha : firstCenter y v zs = some i) (j : Fin n) (hj : d v j ≤ r) :
      d i j ≤ Δ :=
    support i j (lt_of_lt_of_le (firstCenter_support y zs ha) (consistent i v j hj))
  let partition (zs : List (Fin n × Fin D)) :=
    padded_partition d r Δ (fun v => firstCenter y v zs) hr symm triangle (locality zs)
  let label (zs : List (Fin n × Fin D)) := Classical.choose (partition zs)
  have properties (zs : List (Fin n × Fin D)) := Classical.choose_spec (partition zs)
  refine ⟨label, ?_, ?_, ?_⟩
  · intro zs v i hv
    exact (properties zs).2.2.1 v i hv
  · intro zs v i hv
    have he := (properties zs).2.1 v i hv
    exact ⟨he, by simpa [he, diag] using hΔ⟩
  · intro j
    have self : d j j ≤ r := by simpa [diag] using hr
    have reversed (i v) (hv : d j v ≤ r) : y i v ≤ x i j :=
      consistent i v j (by simpa [symm v j] using hv)
    refine (metric_core_probability hn hD d r j self y (fun i => x i j)
      (fun i => hx i j) reversed hq (coverage j) (budget j)).trans ?_
    apply independent_mono _ (fun _ => by unfold gridWeight; positivity)
    intro zs
    split
    · rename_i hcore
      obtain ⟨i, hi⟩ := hcore
      have padded := (properties zs).2.2.2 i j hi
      have half : d j j ≤ r / 2 := by rw [diag]; positivity
      have same : ∀ v, d j v ≤ r / 2 → label zs v = label zs j :=
        fun v hv => (padded v hv).trans (padded j half).symm
      rw [if_pos same]
    · split <;> norm_num

end PaddingTrial
