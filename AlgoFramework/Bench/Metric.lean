import Trials.Labels

namespace MetricTrial

variable {V : Type*}

/-- The center is assigned at the core, and every assigned point within the
conflict radius has that same center. -/
def Core (d : V → V → ℚ) (r : ℚ) (a : V → Option V) (i j : V) : Prop :=
  a j = some i ∧ ∀ j' i', d j j' ≤ r → a j' = some i' → i' = i

/-- The cluster at a center consists of the half-radius balls of its cores. -/
def Expansion (d : V → V → ℚ) (r : ℚ) (a : V → Option V) (i : V) : Set V :=
  {x | ∃ j, Core d r a i j ∧ d j x ≤ r / 2}

theorem expansion_disjoint (d : V → V → ℚ) (r : ℚ) (a : V → Option V)
    (symm : ∀ x y, d x y = d y x)
    (triangle : ∀ x y z, d x z ≤ d x y + d y z)
    {i i' : V} (hne : i ≠ i') :
    Disjoint (Expansion d r a i) (Expansion d r a i') := by
  refine Set.disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨j, hj, hjx⟩ := hx
  obtain ⟨j', hj', hj'x⟩ := hy
  have h := triangle j x j'
  rw [symm x j'] at h
  exact hne (hj.2 j' i' (by linarith) hj'.1).symm

theorem expansion_radius (d : V → V → ℚ) (r Δ : ℚ) (a : V → Option V)
    (hr : 0 ≤ r)
    (locality : ∀ j i, a j = some i → ∀ x, d j x ≤ r → d i x ≤ Δ)
    {i x : V} (hx : x ∈ Expansion d r a i) : d i x ≤ Δ := by
  obtain ⟨j, hj, hjx⟩ := hx
  exact locality j i hj.1 x (by linarith)

/-- Fibers of the returned map form the partition. Left tags label expanded
clusters, and right tags label singleton fibers at uncovered points. -/
theorem padded_partition (d : V → V → ℚ) (r Δ : ℚ) (a : V → Option V)
    (hr : 0 ≤ r)
    (symm : ∀ x y, d x y = d y x)
    (triangle : ∀ x y z, d x z ≤ d x y + d y z)
    (locality : ∀ j i, a j = some i → ∀ x, d j x ≤ r → d i x ≤ Δ) :
    ∃ label : V → V ⊕ V,
      (∀ x i, label x = Sum.inl i ↔ x ∈ Expansion d r a i) ∧
      (∀ x y, label x = Sum.inr y → x = y) ∧
      (∀ x i, label x = Sum.inl i → d i x ≤ Δ) ∧
      ∀ i j, Core d r a i j → ∀ x, d j x ≤ r / 2 → label x = Sum.inl i := by
  classical
  let label (x : V) : V ⊕ V :=
    if h : ∃ i, x ∈ Expansion d r a i then Sum.inl (Classical.choose h) else Sum.inr x
  have fiber (x i : V) : label x = Sum.inl i ↔ x ∈ Expansion d r a i := by
    by_cases h : ∃ i, x ∈ Expansion d r a i
    · simp only [label, dif_pos h, Sum.inl.injEq]
      constructor
      · rintro rfl
        exact Classical.choose_spec h
      · intro hi
        by_contra hne
        exact (Set.disjoint_left.mp (expansion_disjoint d r a symm triangle hne))
          (Classical.choose_spec h) hi
    · simp only [label, dif_neg h, reduceCtorEq, false_iff]
      exact fun hi => h ⟨i, hi⟩
  refine ⟨label, fiber, ?_, ?_, ?_⟩
  · intro x y hxy
    by_cases h : ∃ i, x ∈ Expansion d r a i
    · simp [label, h] at hxy
    · simpa [label, h] using hxy
  · intro x i hxi
    exact expansion_radius d r Δ a hr locality ((fiber x i).mp hxi)
  · intro i j hj x hx
    exact (fiber x i).mpr ⟨j, hj, hx⟩

/-- The rounded labels give center-indexed clusters for the metric LP. Each
ball is contained in one cluster, with an overlap bound counting centers. -/
theorem sparse_cover {n : ℕ} (p : Labels.LP n n n) (hn : 0 < n)
    (d : Fin n → Fin n → ℚ) (r Δ K : ℚ)
    (balls : ∀ i v, v ∈ p.sets i ↔ d i v ≤ r)
    (allowed : ∀ i v, p.allowed i v ↔ d i v ≤ Δ)
    (feasible : Labels.feasible p K 1) :
    ∃ cluster : Fin n → Finset (Fin n),
      (∀ i v, v ∈ cluster i → d i v ≤ Δ) ∧
      (∀ i, ∃ j, ∀ v, d i v ≤ r → v ∈ cluster j) ∧
      ∀ v, ((Finset.univ.filter (fun i => v ∈ cluster i)).card : ℚ) ≤ (n : ℚ) * K := by
  classical
  obtain ⟨radius, coverage, overlap⟩ := Labels.sparseRound_spec p hn feasible
  let cluster (i : Fin n) := Finset.univ.filter (fun v => i ∈ Labels.sparseRound p v)
  have mem (i v : Fin n) : v ∈ cluster i ↔ i ∈ Labels.sparseRound p v := by
    simp [cluster]
  refine ⟨cluster, ?_, ?_, ?_⟩
  · intro i v hv
    exact (allowed i v).mp (radius v i ((mem i v).mp hv))
  · intro i
    obtain ⟨j, hj⟩ := coverage i
    exact ⟨j, fun v hv => (mem j v).mpr (hj v ((balls i v).mpr hv))⟩
  · intro v
    have eq : Finset.univ.filter (fun i => v ∈ cluster i) = Labels.sparseRound p v := by
      ext i
      simp [mem]
    rw [eq]
    exact overlap v

end MetricTrial
