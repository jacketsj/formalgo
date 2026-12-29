import Bench.Padding

open scoped BigOperators

namespace PartitionClient

open MetricTrial RoundingTrial

def coreTest {n : ℕ} (d : Fin n → Fin n → ℚ) (r : ℚ)
    (a : Fin n → Option (Fin n)) (i j : Fin n) : Bool :=
  decide (a j = some i) &&
    (List.finRange n).all (fun k => decide (d j k ≤ r → a k = none ∨ a k = some i))

theorem coreTest_spec {n : ℕ} (d : Fin n → Fin n → ℚ) (r : ℚ)
    (a : Fin n → Option (Fin n)) (i j : Fin n) :
    coreTest d r a i j = true ↔ Core d r a i j := by
  simp only [coreTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange, true_implies, Core]
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨h, fun k i' hk ha => ?_⟩
    simpa [ha] using hh k hk
  · rintro ⟨h, hh⟩
    refine ⟨h, fun k hk => ?_⟩
    cases ha : a k with
    | none => exact Or.inl rfl
    | some i' => exact Or.inr (congrArg some (hh k i' hk ha))

def expansionTest {n : ℕ} (d : Fin n → Fin n → ℚ) (r : ℚ)
    (a : Fin n → Option (Fin n)) (i v : Fin n) : Bool :=
  (List.finRange n).any (fun j => coreTest d r a i j && decide (d j v ≤ r / 2))

theorem expansionTest_spec {n : ℕ} (d : Fin n → Fin n → ℚ) (r : ℚ)
    (a : Fin n → Option (Fin n)) (i v : Fin n) :
    expansionTest d r a i v = true ↔ v ∈ Expansion d r a i := by
  simp [expansionTest, List.any_eq_true, coreTest_spec, Expansion]

/-- Use the first expanded cluster containing the vertex, or its own singleton. -/
def label {n : ℕ} (d : Fin n → Fin n → ℚ) (r : ℚ)
    (a : Fin n → Option (Fin n)) (v : Fin n) : Fin n ⊕ Fin n :=
  match (List.finRange n).find? (fun i => expansionTest d r a i v) with
  | some i => .inl i
  | none => .inr v

theorem label_left {n : ℕ} (d : Fin n → Fin n → ℚ) (r : ℚ)
    (a : Fin n → Option (Fin n))
    (symm : ∀ u v, d u v = d v u)
    (triangle : ∀ u v w, d u w ≤ d u v + d v w) (i v : Fin n) :
    label d r a v = .inl i ↔ v ∈ Expansion d r a i := by
  unfold label
  cases h : (List.finRange n).find? (fun j => expansionTest d r a j v) with
  | none =>
    simp only [reduceCtorEq, false_iff]
    intro hi
    have hno := List.find?_eq_none.mp h i (List.mem_finRange i)
    simp [(expansionTest_spec d r a i v).mpr hi] at hno
  | some j =>
    have ht : expansionTest d r a j v = true := List.find?_some (p := fun k => expansionTest d r a k v) h
    have hj := (expansionTest_spec d r a j v).mp ht
    simp only [Sum.inl.injEq]
    constructor
    · rintro rfl
      exact hj
    · intro hi
      by_contra hne
      exact (Set.disjoint_left.mp (expansion_disjoint d r a symm triangle hne)) hj hi

theorem label_right {n : ℕ} (d : Fin n → Fin n → ℚ) (r : ℚ)
    (a : Fin n → Option (Fin n)) {v i : Fin n} (h : label d r a v = .inr i) :
    v = i := by
  unfold label at h
  split at h <;> simp_all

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

def drawLabel {n D : ℕ} (d : Fin n → Fin n → ℚ) (r : ℚ)
    (y : Fin n → Fin n → ℕ) (zs : List (Fin n × Fin D)) (v : Fin n) : Fin n ⊕ Fin n :=
  label d r (fun j => firstCenter y j zs) v

open Classical in
/-- The explicitly computed partition satisfies the same radius and pointwise
padding guarantees as the abstract expanded-core partition. -/
theorem executable_padding {n D : ℕ} (hn : 0 < n) (hD : 0 < D)
    (d : Fin n → Fin n → ℚ) (r Δ : ℚ)
    (hr : 0 ≤ r) (hΔ : 0 ≤ Δ) (diag : ∀ j, d j j = 0)
    (symm : ∀ u v, d u v = d v u)
    (triangle : ∀ u v w, d u w ≤ d u v + d v w)
    (x y : Fin n → Fin n → ℕ) (hx : ∀ i j, x i j ≤ D)
    (consistent : ∀ i v j, d v j ≤ r → y i v ≤ x i j)
    (support : ∀ i j, 0 < x i j → d i j ≤ Δ)
    (budget : ∀ j, (∑ i, (x i j : ℚ)) ≤ D)
    {q : ℚ} (hq : 0 ≤ q) (coverage : ∀ j, q * D ≤ ∑ i, (y i j : ℚ)) :
    (∀ (zs : List (Fin n × Fin D)) v i, drawLabel d r y zs v = Sum.inl i → d i v ≤ Δ) ∧
    (∀ (zs : List (Fin n × Fin D)) v i, drawLabel d r y zs v = Sum.inr i → v = i ∧ d i v ≤ Δ) ∧
    ∀ j, q / 4 ≤ independent (gridWeight n D) n (fun zs =>
        if ∀ v, d j v ≤ r / 2 → drawLabel d r y zs v = drawLabel d r y zs j then 1 else 0) := by
  classical
  have locality (zs : List (Fin n × Fin D)) (v i : Fin n)
      (ha : firstCenter y v zs = some i) (j : Fin n) (hj : d v j ≤ r) :
      d i j ≤ Δ :=
    support i j (lt_of_lt_of_le (firstCenter_support y zs ha) (consistent i v j hj))
  have fiber (zs : List (Fin n × Fin D)) (i v : Fin n) :=
    label_left d r (fun j => firstCenter y j zs) symm triangle i v
  refine ⟨?_, ?_, ?_⟩
  · intro zs v i hv
    exact expansion_radius d r Δ _ hr (locality zs) ((fiber zs i v).mp hv)
  · intro zs v i hv
    have he := label_right d r _ hv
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
      have half : d j j ≤ r / 2 := by rw [diag]; positivity
      have same : ∀ v, d j v ≤ r / 2 → drawLabel d r y zs v = drawLabel d r y zs j :=
        fun v hv => ((fiber zs i v).mpr ⟨j, hi, hv⟩).trans
          ((fiber zs i j).mpr ⟨j, hi, half⟩).symm
      rw [if_pos same]
    · split <;> norm_num

private def discrete (u v : Fin 3) : ℚ := if u = v then 0 else 1
private def demoWeights (i v : Fin 3) : ℕ := if i = v then 1 else 0

#guard (List.finRange 3).map (drawLabel discrete 0 demoWeights
    ([(0, 0), (2, 0), (0, 0)] : List (Fin 3 × Fin 1))) =
  [Sum.inl 0, Sum.inr 1, Sum.inl 2]

end PartitionClient
