import Applications.Estimator

open scoped BigOperators

namespace Applications.CoverBuild

open Engine.Independent Workshop.Moment RoundingClient

variable {n D : ℕ}

abbrev Grid (n D : ℕ) := Fin n × Fin D
abbrev Data (n : ℕ) := Fin n → Fin n → ℕ

def gridLaw (hn : 0 < n) (hD : 0 < D) : Law (Grid n D) where
  mass _ := 1 / ((n : ℚ) * D)
  nonneg _ := by positivity
  total := by
    have h₁ : (0 : ℚ) < n := by exact_mod_cast hn
    have h₂ : (0 : ℚ) < D := by exact_mod_cast hD
    simp [Grid, Fintype.card_prod]
    field_simp

def event (data : Data n) (v : Fin n) (z : Grid n D) : Bool :=
  decide (z.2.val < data z.1 v)

def enumerate (n D : ℕ) : List (Grid n D) :=
  (List.finRange n).flatMap fun i => (List.finRange D).map fun t => (i, t)

private theorem mem_enumerate (z : Grid n D) : z ∈ enumerate n D := by
  obtain ⟨i, t⟩ := z
  simp [enumerate]

private theorem probability (hn : 0 < n) (hD : 0 < D) (data : Data n) (v : Fin n)
    (hd : ∀ i, data i v ≤ D) :
    hitProbability (gridLaw hn hD) (event data v) =
      (∑ i, (data i v : ℚ)) / ((n : ℚ) * D) := by
  rw [hitProbability, Fintype.sum_prod_type, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [event, decide_eq_true_eq, gridLaw, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_one_div]
  congr 1
  by_cases h : data i v < D
  · have eq : Finset.univ.filter (fun t : Fin D => t.val < data i v) =
        Finset.Iio (⟨data i v, h⟩ : Fin D) := by
      ext t
      simp [Fin.lt_def]
    rw [eq, Fin.card_Iio]
  · have eq : data i v = D := by have := hd i; omega
    simp [eq, Fin.is_lt]

/-- Select a concrete sequence from the finite grid using conditional estimates. -/
def choose (hn : 0 < n) (hD : 0 < D) (K : ℚ) (x y : Data n) : List (Grid n D) :=
  let first : Grid n D := (⟨0, hn⟩, ⟨0, hD⟩)
  EstimatorClient.sample (gridLaw hn hD) (event y) (event x)
    first ((enumerate n D).filter fun z => decide (z ≠ first)) n K

theorem choose_spec (hn : 0 < n) (hD : 0 < D) {K : ℚ} (hK : 0 ≤ K) (x y : Data n)
    (hx : ∀ i v, x i v ≤ D) (hy : ∀ i j, y i j ≤ D)
    (budget : ∀ v, (∑ i, (x i v : ℚ)) ≤ K * D)
    (cover : ∀ j, (D : ℚ) ≤ ∑ i, (y i j : ℚ)) :
    (choose hn hD K x y).length = draws n ∧
    ∀ v, 1 ≤ hits (event y v) (choose hn hD K x y) ∧
      hits (event x v) (choose hn hD K x y) ≤ loadBound n K := by
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  apply EstimatorClient.sample_spec hn (Fintype.card_fin n) hK
  · intro j
    rw [probability hn hD y j (fun i => hy i j)]
    calc
      _ = (D : ℚ) / ((n : ℚ) * D) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (cover j) (by positivity)
  · intro v
    rw [probability hn hD x v (fun i => hx i v)]
    calc
      _ ≤ (K * D) / ((n : ℚ) * D) :=
        div_le_div_of_nonneg_right (budget v) (by positivity)
      _ = _ := by field_simp
  · intro z
    simp [mem_enumerate, or_not]


def centers (x : Data n) (zs : List (Grid n D)) (v : Fin n) : Finset (Fin n) :=
  (zs.filter (event x v)).toFinset.image Prod.fst

def assemble (x : Data n) (zs : List (Grid n D)) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun v => i ∈ centers x zs v

/-- A cluster contains every vertex selected at least once at its center. -/
def build (hn : 0 < n) (hD : 0 < D) (K : ℚ) (x y : Data n) :
    Fin n → Finset (Fin n) :=
  assemble x (choose hn hD K x y)

private theorem member {x : Data n} {zs : List (Grid n D)} {i v : Fin n} :
    v ∈ assemble x zs i ↔ ∃ z ∈ zs, event x v z = true ∧ z.1 = i := by
  simp only [assemble, Finset.mem_filter, Finset.mem_univ, true_and, centers,
    Finset.mem_image, List.mem_toFinset, List.mem_filter]
  exact ⟨fun ⟨z, ⟨hz, h⟩, hi⟩ => ⟨z, hz, h, hi⟩,
    fun ⟨z, hz, h, hi⟩ => ⟨z, ⟨hz, h⟩, hi⟩⟩

theorem build_spec (hn : 0 < n) (hD : 0 < D)
    (d : Fin n → Fin n → ℚ) (r Δ K : ℚ) (hK : 0 ≤ K)
    (x y : Data n) (hx : ∀ i v, x i v ≤ D) (hy : ∀ i j, y i j ≤ D)
    (consistent : ∀ i j v, d j v ≤ r → y i j ≤ x i v)
    (support : ∀ i v, 0 < x i v → d i v ≤ Δ)
    (budget : ∀ v, (∑ i, (x i v : ℚ)) ≤ K * D)
    (cover : ∀ j, (D : ℚ) ≤ ∑ i, (y i j : ℚ)) :
    let clusters := build hn hD K x y
    (∀ i v, v ∈ clusters i → d i v ≤ Δ) ∧
    (∀ j, ∃ i, ∀ v, d j v ≤ r → v ∈ clusters i) ∧
    ∀ v, (Finset.univ.filter fun i => v ∈ clusters i).card ≤ loadBound n K := by
  let zs := choose hn hD K x y
  have good := (choose_spec hn hD hK x y hx hy budget cover).2
  refine ⟨?_, ?_, ?_⟩
  · intro i v hv
    obtain ⟨z, _, hit, eq⟩ := member.mp hv
    have h : z.2.val < x z.1 v := of_decide_eq_true hit
    exact eq ▸ support z.1 v (by omega)
  · intro j
    have h : 0 < (zs.filter (event y j)).length := (good j).1
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp h)
    obtain ⟨hz, hit⟩ := List.mem_filter.mp hz
    have capture : z.2.val < y z.1 j := of_decide_eq_true hit
    exact ⟨z.1, fun v hv => member.mpr
      ⟨z, hz, decide_eq_true (capture.trans_le (consistent _ _ _ hv)), rfl⟩⟩
  · intro v
    have eq : Finset.univ.filter (fun i => v ∈ build hn hD K x y i) = centers x zs v := by
      ext i
      simp [build, assemble, zs]
    rw [eq]
    exact (Finset.card_image_le.trans (List.toFinset_card_le _)).trans (good v).2

private def diagonal : Data 2 := fun i j => if i = j then 1 else 0

#guard (List.finRange 2).map
  (fun i => (build (n := 2) (D := 1) (by decide) (by decide) 1 diagonal diagonal i).card) ==
  [1, 1]

end Applications.CoverBuild
