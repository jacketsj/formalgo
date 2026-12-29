import BlockFlow.Gen.Shortcut.Arc

/-!
# Incidence and balance facts for weighted arc lists

Positive nonloop arc records permit a local pairing at every balanced
vertex with nonzero degree. Their incident count is a natural rank for
the pairing loop. Parallel occurrences are counted separately.
-/

namespace BlockFlow.Gen.Shortcut

open Finset

variable {V : Type*} [DecidableEq V]

/-- Total amount of records satisfying an endpoint predicate. -/
noncomputable def mass (es : List (Arc V)) (p : Arc V → Prop) [DecidablePred p] : ℝ :=
  (es.map fun e => if p e then e.amount else 0).sum

-- Sketch: A positive amount contributes to the sum if it meets the predicate;
-- every other contribution is nonnegative.
omit [DecidableEq V] in
theorem mass_nonneg {es : List (Arc V)} (h : ∀ a ∈ es, a.Valid)
    (p : Arc V → Prop) [DecidablePred p] : 0 ≤ mass es p := by
  unfold mass
  apply List.sum_nonneg
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  split_ifs
  · exact (h a ha).1.le
  · exact le_rfl

-- Sketch: A positive matching record is bounded by the sum of nonnegative
-- records, so the mass can vanish only if none match. Conversely then all
-- terms are zero.
omit [DecidableEq V] in
theorem mass_zero_iff {es : List (Arc V)} (h : ∀ a ∈ es, a.Valid)
    (p : Arc V → Prop) [DecidablePred p] : mass es p = 0 ↔ ∀ a ∈ es, ¬ p a := by
  constructor
  · intro hz a ha hp
    have hnonneg : ∀ x ∈ es.map (fun a => if p a then a.amount else 0), 0 ≤ x := by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      split_ifs
      · exact (h b hb).1.le
      · exact le_rfl
    have hmem : a.amount ∈ es.map (fun a => if p a then a.amount else 0) :=
      List.mem_map.mpr ⟨a, ha, if_pos hp⟩
    have hle := List.single_le_sum hnonneg a.amount hmem
    unfold mass at hz
    linarith [(h a ha).1]
  · intro hp
    unfold mass
    have he : es.map (fun a => if p a then a.amount else 0) = es.map (fun _ => (0 : ℝ)) := by
      apply List.map_congr_left
      intro a ha
      exact if_neg (hp a ha)
    simp [he]

-- Sketch: The net imbalance is incoming mass minus outgoing mass.
theorem balance_eq_mass (es : List (Arc V)) (v : V) :
    balance es v = mass es (fun a => a.head = v) - mass es (fun a => a.tail = v) := by
  induction es with
  | nil => simp [balance, mass]
  | cons a es ih =>
    simp only [balance, mass, List.map_cons, List.sum_cons, Arc.contribution] at ih ⊢
    linarith

-- Sketch: All incidences are nonnegative natural counts. The rank vanishes
-- exactly when no record touches the vertex.
theorem degree_zero_iff (es : List (Arc V)) (v : V) : degree es v = 0 ↔
    ∀ a ∈ es, a.head ≠ v ∧ a.tail ≠ v := by
  unfold degree
  rw [List.sum_eq_zero_iff]
  constructor
  · intro hz a ha
    have he := hz _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
    unfold Arc.incidence at he
    by_cases hh : a.head = v <;> by_cases ht : a.tail = v <;> simp_all
  · intro h x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    simp [Arc.incidence, (h a ha).1, (h a ha).2]

-- Sketch: At a balanced vertex the two directional masses coincide. If
-- either vanishes, both vanish and there are no incidences. Otherwise each
-- positive mass ensures a corresponding incoming or outgoing record.
theorem balanced_pair {es : List (Arc V)} {v : V} (hvalid : ∀ a ∈ es, a.Valid)
    (hbal : balance es v = 0) (hdeg : 0 < degree es v) :
    (∃ a ∈ es, a.head = v) ∧ (∃ b ∈ es, b.tail = v) := by
  rw [balance_eq_mass] at hbal
  have he : mass es (fun a => a.head = v) = mass es (fun a => a.tail = v) := sub_eq_zero.mp hbal
  have hnozero : mass es (fun a => a.head = v) ≠ 0 := by
    intro hz
    have hhead := (mass_zero_iff hvalid (fun a => a.head = v)).mp hz
    have htail := (mass_zero_iff hvalid (fun a => a.tail = v)).mp (he.symm.trans hz)
    exact (ne_of_gt hdeg) ((degree_zero_iff es v).mpr (fun a ha => ⟨hhead a ha, htail a ha⟩))
  constructor
  · by_contra hnone
    exact hnozero ((mass_zero_iff hvalid (fun a => a.head = v)).mpr
      (fun a ha hv => hnone ⟨a, ha, hv⟩))
  · by_contra hnone
    exact hnozero (he.trans ((mass_zero_iff hvalid (fun a => a.tail = v)).mpr
      (fun a ha hv => hnone ⟨a, ha, hv⟩)))

-- Sketch: Permuting records does not change their net sum.
theorem balance_perm {es fs : List (Arc V)} (h : es.Perm fs) (v : V) : balance es v = balance fs v :=
  by unfold balance; exact (h.map (fun a : Arc V => a.contribution v)).sum_eq

-- Sketch: Permuting records also preserves their summed incidences.
theorem degree_perm {es fs : List (Arc V)} (h : es.Perm fs) (v : V) : degree es v = degree fs v :=
  by unfold degree; exact (h.map (fun a : Arc V => a.incidence v)).sum_eq

-- Sketch: Each record contributes at most twice to the total degree of any vertex
-- set: once for its tail and once for its head. Sum those incidence estimates.
theorem degree_sum_le (es : List (Arc V)) (U : Finset V) : ∑ v ∈ U, degree es v ≤ 2 * es.length := by
  induction es with
  | nil => simp [degree]
  | cons a es ih =>
    have ha : ∑ v ∈ U, a.incidence v ≤ 2 := by
      unfold Arc.incidence
      rw [sum_add_distrib]
      have hfun (x : V) : (∑ v ∈ U, if x = v then (1 : ℕ) else 0) ≤ 1 := by
        rw [Finset.sum_ite_eq]
        split_ifs <;> omega
      exact (Nat.add_le_add (hfun a.head) (hfun a.tail)).trans (by decide)
    simp only [degree, List.map_cons, List.sum_cons, sum_add_distrib, List.length_cons] at ih ⊢
    exact (Nat.add_le_add ha ih).trans (by omega)

-- Sketch: The minimum degree times the number of vertices is at most the sum
-- of their degrees. Hence it is bounded by twice the live record count divided
-- by the size of the active vertex set.
theorem min_degree_le (es : List (Arc V)) {U : Finset V} {v : V}
    (hv : v ∈ U) (hmin : ∀ w ∈ U, degree es v ≤ degree es w) :
    degree es v ≤ (2 * es.length) / U.card := by
  apply (Nat.le_div_iff_mul_le (card_pos.mpr ⟨v, hv⟩)).mpr
  calc
    _ = ∑ _ ∈ U, degree es v := by simp [mul_comm]
    _ ≤ ∑ w ∈ U, degree es w := sum_le_sum hmin
    _ ≤ _ := degree_sum_le es U

end BlockFlow.Gen.Shortcut
