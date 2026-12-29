import Engine.Library.MassTree

/-! Sampling a valid mass tree using uniformly distributed natural tickets.
Each natural leaf count represents that many copies of a fixed positive
rational unit. Zero counts and zero-total subtrees are allowed. -/

namespace Engine.Library.MassTree.Tree

open scoped BigOperators

variable {h : Nat} {t : Tree h} {u : ℚ} {n : Nat} {count : Path h → Nat}

/-- The total of a valid tree whose leaves are integral multiples of a fixed unit. -/
theorem total_eq_ticket_count (hv : t.Valid)
    (hc : ∀ p, t.weight p = u * (count p : ℚ)) :
    t.total = u * ((∑ p, count p : Nat) : ℚ) := by
  rw [total_eq_sum hv, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => hc p

/-- A leaf starts at an integral multiple of the same unit. -/
theorem offset_eq_ticket_offset (hv : t.Valid)
    (hc : ∀ p, t.weight p = u * (count p : ℚ)) (p : Path h) :
    ∃ a : Nat, t.offset p = u * (a : ℚ) := by
  induction t with
  | leaf w => exact ⟨0, by simp [offset]⟩
  | @fork h s l r ihl ihr =>
    have hl (q : Path h) : l.weight q = u * (count (false, q) : ℚ) := hc (false, q)
    have hr (q : Path h) : r.weight q = u * (count (true, q) : ℚ) := hc (true, q)
    obtain ⟨b, p⟩ := p
    cases b
    · exact ihl hv.2.1 hl p
    · obtain ⟨a, ha⟩ := ihr hv.2.2 hr p
      refine ⟨(∑ q : Path h, count (false, q)) + a, ?_⟩
      change l.total + r.offset p = _
      rw [total_eq_ticket_count hv.2.1 hl, ha, Nat.cast_add, mul_add]

/-- Natural tickets for one leaf form a half-open natural interval of
length equal to the leaf count. Its right endpoint is bounded by the
total number of tickets. -/
theorem ticket_interval (hv : t.Valid) (hu : 0 < u)
    (hc : ∀ p, t.weight p = u * (count p : ℚ))
    (hn : t.total = u * (n : ℚ)) (p : Path h) :
    ∃ a : Nat, a + count p ≤ n ∧
      ∀ i : Nat, i < n →
        (t.select (u * (i : ℚ)) = p ↔ a ≤ i ∧ i < a + count p) := by
  obtain ⟨a, ha⟩ := offset_eq_ticket_offset hv hc p
  refine ⟨a, ?_, ?_⟩
  · have hb := (offset_bounds hv p).2
    rw [ha, hc p, hn, ← mul_add, ← Nat.cast_add] at hb
    exact Nat.cast_le.mp ((mul_le_mul_iff_right₀ hu).mp hb)
  · intro i hi
    have hpos : 0 ≤ u * (i : ℚ) := mul_nonneg hu.le (Nat.cast_nonneg i)
    have hlt : u * (i : ℚ) < t.total := by
      rw [hn]
      exact (mul_lt_mul_iff_right₀ hu).mpr (Nat.cast_lt.mpr hi)
    rw [select_eq_iff hv hpos hlt p, ha, hc p, ← mul_add, ← Nat.cast_add,
      mul_le_mul_iff_right₀ hu, mul_lt_mul_iff_right₀ hu, Nat.cast_le, Nat.cast_lt]

/-- Exact cardinality of the tickets selecting a specified path. This
also proves that a zero-count leaf cannot be selected. -/
theorem card_ticket_fiber (hv : t.Valid) (hu : 0 < u)
    (hc : ∀ p, t.weight p = u * (count p : ℚ))
    (hn : t.total = u * (n : ℚ)) (p : Path h) :
    ((Finset.range n).filter (fun i : Nat => t.select (u * (i : ℚ)) = p)).card =
      count p := by
  obtain ⟨a, ha, hi⟩ := ticket_interval hv hu hc hn p
  have he : (Finset.range n).filter (fun i : Nat => t.select (u * (i : ℚ)) = p) =
      Finset.Ico a (a + count p) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hin, hsel⟩
      exact (hi i hin).mp hsel
    · rintro ⟨hla, hra⟩
      have hin : i < n := lt_of_lt_of_le hra ha
      exact ⟨hin, (hi i hin).mpr ⟨hla, hra⟩⟩
  rw [he, Nat.card_Ico, Nat.add_sub_cancel_left]

/-- The same fiber cardinality on the finite type of admissible tickets. -/
theorem card_fin_ticket_fiber (hv : t.Valid) (hu : 0 < u)
    (hc : ∀ p, t.weight p = u * (count p : ℚ))
    (hn : t.total = u * (n : ℚ)) (p : Path h) :
    (Finset.univ.filter (fun i : Fin n => t.select (u * (i.val : ℚ)) = p)).card =
      count p := by
  rw [← card_ticket_fiber hv hu hc hn p]
  have he : (Finset.univ.filter (fun i : Fin n => t.select (u * (i.val : ℚ)) = p)).map
      Fin.valEmbedding = (Finset.range n).filter (fun i : Nat => t.select (u * (i : ℚ)) = p) := by
    ext i
    rw [Finset.mem_map, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j.isLt, (Finset.mem_filter.mp hj).2⟩
    · rintro ⟨hi, hp⟩
      exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
  rw [← he, Finset.card_map]

/-- The uniform law on the natural tickets in `[0,n)`. -/
def uniformTicketLaw (n : Nat) (hn : 0 < n) : Independent.Law (Fin n) :=
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  Independent.Law.uniform (Fin n)

theorem total_pos_of_tickets (hu : 0 < u) (hn : t.total = u * (n : ℚ))
    (hp : 0 < n) : 0 < t.total := by
  rw [hn]
  exact mul_pos hu (Nat.cast_pos.mpr hp)

/-- A uniform ticket has exactly the path law of the binary mass decisions. -/
theorem uniformTicketLaw_map_select (hv : t.Valid) (hu : 0 < u)
    (hc : ∀ p, t.weight p = u * (count p : ℚ))
    (hn : t.total = u * (n : ℚ)) (hp : 0 < n) :
    (uniformTicketLaw n hp).map (fun i => t.select (u * (i.val : ℚ))) =
      t.law hv (total_pos_of_tickets hu hn hp) := by
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hp
  apply Independent.Law.mass_ext
  intro p
  rw [Independent.Law.map_mass, uniformTicketLaw, Independent.Law.uniform_event,
    card_fin_ticket_fiber hv hu hc hn p, Fintype.card_fin, law_mass,
    hc p, hn, mul_div_mul_left _ _ hu.ne']

/-- The probability of selecting a leaf is its count divided by the total count. -/
theorem pathMass_eq_ticket_fraction (hv : t.Valid) (hu : 0 < u)
    (hc : ∀ p, t.weight p = u * (count p : ℚ))
    (hn : t.total = u * (n : ℚ)) (hp : 0 < n) (p : Path h) :
    t.pathMass p = (count p : ℚ) / n := by
  rw [pathMass_eq_normalized hv (total_pos_of_tickets hu hn hp), hc p, hn,
    mul_div_mul_left _ _ hu.ne']

/-- Averaging a payoff over all natural tickets gives exactly the
recursive expected payoff of the mass tree. -/
theorem ticket_mean_eq_descendMean (hv : t.Valid) (hu : 0 < u)
    (hc : ∀ p, t.weight p = u * (count p : ℚ))
    (hn : t.total = u * (n : ℚ)) (hp : 0 < n) (f : Path h → ℚ) :
    (∑ i ∈ Finset.range n, f (t.select (u * (i : ℚ)))) / n =
      t.descendMean f := by
  rw [← law_mean t hv (total_pos_of_tickets hu hn hp),
    ← uniformTicketLaw_map_select hv hu hc hn hp, Independent.Law.mean_map]
  simp only [Independent.Law.mean, Rat.cast_id, uniformTicketLaw,
    Independent.Law.uniform_mass, Fintype.card_fin, one_div, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => f (t.select (u * (i : ℚ)))) n]
  ring

end Engine.Library.MassTree.Tree
