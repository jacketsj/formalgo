import Mathlib

/-!
# Weighted arc shortcuts

A balanced transshipment vertex can be eliminated by sending the minimum
of one incoming and one outgoing arc through a shortcut. This local
operation preserves net imbalance and never increases the number of
arc records. A loop need not be retained because its net contribution
is zero. This construction provides a sparse endpoint decomposition
without explicitly storing paths.
-/

namespace BlockFlow.Gen.Shortcut

variable {V : Type*} [DecidableEq V]

/-- An oriented weighted arc, permitting parallel records. -/
structure Arc (V : Type*) where
  tail : V
  head : V
  amount : ℝ

namespace Arc

/-- A retained arc is positive and not a loop. -/
def Valid (a : Arc V) : Prop := 0 < a.amount ∧ a.tail ≠ a.head

/-- Net inflow contribution of a single arc. -/
def contribution (a : Arc V) (v : V) : ℝ :=
  (if a.head = v then a.amount else 0) - (if a.tail = v then a.amount else 0)

/-- Count each incidence, including both incidences if there is a loop. -/
def incidence (a : Arc V) (v : V) : ℕ :=
  (if a.head = v then 1 else 0) + (if a.tail = v then 1 else 0)

/-- Amount used when splicing two adjacent arcs. -/
noncomputable def taken (a b : Arc V) : ℝ := min a.amount b.amount

/-- The leftover record after removing an amount, if locally positive. -/
noncomputable def leftover (a : Arc V) (q : ℝ) : List (Arc V) :=
  if q < a.amount then [{a with amount := a.amount - q}] else []

/-- The shortcut record, omitted when it is a self-loop. -/
noncomputable def joined (a b : Arc V) (q : ℝ) : List (Arc V) :=
  if a.tail = b.head then [] else [⟨a.tail, b.head, q⟩]

/-- The replacement for an incoming arc a and outgoing arc b. -/
noncomputable def splice (a b : Arc V) : List (Arc V) :=
  a.leftover (a.taken b) ++ b.leftover (a.taken b) ++ a.joined b (a.taken b)

-- Sketch: Both arcs are positive, hence their smaller weight is positive,
-- and it is bounded by each of the two amounts.
omit [DecidableEq V] in
theorem taken_bounds {a b : Arc V} (ha : a.Valid) (hb : b.Valid) :
    0 < a.taken b ∧ a.taken b ≤ a.amount ∧ a.taken b ≤ b.amount :=
  ⟨lt_min ha.1 hb.1, min_le_left _ _, min_le_right _ _⟩

-- Sketch: At most one remainder is nonempty, since the matched amount equals
-- one of the original weights. The shortcut contributes at most one record.
theorem splice_length (a b : Arc V) : (a.splice b).length ≤ 2 := by
  unfold splice leftover joined taken
  by_cases h : a.amount ≤ b.amount
  · simp [min_eq_left h]
    split_ifs <;> simp
  · simp [min_eq_right (le_of_not_ge h)]
    split_ifs <;> simp

-- Sketch: A retained remainder keeps its endpoints and has positive difference
-- of weights. The shortcut has positive matched weight, and self-loops are omitted.
theorem splice_valid {a b : Arc V} (ha : a.Valid) (hb : b.Valid) :
    ∀ e ∈ a.splice b, e.Valid := by
  intro e he
  have hq := (taken_bounds ha hb).1
  unfold splice at he
  simp only [List.mem_append] at he
  rcases he with (he | he) | he
  · unfold leftover at he
    split_ifs at he with h
    · have he' := List.mem_singleton.mp he
      subst e
      exact ⟨sub_pos.mpr h, ha.2⟩
    · simp at he
  · unfold leftover at he
    split_ifs at he with h
    · have he' := List.mem_singleton.mp he
      subst e
      exact ⟨sub_pos.mpr h, hb.2⟩
    · simp at he
  · unfold joined at he
    split_ifs at he with h
    · simp at he
    · have he' := List.mem_singleton.mp he
      subst e
      exact ⟨hq, h⟩

-- Sketch: The remainder endpoints are unchanged and the new arc takes the
-- tail of a and head of b. Any endpoint restrictions of this form are preserved.
theorem splice_endpoints {a b : Arc V} {P Q : V → Prop}
    (ha : P a.tail ∧ Q a.head) (hb : P b.tail ∧ Q b.head) :
    ∀ e ∈ a.splice b, P e.tail ∧ Q e.head := by
  intro e he
  unfold splice at he
  simp only [List.mem_append] at he
  rcases he with (he | he) | he
  · unfold leftover at he
    split_ifs at he
    · obtain rfl := List.mem_singleton.mp he
      exact ha
    · simp at he
  · unfold leftover at he
    split_ifs at he
    · obtain rfl := List.mem_singleton.mp he
      exact hb
    · simp at he
  · unfold joined at he
    split_ifs at he
    · simp at he
    · obtain rfl := List.mem_singleton.mp he
      exact ⟨ha.1, hb.2⟩

end Arc

/-- Sum the signed contributions on a vertex over an arc list. -/
def balance (es : List (Arc V)) (v : V) : ℝ := (es.map fun e => e.contribution v).sum

/-- Number of incident arc ends, counting parallel records separately. -/
def degree (es : List (Arc V)) (v : V) : ℕ := (es.map fun e => e.incidence v).sum

-- Sketch: List concatenation adds the separate balance contributions.
theorem balance_append (a b : List (Arc V)) (v : V) :
    balance (a ++ b) v = balance a v + balance b v := by simp [balance]

-- Sketch: Incidence counts add under concatenation.
theorem degree_append (a b : List (Arc V)) (v : V) :
    degree (a ++ b) v = degree a v + degree b v := by simp [degree]

-- Sketch: Each remainder has exactly the contribution of its unused amount.
theorem balance_leftover (a : Arc V) {q : ℝ} (hq : q ≤ a.amount) (v : V) :
    balance (a.leftover q) v = ({a with amount := a.amount - q} : Arc V).contribution v := by
  unfold Arc.leftover
  split_ifs with h
  · simp [balance]
  · have he : a.amount - q = 0 := sub_eq_zero.mpr (le_antisymm (le_of_not_gt h) hq)
    simp [balance, Arc.contribution, he]

-- Sketch: The shortcut contribution is the transfer from a.tail to b.head;
-- if these coincide, the contribution vanishes even though the record is omitted.
theorem balance_joined (a b : Arc V) (q : ℝ) (v : V) :
    balance (a.joined b q) v = (Arc.mk a.tail b.head q).contribution v := by
  unfold Arc.joined
  split_ifs with h
  · simp [balance, Arc.contribution, h]
  · simp [balance]

-- Sketch: Contributions of the matched portions cancel at the shared vertex,
-- leaving the contribution of the shortcut. Adding leftover amounts restores
-- exactly the net contribution of the two input arcs.
theorem balance_splice {a b : Arc V} (h : a.head = b.tail) (v : V) :
    balance (a.splice b) v = a.contribution v + b.contribution v := by
  unfold Arc.splice Arc.taken
  rw [balance_append, balance_append, balance_leftover a (min_le_left _ _) v,
    balance_leftover b (min_le_right _ _) v, balance_joined]
  simp only [Arc.contribution, ← h]
  split_ifs <;> ring

-- Sketch: At the spliced vertex the shortcut contributes no incidences. Each
-- retained remainder contributes one, and at most one remainder survives.
theorem degree_splice_le_one {a b : Arc V} (ha : a.Valid) (hb : b.Valid)
    {v : V} (hahead : a.head = v) (hbtail : b.tail = v) : degree (a.splice b) v ≤ 1 := by
  have hat : a.tail ≠ v := hahead ▸ ha.2
  have hbh : b.head ≠ v := hbtail ▸ hb.2.symm
  unfold Arc.splice Arc.leftover Arc.joined Arc.taken
  by_cases h : a.amount ≤ b.amount
  · simp only [min_eq_left h, lt_irrefl, if_false, List.nil_append]
    split_ifs <;> simp [degree, Arc.incidence, hbtail, hat, hbh]
  · simp only [min_eq_right (le_of_not_ge h), lt_irrefl, if_false, List.append_nil]
    split_ifs <;> simp [degree, Arc.incidence, hahead, hat, hbh]

end BlockFlow.Gen.Shortcut
