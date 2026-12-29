import Engine.Library.Frontier
import Engine.Pullback

/-! Shortest levels in a finite labelled relation, using a FIFO sequence
of derivations. Every discovered vertex releases the cost of its entire
row, including labels that are filtered out. -/

namespace Engine.Library.Levels

open Engine PartialMap Frontier

variable {A : Type}

abbrev Input (A : Type) := Rows A × Nat
abbrev Table := List (Option Nat)

def valid (dest : A → Nat) (i : Input A) : Prop :=
  i.2 < i.1.length ∧ Bounded i.1 dest

/-- The mathematical relation has a seed of level zero and each enabled
edge extends a derivation by one. -/
def routing (dest : A → Nat) (enabled : A → Bool) (i : Input A) :
    Routing Nat Nat A where
  seeds := [(i.2, 0)]
  rules := fun u => (row i.1 u).filter enabled
  fire := fun d a => (dest a, d + 1)

abbrev Derives (dest : A → Nat) (enabled : A → Bool) (i : Input A) :=
  (routing dest enabled i).Derives

theorem derives_root (dest : A → Nat) (enabled : A → Bool) (i : Input A) :
    Derives dest enabled i i.2 0 :=
  Routing.derive_seed (by simp [routing])

theorem derives_step {dest : A → Nat} {enabled : A → Bool} {i : Input A}
    {u v d : Nat} {a : A} (h : Derives dest enabled i u d)
    (live : edge i.1 dest enabled u a v) :
    Derives dest enabled i v (d + 1) := by
  obtain ⟨hm, he, hv⟩ := live
  have hr : a ∈ (routing dest enabled i).rules u := List.mem_filter.mpr ⟨hm, he⟩
  subst v
  exact h.apply hr

/-- Induction on the length-labelled derivation, expressed directly in
terms of the filtered relation. -/
theorem derives_induct {dest : A → Nat} {enabled : A → Bool} {i : Input A}
    {v d : Nat} (h : Derives dest enabled i v d) (P : Nat → Nat → Prop)
    (root : P i.2 0)
    (extend : ∀ u a v d, P u d → edge i.1 dest enabled u a v → P v (d + 1)) :
    P v d := by
  apply h.induct P
  · intro u k hm
    simp only [routing, List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact root
  · intro u k a hp ha
    obtain ⟨hm, he⟩ := List.mem_filter.mp ha
    exact extend u a (dest a) k hp ⟨hm, he, rfl⟩

theorem preserves {dest : A → Nat} {enabled : A → Bool} {i : Input A}
    (hi : valid dest i) :
    (routing dest enabled i).Preserves (fun u => u < i.1.length) := by
  constructor
  · intro x hx
    simp only [routing, List.mem_singleton] at hx
    rw [hx]
    exact hi.1
  · intro u hu d a ha
    exact hi.2 u hu a (List.mem_filter.mp ha).1

/-- Every input has a correctly sized table. For a valid input the table
contains the minimum attainable level at every vertex and is absent
exactly where there is no derivation. -/
def result (dest : A → Nat) (enabled : A → Bool) (i : Input A) (m : Table) : Prop :=
  m.length = i.1.length ∧
    (valid dest i → Optimum (Derives dest enabled i) (· ≤ ·) (cells m))

namespace result

variable {dest : A → Nat} {enabled : A → Bool} {i : Input A} {m : Table}

theorem root (h : result dest enabled i m) (hi : valid dest i) :
    cells m i.2 = some 0 := by
  exact ((h.2 hi).found_iff (fun _ _ => Nat.le_antisymm)).mpr
    ⟨derives_root dest enabled i, fun _ _ => Nat.zero_le _⟩

theorem attained (h : result dest enabled i m) (hi : valid dest i)
    {u d : Nat} (hu : cells m u = some d) : Derives dest enabled i u d :=
  ((h.2 hi).found hu).1

theorem least (h : result dest enabled i m) (hi : valid dest i)
    {u d k : Nat} (hu : cells m u = some d) (hk : Derives dest enabled i u k) : d ≤ k :=
  ((h.2 hi).found hu).2 k hk

theorem closed (h : result dest enabled i m) (hi : valid dest i)
    {u v d : Nat} {a : A} (hu : cells m u = some d)
    (live : edge i.1 dest enabled u a v) :
    ∃ k, cells m v = some k ∧ k ≤ d + 1 := by
  have path := derives_step (h.attained hi hu) live
  cases eq : cells m v with
  | none => exact ((h.2 hi).absent v |>.mp eq ⟨d + 1, path⟩).elim
  | some k => exact ⟨k, rfl, h.least hi eq path⟩

end result

abbrev Item := Nat × Nat

def start (i : Input A) : Charged (Table × List Item) :=
  ⟨(List.replicate i.1.length none, [(i.2, 0)]), i.1.length⟩

def step (dest : A → Nat) (enabled : A → Bool) (i : Input A)
    (m : Table) (x : Item) (rest : List Item) : Charged (Table × List Item) :=
  if x.1 < m.length ∧ cells m x.1 = none then
    let p := routing dest enabled i
    ⟨(m.set x.1 (some x.2), rest ++ (p.rules x.1).map (p.fire x.2)),
      (row i.1 x.1).length⟩
  else .free (m, rest)

def allowance (i : Input A) : Nat := i.1.flatten.length

def work (i : Input A) : Nat := consume.estimate start allowance i

def kernel (dest : A → Nat) (enabled : A → Bool) : Kernel (Input A) Table :=
  consume start (step dest enabled) id

private def inv (dest : A → Nat) (enabled : A → Bool) (i : Input A)
    (m : Table) (q : List Item) : Prop :=
  m.length = i.1.length ∧ (valid dest i →
    (routing dest enabled i).Pending id (cells m) q ∧ Band Prod.snd 1 q)

private def bank (i : Input A) (m : Table) : Nat :=
  unspent i.1 List.length m

-- The two observations are part of the logical input. One proof gives
-- a uniform coefficient, even when the observations change between calls.
private abbrev Query (A : Type) := (A → Nat) × (A → Bool) × Input A

private def beginQuery (q : Query A) := start q.2.2
private def nextItem (q : Query A) := step q.1 q.2.1 q.2.2

private theorem uniform :
    (consume (beginQuery (A := A)) nextItem id).RunsIn
      (fun q => result q.1 q.2.1 q.2.2) (fun q => work q.2.2) := by
  refine consume.fundedAll (start := beginQuery (A := A)) (step := nextItem) (finish := id)
    (goal := fun q => result q.1 q.2.1 q.2.2) (allowance := fun q => allowance q.2.2)
    (fun q => inv q.1 q.2.1 q.2.2) (fun q => bank q.2.2) ?_ ?_ ?_
  · rintro ⟨dest, enabled, i⟩
    change inv dest enabled i (start i).value.1 (start i).value.2 ∧
      bank i (start i).value.1 ≤ allowance i
    constructor
    · refine ⟨by simp [start], fun _ => ⟨?_, ?_⟩⟩
      · exact Routing.Pending.blank (routing dest enabled i) id i.1.length
      · exact Band.single Prod.snd 1 (i.2, 0)
    · simp [bank, start, allowance]
  · rintro ⟨dest, enabled, i⟩ m x rest h
    change inv dest enabled i m (x :: rest) at h
    simp only [nextItem]
    obtain ⟨hlen, hvalid⟩ := h
    by_cases fresh : x.1 < m.length ∧ cells m x.1 = none
    · simp only [step, if_pos fresh]
      constructor
      · refine ⟨by simpa using hlen, fun hi => ?_⟩
        obtain ⟨pending, band⟩ := hvalid hi
        constructor
        · exact pending.write fresh.1 fresh.2 (Band.first band) (by
            intro e he
            change x.2 ≤ x.2 + 1
            omega)
        · exact Band.advanceMap band _ _ (by intros; rfl)
      · apply Funded.of_le
        · exact (unspent_row i.1 m x.1 x.2 fresh.1 fresh.2).ge
        · simp only [List.length_append, List.length_map]
          exact Nat.add_le_add_left (List.length_filter_le enabled (row i.1 x.1)) _
    · simp only [step, if_neg fresh]
      refine ⟨⟨hlen, fun hi => ?_⟩, Funded.keep⟩
      obtain ⟨pending, band⟩ := hvalid hi
      have inside : x.1 < m.length := by
        rw [hlen]
        exact (preserves hi).key pending.head
      exact ⟨pending.discard (fun ha => fresh ⟨inside, ha⟩), Band.tail band⟩
  · rintro ⟨dest, enabled, i⟩ m h
    change inv dest enabled i m [] at h
    obtain ⟨hlen, hvalid⟩ := h
    refine ⟨hlen, fun hi => ?_⟩
    exact (hvalid hi).1.minimum (by
      intro a b e hab
      exact ⟨rfl, Nat.add_le_add_right hab 1⟩)

theorem ok (dest : A → Nat) (enabled : A → Bool) :
    (kernel dest enabled).RunsIn (result dest enabled) work :=
  (consume.pullback beginQuery nextItem id (fun i => (dest, enabled, i))).runsIn uniform

/-- Reachability and minimum levels as an ordinary table-valued function. -/
noncomputable def compute (dest : A → Nat) (enabled : A → Bool) (i : Input A) : Table :=
  uniform.result (dest, enabled, i)

theorem compute_spec (dest : A → Nat) (enabled : A → Bool) (i : Input A) :
    result dest enabled i (compute dest enabled i) :=
  uniform.result_spec (dest, enabled, i)

end Engine.Library.Levels
