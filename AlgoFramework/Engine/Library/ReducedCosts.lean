import Engine.Library.LocalTransfer
import Engine.DifferenceConstraints

/-! Feasible distance labels and tight directions under changes to the enabled set.
In this module the labels are lower bounds on distances from the starting vertex.
Each enabled step has unit length. -/

namespace Engine.Incidence

variable {V E : Type*} {g : Incidence V E}

/-- The label at the head of each enabled direction is at most one more than
the label at its tail. -/
abbrev DistanceBounds (g : Incidence V E) (enabled : Direction E → Prop)
    (label : V → Nat) : Prop :=
  DifferenceConstraints.Feasible g.head g.tail (fun _ => 1) enabled label

/-- Enabled directions that attain the unit distance bound. -/
abbrev DistanceTight (g : Incidence V E) (enabled : Direction E → Prop)
    (label : V → Nat) : Direction E → Prop :=
  DifferenceConstraints.Tight g.head g.tail (fun _ => 1) enabled label

variable {enabled enabled' : Direction E → Prop} {label : V → Nat}

namespace DistanceBounds

/-- Each enabled walk bounds the increase of the distance label. -/
theorem along (bounds : g.DistanceBounds enabled label)
    {u v : V} {p : List (Direction E)} (hw : g.Walk u p v)
    (he : ∀ a ∈ p, enabled a) : label v ≤ label u + p.length :=
  Walk.potential_le g hw label (fun a ha => bounds a (he a ha))

/-- Equality in the length bound characterizes walks of tight directions. -/
theorem eq_iff (bounds : g.DistanceBounds enabled label)
    {u v : V} {p : List (Direction E)} (hw : g.Walk u p v)
    (he : ∀ a ∈ p, enabled a) :
    label v = label u + p.length ↔ ∀ a ∈ p, g.DistanceTight enabled label a := by
  constructor
  · intro eq a ha
    exact ⟨he a ha, Walk.potential_eq g hw label (fun b hb => bounds b (he b hb)) eq a ha⟩
  · intro tight
    induction hw with
    | nil => simp
    | cons a hw ih =>
      have step := (tight a (by simp)).2
      have rest := ih (fun b hb => he b (by simp [hb]))
        (fun b hb => tight b (by simp [hb]))
      simp only [List.length_cons]
      change label (g.head a) = label (g.tail a) + 1 at step
      omega

/-- Reversals of tight directions have strict distance slack. -/
theorem reverse_slack {a : Direction E} (tight : g.DistanceTight enabled label a) :
    label (g.head (flip a)) < label (g.tail (flip a)) + 1 := by
  exact DifferenceConstraints.Tight.reverse_lt tight
    (g.head_flip a) (g.tail_flip a) (by decide) (by decide)

/-- When every newly enabled direction reverses an old tight direction,
the same labels remain feasible. -/
theorem preserve (bounds : g.DistanceBounds enabled label)
    (newReverse : ∀ a, enabled' a → ¬ enabled a →
      g.DistanceTight enabled label (flip a)) :
    g.DistanceBounds enabled' label := by
  apply DifferenceConstraints.Feasible.extend bounds
  intro a ha old
  have h := reverse_slack (newReverse a ha old)
  simpa using h.le

/-- The new tight directions are exactly the old tight directions that
remain enabled. -/
theorem tight_iff (newReverse : ∀ a, enabled' a → ¬ enabled a →
      g.DistanceTight enabled label (flip a)) (a : Direction E) :
    g.DistanceTight enabled' label a ↔ enabled' a ∧ g.DistanceTight enabled label a := by
  classical
  constructor
  · intro ht
    refine ⟨ht.1, ?_⟩
    by_cases old : enabled a
    · exact ⟨old, ht.2⟩
    · have h := reverse_slack (newReverse a ht.1 old)
      rw [flip_flip] at h
      exact (h.ne ht.2).elim
  · rintro ⟨ha, ht⟩
    exact ⟨ha, ht.2⟩

/-- An attained old distance bound remains a lower bound on the length of
every newly enabled walk with those endpoints. -/
theorem length_le_after (bounds : g.DistanceBounds enabled label)
    (newReverse : ∀ a, enabled' a → ¬ enabled a →
      g.DistanceTight enabled label (flip a))
    {u v : V} {p q : List (Direction E)}
    (oldLength : label v = label u + p.length)
    (hw : g.Walk u q v) (he : ∀ a ∈ q, enabled' a) :
    p.length ≤ q.length := by
  have h := (bounds.preserve newReverse).along hw he
  omega

/-- If no tight walk remains between the endpoints, every enabled walk
has length strictly larger than the difference of the labels. -/
theorem strict_of_no_tight_walk (bounds : g.DistanceBounds enabled label)
    {u v : V} {p : List (Direction E)} (hw : g.Walk u p v)
    (he : ∀ a ∈ p, enabled a)
    (none : ¬ ∃ q, g.Walk u q v ∧ ∀ a ∈ q, g.DistanceTight enabled label a) :
    label v < label u + p.length := by
  exact lt_of_le_of_ne (bounds.along hw he)
    (fun eq => none ⟨p, hw, (bounds.eq_iff hw he).mp eq⟩)

/-- If an old walk attains the label bound and all new tight walks are
eliminated, every newly enabled walk between those endpoints is longer. -/
theorem length_lt_after (bounds : g.DistanceBounds enabled label)
    (newReverse : ∀ a, enabled' a → ¬ enabled a →
      g.DistanceTight enabled label (flip a))
    {u v : V} {p q : List (Direction E)}
    (oldLength : label v = label u + p.length)
    (hw : g.Walk u q v) (he : ∀ a ∈ q, enabled' a)
    (none : ¬ ∃ r, g.Walk u r v ∧ ∀ a ∈ r, enabled' a ∧ g.DistanceTight enabled label a) :
    p.length < q.length := by
  have eliminated : ¬ ∃ r, g.Walk u r v ∧ ∀ a ∈ r, g.DistanceTight enabled' label a := by
    rintro ⟨r, hr, ht⟩
    exact none ⟨r, hr, fun a ha => (tight_iff newReverse a).mp (ht a ha)⟩
  have h := (bounds.preserve newReverse).strict_of_no_tight_walk hw he eliminated
  omega

end DistanceBounds

section Move
variable [DecidableEq E]

/-- Slack cannot increase off the reversals of the directions used in an
edge-distinct move. -/
theorem slack_moveWalk_le_of_not_flip_mem (cap x : E → Nat)
    (p : List (Direction E)) (d : Nat) (hn : (p.map Prod.fst).Nodup)
    (b : Direction E) (hb : flip b ∉ p) :
    slack cap (moveWalk x p d) b ≤ slack cap x b := by
  classical
  by_cases hm : b.1 ∈ p.map Prod.fst
  · obtain ⟨a, ha, eq⟩ := List.mem_map.mp hm
    rcases direction_eq_or_flip a b eq.symm with rfl | h
    · rw [slack_moveWalk cap x p d hn b ha]
      exact Nat.sub_le _ _
    · subst b
      exact (hb (by simpa using ha)).elim
  · rw [slack_moveWalk_other cap x p d b hm]

/-- Every direction becoming enabled by a move of distinct edges is a
reversal of one of the moved directions. -/
theorem flip_mem_of_new_slack_pos (cap x : E → Nat)
    (p : List (Direction E)) (d : Nat) (hn : (p.map Prod.fst).Nodup)
    (b : Direction E) (old : ¬ 0 < slack cap x b)
    (new : 0 < slack cap (moveWalk x p d) b) : flip b ∈ p := by
  classical
  by_contra hb
  have h := slack_moveWalk_le_of_not_flip_mem cap x p d hn b hb
  omega

/-- Moving along old tight directions gives precisely the reversal condition
needed to preserve the distance bounds and restrict the tight directions. -/
theorem new_slack_reverse_tight (cap x : E → Nat)
    (p : List (Direction E)) (d : Nat) (hn : (p.map Prod.fst).Nodup)
    (tight : ∀ a ∈ p, g.DistanceTight (fun b => 0 < slack cap x b) label a) :
    ∀ a, 0 < slack cap (moveWalk x p d) a → ¬ 0 < slack cap x a →
      g.DistanceTight (fun b => 0 < slack cap x b) label (flip a) :=
  fun a new old => tight (flip a) (flip_mem_of_new_slack_pos cap x p d hn a old new)

end Move

end Engine.Incidence
