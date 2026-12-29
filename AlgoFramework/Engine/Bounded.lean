import Engine.FirstValue

/-! Bounded quantifiers as conditions in a computation. The application
proof uses the ordinary quantified statement. Changing the implementation
of a quantifier requires only its equivalence and cost rules. -/

namespace Engine.Bounded

variable (n : Nat) (P : Nat → Prop) [DecidablePred P]

/-- Search for a witness below n. -/
abbrev someBelow : Prop :=
  FirstValue.pick 0 (List.range n) (fun i => if P i then 1 else 0) = 1

/-- Check all indices below n, including the vacuous case. -/
abbrev allBelow : Prop :=
  FirstValue.pick 0 (List.range n) (fun i => if P i then 0 else 1) = 0

theorem someBelow_iff : someBelow n P ↔ ∃ i < n, P i := by
  unfold someBelow
  constructor
  · intro h
    obtain ⟨i, hi, hit⟩ := FirstValue.of_ne_default (ne_of_eq_of_ne h Nat.one_ne_zero)
    exact ⟨i,List.mem_range.mp hi, by simpa [h] using hit⟩
  · rintro ⟨i, hi, ok⟩
    apply FirstValue.eq_of_unique
    · exact ⟨i, List.mem_range.mpr hi, by simp [ok]⟩
    · intro j _ hj
      split <;> simp_all

theorem allBelow_iff : allBelow n P ↔ ∀ i < n, P i := by
  simp [allBelow, FirstValue.eq_default_iff]

theorem someBelow_fin : someBelow n P ↔ ∃ i : Fin n, P i.val := by
  rw [someBelow_iff]
  exact ⟨fun ⟨i,h,q⟩ => ⟨⟨i,h⟩,q⟩, fun ⟨i,q⟩ => ⟨i,i.isLt,q⟩⟩

theorem allBelow_fin : allBelow n P ↔ ∀ i : Fin n, P i.val := by
  rw [allBelow_iff]
  exact ⟨fun h i => h i i.isLt, fun h i hi => h ⟨i,hi⟩⟩

-- Let simp rewrite the predicate even when its decision procedure
-- refers to a transparent input encoding under a binder.
@[congr] theorem someBelow_congr {n : Nat} {P Q : Nat → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ i, P i ↔ Q i) :
    someBelow n P ↔ someBelow n Q := by
  rw [someBelow_iff, someBelow_iff]
  exact exists_congr fun i => and_congr_right fun _ => h i

@[congr] theorem allBelow_congr {n : Nat} {P Q : Nat → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ i, P i ↔ Q i) :
    allBelow n P ↔ allBelow n Q := by
  rw [allBelow_iff, allBelow_iff]
  exact forall_congr' fun i => forall_congr' fun _ => h i

-- Applications to a goal or hypothesis infer the bound and predicate.
-- Keep the full equivalences available for rewriting with explicit arguments.
variable {n : Nat} {P : Nat → Prop} [DecidablePred P]

theorem someBelow_fin.mp (h : someBelow n P) : ∃ i : Fin n, P i.val :=
  (someBelow_fin n P).mp h

theorem someBelow_fin.mpr (h : ∃ i : Fin n, P i.val) : someBelow n P :=
  (someBelow_fin n P).mpr h

theorem someBelow_iff.mp (h : someBelow n P) : ∃ i < n, P i :=
  (someBelow_iff n P).mp h

theorem someBelow_iff.mpr (h : ∃ i < n, P i) : someBelow n P :=
  (someBelow_iff n P).mpr h

theorem allBelow_fin.mp (h : allBelow n P) : ∀ i : Fin n, P i.val :=
  (allBelow_fin n P).mp h

theorem allBelow_fin.mpr (h : ∀ i : Fin n, P i.val) : allBelow n P :=
  (allBelow_fin n P).mpr h

theorem allBelow_iff.mp (h : allBelow n P) : ∀ i < n, P i :=
  (allBelow_iff n P).mp h

theorem allBelow_iff.mpr (h : ∀ i < n, P i) : allBelow n P :=
  (allBelow_iff n P).mpr h

end Engine.Bounded
