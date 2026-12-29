import Engine.Seek
import Engine.Grouped

/-! Saved positions in a fixed list remain useful while acceptance only
shrinks on the prefix already inspected. The balance counts predicate
probes, with the uninspected suffix as stored credit. -/

namespace Engine.ScanCursor

variable {A : Type*}

/-- All positions before the cursor have been rejected. -/
def Passed (xs : List A) (P : A → Prop) (i : Nat) : Prop :=
  i ≤ xs.length ∧ ∀ x ∈ xs.take i, ¬ P x

namespace Passed

variable {xs : List A} {P Q : A → Prop} {i : Nat}

@[simp] theorem zero (xs : List A) (P : A → Prop) : Passed xs P 0 := by
  simp [Passed]

theorem advance (h : Passed xs P i) (hi : i < xs.length) (no : ¬ P xs[i]) :
    Passed xs P (i + 1) := by
  refine ⟨by omega, ?_⟩
  rw [List.take_succ_eq_append_getElem hi]
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h.2 x hx
  · simpa using (List.mem_singleton.mp hx ▸ no : ¬ P x)

/-- Only implications on the positions already passed are needed. -/
theorem restrictLocal (h : Passed xs P i) (sub : ∀ x ∈ xs.take i, Q x → P x) :
    Passed xs Q i :=
  ⟨h.1, fun x hx yes => h.2 x hx (sub x hx yes)⟩

theorem restrict (h : Passed xs P i) (sub : ∀ x, Q x → P x) :
    Passed xs Q i :=
  h.restrictLocal (fun x _ => sub x)

theorem le_of_hit (h : Passed xs P i) {j : Nat} (hj : j < xs.length)
    (yes : P xs[j]) : i ≤ j := by
  by_contra! hlt
  have hm : xs[j] ∈ xs.take i := by
    apply List.mem_take_iff_getElem.mpr
    exact ⟨j, by omega, rfl⟩
  exact h.2 _ hm yes

@[simp] theorem end_iff : Passed xs P xs.length ↔ ∀ x ∈ xs, ¬ P x := by
  simp [Passed]

theorem exhausted (h : Passed xs P i) (endPos : xs.length ≤ i) :
    ∀ x ∈ xs, ¬ P x := by
  simpa [List.take_of_length_le endPos] using h.2

end Passed

/-- First accepted index at or after the cursor, or the length when
none remains. The scan can start on a previously accepted item. -/
def scan (xs : List A) (P : A → Prop) [DecidablePred P] (i : Nat) : Nat :=
  i + (xs.drop i).findIdx (fun x => decide (P x))

namespace scan

variable {xs : List A} {P : A → Prop} [DecidablePred P] {i : Nat}

theorem start_le : i ≤ scan xs P i := by
  simp [scan]

theorem le_length (hi : i ≤ xs.length) : scan xs P i ≤ xs.length := by
  have h : (xs.drop i).findIdx (fun x => decide (P x)) ≤ (xs.drop i).length :=
    List.findIdx_le_length
  simp only [List.length_drop] at h
  unfold scan
  omega

theorem found (hi : scan xs P i < xs.length) : P xs[scan xs P i] := by
  have h : (xs.drop i).findIdx (fun x => decide (P x)) < (xs.drop i).length := by
    simp only [List.length_drop]
    unfold scan at hi
    omega
  have hit := @List.findIdx_getElem _ (fun x : A => decide (P x)) (xs.drop i) h
  simpa [scan] using hit

theorem passed (h : Passed xs P i) : Passed xs P (scan xs P i) := by
  refine ⟨le_length h.1, ?_⟩
  unfold scan
  rw [List.take_add]
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h.2 x hx
  · have no := List.false_of_mem_take_findIdx hx
    simpa using no

/-- Every earlier position is rejected, and the returned position either
accepts or is the end of the list. -/
theorem spec (h : Passed xs P i) :
    i ≤ scan xs P i ∧ Passed xs P (scan xs P i) ∧
      (scan xs P i = xs.length ∨ ∃ hlt : scan xs P i < xs.length, P xs[scan xs P i]) := by
  have hp := passed h
  refine ⟨start_le, hp, ?_⟩
  rcases eq_or_lt_of_le hp.1 with he | hlt
  · exact Or.inl he
  · exact Or.inr ⟨hlt, found hlt⟩

/-- An accepted position witnesses an upper bound for the new cursor. -/
theorem le_of_hit (h : Passed xs P i) {j : Nat} (hj : j < xs.length)
    (yes : P xs[j]) : scan xs P i ≤ j :=
  (passed h).le_of_hit hj yes

theorem end_iff (h : Passed xs P i) :
    scan xs P i = xs.length ↔ ∀ x ∈ xs, ¬ P x := by
  refine ⟨fun he => (passed h).exhausted (by omega), fun none => ?_⟩
  rcases eq_or_lt_of_le (passed h).1 with he | hlt
  · exact he
  · exact False.elim (none _ (List.getElem_mem hlt) (found hlt))

/-- The prefix certificate and a final hit (or reaching the end)
uniquely determine the first accepted position. -/
theorem eq_of_passed (h : Passed xs P i) {j : Nat} (candidate : Passed xs P j)
    (hit : ∀ hj : j < xs.length, P xs[j]) : scan xs P i = j := by
  apply Nat.le_antisymm
  · rcases eq_or_lt_of_le candidate.1 with he | hlt
    · rw [he]
      exact (passed h).1
    · exact le_of_hit h hlt (hit hlt)
  · rcases eq_or_lt_of_le (passed h).1 with he | hlt
    · rw [he]
      exact candidate.1
    · exact candidate.le_of_hit hlt (found hlt)

/-- A scan from a certified cursor agrees with a fresh scan. -/
theorem eq_from_zero (h : Passed xs P i) : scan xs P i = scan xs P 0 :=
  (eq_of_passed (Passed.zero xs P) (passed h) (fun hi => found hi)).symm

/-- Reuse the preceding result as a cursor across a change of predicate.
The implication is needed only on the preceding result's rejected prefix. -/
theorem reuse {Q : A → Prop} [DecidablePred Q] (h : Passed xs P i)
    (sub : ∀ x ∈ xs.take (scan xs P i), Q x → P x) :
    scan xs Q (scan xs P i) = scan xs Q 0 :=
  eq_from_zero ((passed h).restrictLocal sub)

/-- A scan does not need a global prefix invariant to reject positions
between its start and the returned cursor. -/
theorem missed {j : Nat} (lo : i ≤ j) (hi : j < scan xs P i) (hj : j < xs.length) :
    ¬ P xs[j] := by
  have h : xs[j] ∈ (xs.drop i).take ((xs.drop i).findIdx fun x => decide (P x)) := by
    have hb : j - i < ((xs.drop i).take ((xs.drop i).findIdx fun x => decide (P x))).length := by
      rw [List.length_take, List.length_drop]
      unfold scan at hi
      omega
    simpa [Nat.add_sub_of_le lo] using List.getElem_mem hb
  simpa using List.false_of_mem_take_findIdx h

/-- Any indexed test that agrees inside the list implements this scan.
Outside the list its behavior is immaterial. -/
theorem eq_seek (xs : List A) (P : A → Prop) [DecidablePred P] (i : Nat)
    (test : Nat → Prop) [DecidablePred test]
    (agree : ∀ j, ∀ h : j < xs.length, test j ↔ P xs[j]) :
    scan xs P i = seek xs.length i test := by
  by_cases hi : i ≤ xs.length
  · have h₁ := le_length (P := P) hi
    have h₂ := seek.le_stop hi test
    apply le_antisymm
    · by_contra! lt
      have bound := lt.trans_le h₁
      exact missed (seek.start_le _ _ _) lt bound ((agree _ bound).mp (seek.found bound))
    · by_contra! lt
      have bound := lt.trans_le h₂
      exact seek.missed start_le lt ((agree _ bound).mpr (found bound))
  · rw [seek.eq_of_end (le_of_not_ge hi)]
    simp [scan, List.drop_of_length_le (le_of_not_ge hi)]

end scan

/-- Number of positions still available to pass. -/
def remaining (xs : List A) (i : Nat) : Nat := xs.length - i

/-- A scan examines one position per advance and one more on a hit. -/
def hitFee (xs : List A) (j : Nat) : Nat := if j < xs.length then 1 else 0

def scanWork (xs : List A) (i j : Nat) : Nat := j - i + hitFee xs j

theorem scan_balance (xs : List A) (P : A → Prop) [DecidablePred P] (i : Nat) :
    scanWork xs i (scan xs P i) + remaining xs (scan xs P i) =
      remaining xs i + hitFee xs (scan xs P i) := by
  by_cases hi : i ≤ xs.length
  · have h₁ := scan.start_le (xs := xs) (P := P) (i := i)
    have h₂ := scan.le_length (P := P) hi
    unfold scanWork remaining
    omega
  · have hd : xs.drop i = [] := List.drop_of_length_le (by omega)
    have he : scan xs P i = i := by simp [scan, hd]
    simp [he, scanWork, Nat.add_comm]

theorem reset_balance (xs : List A) (i : Nat) :
    remaining xs 0 ≤ remaining xs i + xs.length := by
  simp [remaining]

open scoped BigOperators

/-- Each successful scan pays one additional probe. A reset restores
the full prefix credit, and does not examine any list elements. -/
theorem total_with_resets (xs : List A) (pos : Nat → Nat) (tests : Nat → A → Prop)
    [∀ t, DecidablePred (tests t)] (reset : Nat → Bool) {T : Nat}
    (step : ∀ t < T, pos (t + 1) =
      if reset t then 0 else scan xs (tests t) (pos t)) :
    (∑ t ∈ Finset.range T, if reset t then 0 else scanWork xs (pos t) (pos (t + 1))) +
      remaining xs (pos T) ≤ remaining xs (pos 0) +
        ∑ t ∈ Finset.range T, if reset t then xs.length else hitFee xs (pos (t + 1)) := by
  apply Engine.seek.total_with_refills
  intro t ht
  rw [step t ht]
  by_cases h : reset t
  · simpa [h] using reset_balance xs (pos t)
  · simpa [h] using le_of_eq (scan_balance xs (tests t) (pos t))

section Family

variable {I : Type*} [DecidableEq I]

/-- Each row has its own acceptance predicate and saved position. -/
def FamilyPassed (xs : I → List A) (P : I → A → Prop) (pos : I → Nat) : Prop :=
  ∀ r, Passed (xs r) (P r) (pos r)

namespace FamilyPassed

variable {xs : I → List A} {P : I → A → Prop} {pos : I → Nat}

omit [DecidableEq I] in
theorem restrictLocal {Q : I → A → Prop} (h : FamilyPassed xs P pos)
    (sub : ∀ r x, x ∈ (xs r).take (pos r) → Q r x → P r x) :
    FamilyPassed xs Q pos :=
  fun r => (h r).restrictLocal (sub r)

theorem update (h : FamilyPassed xs P pos) (r : I) (Q : A → Prop) (j : Nat)
    (valid : Passed (xs r) Q j) :
    FamilyPassed xs (Function.update P r Q) (Function.update pos r j) := by
  intro k
  by_cases he : k = r
  · subst k
    simpa using valid
  · simpa [Function.update_of_ne he] using h k

theorem scanRow (h : FamilyPassed xs P pos) (r : I) (Q : A → Prop) [DecidablePred Q]
    (sub : ∀ x ∈ (xs r).take (pos r), Q x → P r x) :
    FamilyPassed xs (Function.update P r Q) (Function.update pos r (scan (xs r) Q (pos r))) :=
  h.update r Q _ (scan.passed ((h r).restrictLocal sub))

theorem resetRow (h : FamilyPassed xs P pos) (r : I) (Q : A → Prop) :
    FamilyPassed xs (Function.update P r Q) (Function.update pos r 0) :=
  h.update r Q 0 (Passed.zero _ _)

end FamilyPassed

variable [Fintype I]

/-- The total credit is a sum of independent suffix lengths. -/
def familyRemaining (xs : I → List A) (pos : I → Nat) : Nat :=
  ∑ r, remaining (xs r) (pos r)

theorem familyRemaining_update (xs : I → List A) (pos : I → Nat) (r : I) (j : Nat) :
    familyRemaining xs (Function.update pos r j) + remaining (xs r) (pos r) =
      familyRemaining xs pos + remaining (xs r) j := by
  have he : (fun k => remaining (xs k) (Function.update pos r j k)) =
      Function.update (fun k => remaining (xs k) (pos k)) r (remaining (xs r) j) := by
    funext k
    by_cases hk : k = r
    · subst k
      simp
    · simp [Function.update_of_ne hk]
  unfold familyRemaining
  rw [he]
  exact Engine.Grouped.total_update _ _ _

theorem family_scan_balance (xs : I → List A) (pos : I → Nat) (r : I)
    (Q : A → Prop) [DecidablePred Q] :
    scanWork (xs r) (pos r) (scan (xs r) Q (pos r)) +
      familyRemaining xs (Function.update pos r (scan (xs r) Q (pos r))) =
      familyRemaining xs pos + hitFee (xs r) (scan (xs r) Q (pos r)) := by
  have h₁ := familyRemaining_update xs pos r (scan (xs r) Q (pos r))
  have h₂ := scan_balance (xs r) Q (pos r)
  omega

theorem family_reset_balance (xs : I → List A) (pos : I → Nat) (r : I) :
    familyRemaining xs (Function.update pos r 0) ≤ familyRemaining xs pos + (xs r).length := by
  have h := familyRemaining_update xs pos r 0
  simp only [remaining, Nat.sub_zero] at h
  omega

/-- Charge an arbitrary interleaving of row scans and row resets. -/
theorem family_total_with_resets (xs : I → List A) (pos : Nat → I → Nat)
    (row : Nat → I) (tests : Nat → A → Prop) [∀ t, DecidablePred (tests t)]
    (reset : Nat → Bool) {T : Nat}
    (step : ∀ t < T, pos (t + 1) = Function.update (pos t) (row t)
      (if reset t then 0 else scan (xs (row t)) (tests t) (pos t (row t)))) :
    (∑ t ∈ Finset.range T, if reset t then 0
      else scanWork (xs (row t)) (pos t (row t)) (pos (t + 1) (row t))) +
      familyRemaining xs (pos T) ≤ familyRemaining xs (pos 0) +
        ∑ t ∈ Finset.range T, if reset t then (xs (row t)).length
          else hitFee (xs (row t)) (pos (t + 1) (row t)) := by
  apply Engine.seek.total_with_refills
  intro t ht
  rw [step t ht]
  by_cases h : reset t
  · simpa [h] using family_reset_balance xs (pos t) (row t)
  · simpa [h] using le_of_eq (family_scan_balance xs (pos t) (row t) (tests t))

end Family

end Engine.ScanCursor
