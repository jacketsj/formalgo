import Engine.Fold
import Engine.Range
import Engine.Expansion

/-! A mathematical list traversal can use an indexed traversal instead.
The prefix invariant accounts for state and output, including scans that update
the words already consumed. -/
namespace Engine.Kernel

variable {S : Type}

section Rows
variable {A : Type} [Inhabited A]

/-- The fold step reads one array element without changing the array. -/
def foldRowStep (update : S → A → S) (x : List A × S) (i : Nat) : List A × S :=
  (x.1, update x.2 ((x.1[i]?).getD default))

/-- The scan step overwrites only the element already consumed. -/
def scanRowStep (update : S → A → S × A) (x : List A × S) (i : Nat) : List A × S :=
  let next := update x.2 ((x.1[i]?).getD default)
  (x.1.set i next.2, next.1)

/-- Every fold run has an indexed implementation within three times its work. -/
theorem fold_rows_to_range (update : S → A → S) {x y : List A × S} {k : Nat}
    (h : (fold update).run x y k) :
    ∃ j, (forRange (fun z => z.1.length) (foldRowStep update)).run x y j ∧ j ≤ 3 * k := by
  change y = (x.1, x.1.foldl update x.2) ∧ k = x.1.length + 1 at h
  obtain ⟨rfl, rfl⟩ := h
  let I (i : Nat) (z : List A × S) := z.1 = x.1 ∧ z.2 = (x.1.take i).foldl update x.2
  have hrun := meets_forRange (fun z => z.1.length) (foldRowStep update) I
    (x := x) (by exact ⟨rfl, rfl⟩) (by
      intro i z hi _ hlt
      obtain ⟨hlist, hstate⟩ := hi
      refine ⟨?_, hlist, ?_⟩
      · exact congrArg List.length hlist
      · change update z.2 ((z.1[i]?).getD default) = (x.1.take (i + 1)).foldl update x.2
        rw [List.take_succ_eq_append_getElem hlt, List.foldl_append, hstate, hlist]
        simp [List.getElem?_eq_getElem hlt])
  obtain ⟨out, j, hr, ⟨hlist, hstate⟩, hj⟩ := hrun
  have heq : out = (x.1, x.1.foldl update x.2) := Prod.ext hlist (by simpa using hstate)
  exact ⟨j, heq ▸ hr, by omega⟩

/-- Scan concatenation retains the emitted words and passes the state forward. -/
theorem scanResult_append {A B : Type} (update : S → A → S × B)
    (xs ys : List A) (s : S) :
    scanResult update (xs ++ ys) s =
      let left := scanResult update xs s
      let right := scanResult update ys left.2
      (left.1 ++ right.1, right.2) := by
  induction xs generalizing s with
  | nil => simp [scanResult]
  | cons a xs ih => simp [scanResult, ih]

/-- Each scan step observes the original current element, because only the
processed prefix has been overwritten. -/
theorem scan_rows_to_range (update : S → A → S × A) {x y : List A × S} {k : Nat}
    (h : (scan update).run x y k) :
    ∃ j, (forRange (fun z => z.1.length) (scanRowStep update)).run x y j ∧ j ≤ 3 * k := by
  change y = scanResult update x.1 x.2 ∧ k = x.1.length + 1 at h
  obtain ⟨rfl, rfl⟩ := h
  let I (i : Nat) (z : List A × S) :=
    z.1 = (scanResult update (x.1.take i) x.2).1 ++ x.1.drop i ∧
      z.2 = (scanResult update (x.1.take i) x.2).2
  have hrun := meets_forRange (fun z => z.1.length) (scanRowStep update) I
    (x := x) (by exact ⟨rfl, rfl⟩) (by
      intro i z hi hlength hlt
      obtain ⟨hlist, hstate⟩ := hi
      let done := scanResult update (x.1.take i) x.2
      change z.1 = done.1 ++ x.1.drop i at hlist
      change z.2 = done.2 at hstate
      have hlen : done.1.length = i := by
        simp [done, scanResult_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
      have hdrop := List.drop_eq_getElem_cons hlt
      have hget : z.1[i]? = some x.1[i] := by
        rw [hlist, List.getElem?_append_right (by omega : done.1.length ≤ i), hlen,
          Nat.sub_self, hdrop]
        rfl
      have hset : z.1.set i (update done.2 x.1[i]).2 =
          (done.1 ++ [(update done.2 x.1[i]).2]) ++ x.1.drop (i + 1) := by
        rw [hlist, List.set_append_right _ _ (by omega : done.1.length ≤ i), hlen,
          Nat.sub_self, hdrop]
        simp [List.set, List.append_assoc]
      have hnext : scanResult update (x.1.take (i + 1)) x.2 =
          (done.1 ++ [(update done.2 x.1[i]).2], (update done.2 x.1[i]).1) := by
        rw [List.take_succ_eq_append_getElem hlt, scanResult_append]
        rfl
      refine ⟨?_, ?_, ?_⟩
      · simpa [scanRowStep] using hlength
      · simp [scanRowStep, hget, hstate, hnext, hset]
      · simp [scanRowStep, hget, hstate, hnext])
  obtain ⟨out, j, hr, ⟨hlist, hstate⟩, hj⟩ := hrun
  have heq : out = scanResult update x.1 x.2 := Prod.ext (by simpa using hlist)
    (by simpa using hstate)
  exact ⟨j, heq ▸ hr, by omega⟩

theorem fold_rows (update : S → A → S) :
    Expansion (fold update) (forRange (fun x => x.1.length) (foldRowStep update)) 3 :=
  ⟨fun _ _ _ h => fold_rows_to_range update h⟩

theorem scan_rows (update : S → A → S × A) :
    Expansion (scan update) (forRange (fun x => x.1.length) (scanRowStep update)) 3 :=
  ⟨fun _ _ _ h => scan_rows_to_range update h⟩

end Rows

/-- Natural-word specialisation retained for existing clients. -/
def foldStep (update : S → Nat → S) (x : List Nat × S) (i : Nat) : List Nat × S :=
  foldRowStep update x i

def scanStep (update : S → Nat → S × Nat) (x : List Nat × S) (i : Nat) : List Nat × S :=
  scanRowStep update x i

theorem fold_to_range (update : S → Nat → S) {x y : List Nat × S} {k : Nat}
    (h : (fold update).run x y k) :
    ∃ j, (forRange (fun z => z.1.length) (foldStep update)).run x y j ∧ j ≤ 3 * k :=
  fold_rows_to_range update h

theorem scan_to_range (update : S → Nat → S × Nat) {x y : List Nat × S} {k : Nat}
    (h : (scan update).run x y k) :
    ∃ j, (forRange (fun z => z.1.length) (scanStep update)).run x y j ∧ j ≤ 3 * k :=
  scan_rows_to_range update h

theorem fold_expansion (update : S → Nat → S) :
    Expansion (fold update) (forRange (fun x => x.1.length) (foldStep update)) 3 :=
  fold_rows update

theorem scan_expansion (update : S → Nat → S × Nat) :
    Expansion (scan update) (forRange (fun x => x.1.length) (scanStep update)) 3 :=
  scan_rows update

end Engine.Kernel
