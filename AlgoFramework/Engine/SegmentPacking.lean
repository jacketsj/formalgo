import Engine.Segments
import Engine.PlanDomain

/-! A length table and flattened payload are a faithful representation
of variable-length rows. Cumulative offsets are formed by a single
priced scan of the length table. The payload is retained unchanged. -/

namespace Engine.Segments

variable {A : Type}

/-- Length-prefixed row metadata, with all row cells in one payload. -/
def countEncode (xs : List (List A)) : List Nat × List A :=
  (xs.map List.length, xs.flatten)

/-- Split a payload using its row lengths. This decoder is total even on
inconsistent size tables. -/
def splitLengths : List Nat → List A → List (List A)
  | [], _ => []
  | n :: ns, payload => payload.take n :: splitLengths ns (payload.drop n)

@[simp] theorem splitLengths_encode (xs : List (List A)) :
    splitLengths (countEncode xs).1 (countEncode xs).2 = xs := by
  induction xs with
  | nil => rfl
  | cons row rest ih =>
    change (row ++ rest.flatten).take row.length ::
      splitLengths (rest.map List.length) ((row ++ rest.flatten).drop row.length) = row :: rest
    rw [List.take_append_length, List.drop_append_length]
    exact congrArg (List.cons row) ih

/-- Public length-table encoding of the original nested list. -/
def countDomain (A : Type) : Domain (List (List A)) (List Nat × List A) where
  encode := countEncode
  decode x := splitLengths x.1 x.2
  left := splitLengths_encode

/-- A prefix scan emits the end offset of each row, including empty rows. -/
def prefixEnds (base : Nat) (ns : List Nat) : List Nat :=
  (Kernel.scanResult (fun s n => (s+n,s+n)) ns base).1

theorem prefixEnds_eq (base : Nat) (xs : List (List A)) :
    prefixEnds base (xs.map List.length) = endsFrom base xs := by
  induction xs generalizing base with
  | nil => rfl
  | cons row rest ih =>
    simp only [List.map_cons, prefixEnds, Kernel.scanResult, endsFrom]
    exact congrArg (List.cons (base+row.length)) (ih (base+row.length))

/-- Prepare a segmented view by computing cumulative offsets. -/
def pack (x : List Nat × List A) : List Nat × List A :=
  (prefixEnds 0 x.1,x.2)

@[simp] theorem pack_countEncode (xs : List (List A)) :
    pack (countEncode xs) = encode xs := by
  unfold pack countEncode encode
  rw [prefixEnds_eq]

/-- Execute the prefix scan, preserving the flattened payload. The
per-row charge counts even length-zero rows. -/
def packPlan (A : Type) : Algorithm (pack (A := A)) :=
  ((Algorithm.scan (fun s n : Nat => (s+n,s+n))).prepare
    (fun ns => (ns,0))).map Prod.fst |>.first (List A)

@[simp] theorem packPlan_cost (x : List Nat × List A) :
    (packPlan A).cost x = x.1.length + 3 := by
  change 1 + (x.1.length + 1) + 1 = _
  omega

theorem pack_solves (A : Type) :
    (packPlan A).kernel.SolvesOn (countDomain A) (fun xs out => out = encode xs)
      (fun x => x.1.length + 3) := by
  intro xs
  have h := (packPlan A).correct (countEncode xs)
  change (packPlan A).kernel.Meets (countEncode xs) (fun y => y = pack (countEncode xs))
    ((packPlan A).cost (countEncode xs)) at h
  rw [packPlan_cost, pack_countEncode] at h
  exact h

end Engine.Segments
