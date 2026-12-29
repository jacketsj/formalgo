import Engine.Domain

/-! An indexed family of variable-length rows. Cumulative end offsets and
one flattened list support empty rows as well as arbitrary row lengths. -/
namespace Engine.Segments

variable {A : Type}

/-- Cumulative end offsets, starting at an arbitrary base position. -/
def endsFrom (base : Nat) : List (List A) → List Nat
  | [] => []
  | row :: rest => (base + row.length) :: endsFrom (base + row.length) rest

/-- Encode rows by their cumulative ends and concatenated contents. -/
def encode (xs : List (List A)) : List Nat × List A :=
  (endsFrom 0 xs, xs.flatten)

def stop (x : List Nat × List A) (i : Nat) : Nat := (x.1[i]?).getD 0

def start (x : List Nat × List A) (i : Nat) : Nat :=
  if i = 0 then 0 else stop x (i - 1)

def size (x : List Nat × List A) (i : Nat) : Nat := stop x i - start x i

/-- An indexed read defaults outside the selected row. -/
def get [Inhabited A] (x : List Nat × List A) (i j : Nat) : A :=
  if j < size x i then (x.2[start x i + j]?).getD default else default

/-- The slice described by two consecutive offsets. -/
def slice (x : List Nat × List A) (i : Nat) : List A :=
  (x.2.drop (start x i)).take (size x i)

@[simp] theorem endsFrom_length (base : Nat) (xs : List (List A)) :
    (endsFrom base xs).length = xs.length := by
  induction xs generalizing base <;> simp [endsFrom, *]

theorem endsFrom_get (base : Nat) {xs : List (List A)} {i : Nat} (hi : i < xs.length) :
    (endsFrom base xs)[i]? = some (base + ((xs.take (i + 1)).flatten).length) := by
  induction xs generalizing base i with
  | nil => simp at hi
  | cons row rest ih =>
    cases i with
    | zero => simp [endsFrom]
    | succ i =>
      have hi' : i < rest.length := by simpa using hi
      simpa [endsFrom, List.take, Nat.add_assoc] using ih (base + row.length) hi'

@[simp] theorem encode_count (xs : List (List A)) : (encode xs).1.length = xs.length :=
  endsFrom_length 0 xs

@[simp] theorem encode_length (xs : List (List A)) :
    (encode xs).2.length = (xs.map List.length).sum := List.length_flatten

/-- The start offset is the length of the flattened preceding rows. -/
theorem start_encode {xs : List (List A)} {i : Nat} (hi : i ≤ xs.length) :
    start (encode xs) i = ((xs.take i).flatten).length := by
  cases i with
  | zero => rfl
  | succ i => simp [start, stop, encode, endsFrom_get 0 (Nat.lt_of_succ_le hi)]

/-- The end offset includes the current row. -/
theorem stop_encode {xs : List (List A)} {i : Nat} (hi : i < xs.length) :
    stop (encode xs) i = ((xs.take (i + 1)).flatten).length := by
  simp [stop, encode, endsFrom_get 0 hi]

theorem stop_eq_start_add {xs : List (List A)} {i : Nat} (hi : i < xs.length) :
    stop (encode xs) i = start (encode xs) i + xs[i].length := by
  rw [stop_encode hi, start_encode (Nat.le_of_lt hi), List.take_succ_eq_append_getElem hi,
    List.flatten_append]
  simp

theorem size_encode {xs : List (List A)} {i : Nat} (hi : i < xs.length) :
    size (encode xs) i = xs[i].length := by
  rw [size, stop_eq_start_add hi, Nat.add_sub_cancel_left]

theorem start_le_stop {xs : List (List A)} {i : Nat} (hi : i < xs.length) :
    start (encode xs) i ≤ stop (encode xs) i := by
  rw [stop_eq_start_add hi]
  exact Nat.le_add_right _ _

theorem stop_le_payload {xs : List (List A)} {i : Nat} (hi : i < xs.length) :
    stop (encode xs) i ≤ (encode xs).2.length := by
  have h := congrArg (fun ys : List (List A) => ys.flatten.length)
    (List.take_append_drop (i + 1) xs)
  simp only [List.flatten_append, List.length_append] at h
  rw [stop_encode hi]
  change ((xs.take (i + 1)).flatten).length ≤ xs.flatten.length
  omega

theorem ends_bounded {xs : List (List A)} {n : Nat} (hn : n ∈ (encode xs).1) :
    n ≤ (encode xs).2.length := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hn
  have hlt : i < xs.length := by simpa using hi
  have hstop := stop_le_payload hlt
  simpa [stop, List.getElem?_eq_getElem hi] using hstop

theorem end_of_rows (xs : List (List A)) : start (encode xs) xs.length = (encode xs).2.length := by
  rw [start_encode (Nat.le_refl _), List.take_length]
  rfl

/-- Split flattened storage immediately before and after one row. -/
theorem flatten_split {xs : List (List A)} {i : Nat} (hi : i < xs.length) :
    xs.flatten = (xs.take i).flatten ++ (xs[i] ++ (xs.drop (i + 1)).flatten) := by
  calc
    xs.flatten = ((xs.take i) ++ xs.drop i).flatten :=
      congrArg List.flatten (List.take_append_drop i xs).symm
    _ = _ := by rw [List.flatten_append, List.drop_eq_getElem_cons hi]; rfl

theorem slice_encode {xs : List (List A)} {i : Nat} (hi : i < xs.length) :
    slice (encode xs) i = xs[i] := by
  rw [slice, start_encode (Nat.le_of_lt hi), size_encode hi]
  change (xs.flatten.drop ((xs.take i).flatten).length).take xs[i].length = xs[i]
  rw [flatten_split hi, List.drop_append_length, List.take_append_length]

theorem get_encode [Inhabited A] {xs : List (List A)} {i j : Nat}
    (hi : i < xs.length) (hj : j < xs[i].length) : get (encode xs) i j = xs[i][j] := by
  have hs := congrArg (fun row : List A => row[j]?) (slice_encode hi)
  have hlt : j < size (encode xs) i := by rwa [size_encode hi]
  rw [slice, List.getElem?_take_of_lt hlt, List.getElem?_drop] at hs
  simp [get, hlt, hs, List.getElem?_eq_getElem hj]

/-- All the row sizes can be read from the encoded offsets. -/
theorem sizes_encode (xs : List (List A)) :
    (List.range (encode xs).1.length).map (size (encode xs)) = xs.map List.length := by
  apply List.ext_getElem
  · simp
  · intro i _ hi
    have hlt : i < xs.length := by simpa using hi
    simp [size_encode hlt]

theorem total_sizes (xs : List (List A)) :
    ((List.range (encode xs).1.length).map (size (encode xs))).sum = (encode xs).2.length := by
  rw [sizes_encode, encode_length]

/-- Decode by slicing the flattened storage at each indexed row. -/
def decode (x : List Nat × List A) : List (List A) :=
  (List.range x.1.length).map (slice x)

@[simp] theorem decode_encode (xs : List (List A)) : decode (encode xs) = xs := by
  apply List.ext_getElem
  · simp [decode]
  · intro i _ hi
    simp [decode, slice_encode hi]

theorem encode_injective : Function.Injective (encode (A := A)) := by
  intro xs ys h
  simpa using congrArg decode h

/-- The public nested list domain has a directly computable encoded view. -/
def domain (A : Type) : Domain (List (List A)) (List Nat × List A) :=
  ⟨encode, decode, decode_encode⟩

end Engine.Segments
