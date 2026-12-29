import CompilerLab.Work

namespace Codec
open CompilerLab

abbrev Run (α : Type) := α × Nat

def emit (a : α) : Nat → List α → List α
  | 0, tail => tail
  | n+1, tail => a :: emit a n tail

theorem emit_length (a : α) (n : Nat) (tail : List α) :
    (emit a n tail).length = n + tail.length := by
  induction n with
  | zero => simp [emit]
  | succ n ih => simp [emit, ih]; omega

/-- Work counts one visit per run header and one emission per decoded symbol. -/
def decode : List (Run α) → Job (List α)
  | [] => ⟨[], 0⟩
  | (a,n) :: rs =>
    let tail := decode rs
    ⟨emit a n tail.result, 1 + n + tail.work⟩

def push [DecidableEq α] (a : α) : List (Run α) → List (Run α)
  | [] => [(a,1)]
  | (b,n) :: rs =>
    if a = b then (a,n+1) :: rs else (a,1) :: (b,n) :: rs

/-- Work counts one visit per input symbol, including its run update. -/
def encode [DecidableEq α] : List α → Job (List (Run α))
  | [] => ⟨[], 0⟩
  | a :: xs =>
    let tail := encode xs
    ⟨push a tail.result, 1 + tail.work⟩

theorem decode_push [DecidableEq α] (a : α) (rs : List (Run α)) :
    (decode (push a rs)).result = a :: (decode rs).result := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    obtain ⟨b,n⟩ := r
    by_cases h : a = b
    · subst b
      simp [push, decode, emit]
    · simp [push, h, decode, emit]

theorem push_length [DecidableEq α] (a : α) (rs : List (Run α)) :
    (push a rs).length ≤ rs.length + 1 := by
  cases rs with
  | nil => simp [push]
  | cons r rs =>
    obtain ⟨b,n⟩ := r
    by_cases h : a = b <;> simp [push, h, Nat.le_succ]

theorem encode_spec [DecidableEq α] (xs : List α) :
    (decode (encode xs).result).result = xs ∧
      (encode xs).result.length ≤ xs.length ∧ (encode xs).work = xs.length := by
  induction xs with
  | nil => exact ⟨rfl, Nat.le_refl _, rfl⟩
  | cons a xs ih =>
    simp only [encode, decode_push, List.length_cons]
    exact ⟨congrArg (List.cons a) ih.1,
      Nat.le_trans (push_length _ _) (Nat.add_le_add_right ih.2.1 1),
      by omega⟩

theorem decode_work (rs : List (Run α)) :
    (decode rs).work = rs.length + (decode rs).result.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨a,n⟩ := r
    simp only [decode, List.length_cons, emit_length]
    omega

/-- Combined symbol visits, run visits and symbol emissions are at most
three times the input length. -/
theorem roundTrip [DecidableEq α] (xs : List α) :
    ((encode xs).thenDo decode).Meets (· = xs) (3 * xs.length) := by
  obtain ⟨hr, hl, hw⟩ := encode_spec xs
  refine ⟨hr, ?_⟩
  change (encode xs).work + (decode (encode xs).result).work ≤ _
  rw [hw, decode_work, hr]
  omega

end Codec
