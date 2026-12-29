import Engine.RationalSegmentSums
import Engine.Segments

/-!
# Encoding sparse rows with one index payload

Each row refers to a contiguous segment. Repeated indices represent
repeated contributions. The lengths may vary arbitrarily.
-/

namespace Engine.RationalWords.SegmentSums

variable {n m : Nat} (r : Fin n → List (Fin m)) (f : Fin m → ℚ)

def keys := List.ofFn (fun j => (r j).map Fin.val)
def data := Segments.encode (keys r)
def values := List.ofFn (fun i => encode (f i))
def entry (j : Fin n) : Header := (Segments.start (data r) j.val, (r j).length)

def pack (C : Nat) : Env := (C,(values f,(data r).2),n,List.ofFn (entry r))

theorem header (C : Nat) (j : Fin n) :
    RowBatch.header (pack r f C) j.val = entry r j := by
  simp [RowBatch.header, pack, Coordinates.read, j.isLt]

theorem keys_get (j : Fin n) : (keys r)[j.val]'(by simp [keys]) = (r j).map Fin.val := by
  simp [keys]

-- Sketch: The stored stop offset never exceeds the payload length.
theorem range_le (j : Fin n) :
    Segments.start (data r) j.val + (r j).length ≤ (data r).2.length := by
  have hl : j.val < (keys r).length := by simp [keys]
  have hs := Segments.stop_le_payload (xs := keys r) hl
  rw [Segments.stop_eq_start_add hl, keys_get, List.length_map] at hs
  exact hs

-- Sketch: Clamping leaves the exact represented length.
theorem row_size (C : Nat) (j : Fin n) :
    size (view (pack r f C).2.1 (RowBatch.header (pack r f C) j.val)) = (r j).length := by
  rw [header]
  change min (r j).length ((data r).2.length - Segments.start (data r) j.val) = _
  have := range_le r j
  exact min_eq_left (by omega)

-- Sketch: Recover the key from the payload and read its canonical word.
theorem term_eq (C : Nat) (j : Fin n) (i : Nat) (hi : i < (r j).length) :
    term (view (pack r f C).2.1 (RowBatch.header (pack r f C) j.val)) i =
      (1, encode (f (r j)[i])) := by
  have hl : j.val < (keys r).length := by simp [keys]
  have hs : Segments.size (data r) j.val = (r j).length := by
    rw [data, Segments.size_encode hl, keys_get, List.length_map]
  have hg := Segments.get_encode (xs := keys r) hl (j := i) (by simpa [keys_get] using hi)
  simp only [keys_get, List.getElem_map] at hg
  change (if i < Segments.size (data r) j.val then
    Coordinates.read (data r).2 (Segments.start (data r) j.val + i) else default) = _ at hg
  rw [hs, if_pos hi] at hg
  rw [header]
  change (1, Coordinates.read (values f) (Coordinates.read (data r).2
    (Segments.start (data r) j.val + i))) = _
  rw [hg]
  simp [values, Coordinates.read, ((r j)[i]).isLt]

end Engine.RationalWords.SegmentSums
