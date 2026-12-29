import BlockFlow.Impl.Finite.Serialization.PayloadWordsData
import Engine.WordMetric

/-! Structural serialization size. The fieldwise pack copies a
constant number of natural words per sparse entry and coordinate.
Each prefix endpoint is copied at most twice in the adjacent-pair
representation. The subsequent machine traversal consumes exactly
that representation. -/

namespace BlockFlow.Impl.Finite.Serialization.PayloadWords
open Formalgo Formalgo.Lib.IR Engine.FixedGrid.Storage

private abbrev words {A : Type} [Code A Nat] (x : A) := Code.encode (Value := Nat) x

private theorem prodWords {A B : Type} [Code A Nat] [Code B Nat] (a : A) (b : B) :
    (words (a, b)).length = (words a).length + (words b).length := by
  change (words a ++ words b).length = _
  exact List.length_append

private theorem natWords (n : Nat) : (words n).length = 1 := rfl

private theorem listWords {A : Type} [Code A Nat] (xs : List A) (k : Nat)
    (h : ∀ a : A, (words a).length = k) : (words xs).length = k * xs.length + 1 := by
  change ([xs.length] ++ xs.flatMap words).length = _
  have he : (xs.flatMap words).length = k * xs.length := by
    induction xs with
    | nil => simp
    | cons a rest ih => simp only [List.flatMap_cons, List.length_append, h, ih,
        List.length_cons, Nat.mul_succ]; omega
  rw [List.length_append, List.length_singleton, he]
  omega

private theorem natListWords (xs : List Nat) : (words xs).length = xs.length + 1 := by
  simpa using listWords xs 1 natWords

private theorem ratioListWords (xs : List Ratio) : (words xs).length = 3 * xs.length + 1 :=
  listWords xs 3 (fun _ => rfl)

private theorem prefixListWords (xs : List Prefix) : (words xs).length = 6 * xs.length + 1 :=
  listWords xs 6 (fun _ => rfl)

private theorem rowListWords (xs : List RowEntry) : (words xs).length = 4 * xs.length + 1 :=
  listWords xs 4 (fun _ => rfl)

private theorem blockListWords (xs : List BlockEntry) : (words xs).length = 10 * xs.length + 1 :=
  listWords xs 10 (fun _ => rfl)

/-- One grid and one block count, seven list headers, and fixed-size
numeric records. No words for computed differences or products. -/
theorem words_length (x : Input) :
    (words x).length =
      9 + x.2.1.2.1.length + x.2.1.2.2.1.length + 6 * x.2.1.2.2.2.length +
        3 * x.2.2.1.length + x.2.2.2.1.1.length + 4 * x.2.2.2.1.2.length +
        10 * x.2.2.2.2.length := by
  rcases x with ⟨S, ⟨q, ls, keys, pre⟩, gs, ⟨rs, vals⟩, bs⟩
  simp only [prodWords, natWords, natListWords, prefixListWords, ratioListWords,
    rowListWords, blockListWords]
  omega

variable {N p q : Nat}

def columnCells (d : SysData ℚ N p q) : Nat := (List.ofFn d.colLen).sum
def rowCells (d : SysData ℚ N p q) : Nat :=
  (List.ofFn fun i => d.rowLen (d.coord i)).sum

theorem keys_length (d : SysData ℚ N p q) (f : FCoefs ℚ N) :
    (pack d f).1.2.2.1.length = columnCells d := by
  simp [pack, columnCells, List.length_flatten, List.map_ofFn, Function.comp_def]

theorem prefixes_length (d : SysData ℚ N p q) (f : FCoefs ℚ N) :
    (pack d f).1.2.2.2.length = columnCells d := by
  simp [pack, columnCells, List.length_flatten, List.map_ofFn, Function.comp_def]

theorem entries_length (d : SysData ℚ N p q) (f : FCoefs ℚ N) :
    (pack d f).2.2.1.2.length = rowCells d := by
  simp [pack, rowCells, rowRaw, Engine.Segments.countEncode, List.length_flatten,
    List.map_ofFn, Function.comp_def]

/-- The raw structural materialization is linear in the represented
sparse table sizes, even if the original block enumeration repeats a
coordinate. On a valid singleton system each row is visited once. -/
theorem pack_words_length (d : SysData ℚ N p q) (f : FCoefs ℚ N) (S : Nat) :
    (words (S, pack d f)).length =
      9 + 4 * p + 11 * q + 7 * columnCells d + 4 * rowCells d := by
  rw [words_length, keys_length, prefixes_length, entries_length]
  simp [pack, Engine.Segments.countEncode]
  omega

end BlockFlow.Impl.Finite.Serialization.PayloadWords
