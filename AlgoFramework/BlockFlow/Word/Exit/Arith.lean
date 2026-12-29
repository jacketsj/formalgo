import Engine.FixedGridFloor
import Engine.Coordinates

/-! # Array and signed-word facts used by the exit proofs -/

namespace BlockFlow.Word.Exit

open Engine Engine.FixedGrid

/-! ## Signed words -/

theorem raw_integer (p : Parts) : (integer p : ℝ) = raw p := by simp [integer, raw]

theorem raw_zero : raw ((0, 0) : Parts) = 0 := by simp [raw]

theorem canonical_add (p q : Parts) : canonical (add p q) := normalize_canonical _

theorem canonical_sub (p q : Parts) : canonical (sub p q) := normalize_canonical _

theorem canonical_zero : canonical ((0, 0) : Parts) := Or.inl rfl

theorem magnitude_of_canonical {p : Parts} (h : canonical p) : (magnitude p : ℝ) = |raw p| := by
  unfold magnitude raw
  rcases h with h | h
  · simp [h]
  · simp [h]

/-! ## Reading arrays -/

theorem read_of_lt {α : Type} [Inhabited α] (xs : List α) {i : ℕ} (h : i < xs.length) :
    Coordinates.read xs i = xs[i] := by
  simp [Coordinates.read, h]

theorem read_map_range {α : Type} [Inhabited α] (f : ℕ → α) {n i : ℕ} (h : i < n) :
    Coordinates.read ((List.range n).map f) i = f i := by
  rw [read_of_lt _ (by simpa using h)]
  simp

theorem read_map {α β : Type} [Inhabited α] [Inhabited β] (f : α → β) (xs : List α) {i : ℕ}
    (h : i < xs.length) : Coordinates.read (xs.map f) i = f (Coordinates.read xs i) := by
  rw [read_of_lt _ (by simpa using h), read_of_lt _ h, List.getElem_map]

theorem read_set {α : Type} [Inhabited α] (xs : List α) (i j : ℕ) (a : α) (hj : j < xs.length) :
    Coordinates.read (xs.set i a) j = if i = j then a else Coordinates.read xs j := by
  rw [read_of_lt _ (by simpa using hj), read_of_lt _ hj, List.getElem_set]

theorem read_replicate_zero (n j : ℕ) :
    Coordinates.read (List.replicate n ((0, 0) : Parts)) j = (0, 0) := by
  unfold Coordinates.read
  rcases lt_or_ge j n with h | h
  · simp [h]
  · rw [List.getElem?_eq_none (by simpa using h)]
    rfl

/-- A read of a list cast elementwise, as `(read xs i : ℝ)` elaborates. -/
theorem read_cast (xs : List ℕ) (i : ℕ) :
    Coordinates.read (do let a ← xs; pure ((a : ℕ) : ℝ)) i =
      ((Coordinates.read xs i : ℕ) : ℝ) := by
  have h : (do let a ← xs; pure ((a : ℕ) : ℝ)) = List.map (Nat.cast (R := ℝ)) xs := by
    induction xs with
    | nil => rfl
    | cons a l ih =>
      change (a : ℝ) :: (do let a ← l; pure ((a : ℕ) : ℝ)) = _
      rw [ih]
      rfl
  rw [h]
  unfold Coordinates.read
  rw [List.getElem?_map]
  cases xs[i]? with
  | none => exact Nat.cast_zero.symm
  | some v => rfl

/-! ## Scatter passes -/

/-- Accumulation over `range m` of an array of signed words. -/
theorem foldl_scatter (step : List Parts → ℕ → List Parts) (n j m : ℕ) (c : ℕ → ℝ)
    (init : List Parts) (hlen : init.length = n) (hcan : canonical (Coordinates.read init j))
    (hstep : ∀ acc e, e < m → acc.length = n → canonical (Coordinates.read acc j) →
      (step acc e).length = n ∧ canonical (Coordinates.read (step acc e) j) ∧
        raw (Coordinates.read (step acc e) j) = raw (Coordinates.read acc j) + c e) :
    let out := (List.range m).foldl step init
    out.length = n ∧ canonical (Coordinates.read out j) ∧
      raw (Coordinates.read out j) =
        raw (Coordinates.read init j) + ∑ e ∈ Finset.range m, c e := by
  induction m with
  | zero => simpa using ⟨hlen, hcan⟩
  | succ m ih =>
    obtain ⟨hl, hc, hv⟩ := ih (fun acc e he => hstep acc e (by omega))
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨hl', hc', hv'⟩ := hstep _ m (by omega) hl hc
    refine ⟨hl', hc', ?_⟩
    rw [hv', hv, Finset.sum_range_succ, add_assoc]

/-- Writes at distinct indices: each written cell holds its own value. -/
theorem foldl_set_hit {α : Type} [Inhabited α] (g : ℕ → ℕ) (v : ℕ → α) (b : List α) (n : ℕ)
    (hinj : ∀ k < n, ∀ l < n, g k = g l → k = l) :
    ((List.range n).foldl (fun acc k => acc.set (g k) (v k)) b).length = b.length ∧
      ∀ k < n, g k < b.length →
        Coordinates.read ((List.range n).foldl (fun acc k => acc.set (g k) (v k)) b) (g k) =
          v k := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hl, hv⟩ := ih (fun k hk l hl => hinj k (by omega) l (by omega))
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨by simpa using hl, fun k hk hb => ?_⟩
    rw [read_set _ _ _ _ (hl ▸ hb)]
    split
    · rename_i h
      rw [hinj n (by omega) k hk h]
    · rename_i h
      have hkn : k < n := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h' | h'
        · exact h'
        · exact absurd (by rw [h']) h
      exact hv k hkn hb

/-- Cells outside the written indices are unchanged. -/
theorem foldl_set_miss {α : Type} [Inhabited α] (g : ℕ → ℕ) (v : ℕ → α) (b : List α)
    (n j : ℕ) (hj : j < b.length) (h : ∀ k < n, g k ≠ j) :
    Coordinates.read ((List.range n).foldl (fun acc k => acc.set (g k) (v k)) b) j =
      Coordinates.read b j := by
  have hlen : ∀ n, ((List.range n).foldl (fun acc k => acc.set (g k) (v k)) b).length =
      b.length := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, ih]
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [read_set _ _ _ _ (by rw [hlen]; exact hj), if_neg (h n (by omega))]
    exact ih (fun k hk => h k (by omega))

end BlockFlow.Word.Exit
