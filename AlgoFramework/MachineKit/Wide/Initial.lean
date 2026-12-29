import Formalgo.Lib.IR.NatRAM

/-! # Initial natural RAM tape

The arena compiler reads the same natural packet layout independently of
the eventual machine word size. Registers, memory and the three logical
tape header cells start at zero.
-/
namespace MachineKit.Wide

open Formalgo.Lib.IR

/-- The logical tape prefix, with one packet of three cells per input word. -/
def inputTapeWords (xs : List ℕ) : List ℕ :=
  [0, 0, 0] ++ xs.flatMap (fun x => [1, x, 0])

/-- Zero registers and memory, with blank cells after the input packets. -/
def initial (xs : List ℕ) : NatState :=
  ⟨0, fun _ => 0, fun _ => 0, fun i => ((inputTapeWords xs)[i]?).getD 0⟩

-- Sketch: Every input word contributes exactly three cells.
theorem inputTapeWords_length (xs : List ℕ) :
    (inputTapeWords xs).length = 3 + 3 * xs.length := by
  simp [inputTapeWords, List.length_flatMap, Nat.mul_comm]; omega

-- Sketch: Remove the first packet to reduce the index by three.
private theorem packet (xs : List ℕ) (i : ℕ) (hi : i < xs.length) :
    let ws := xs.flatMap (fun x => [1, x, 0])
    ws[3 * i]? = some 1 ∧ ws[3 * i + 1]? = some xs[i] ∧
      ws[3 * i + 2]? = some 0 := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      have hj : i < xs.length := by simp at hi; omega
      obtain ⟨h0, h1, h2⟩ := ih i hj
      dsimp only at *
      simp only [List.flatMap_cons]
      rw [List.getElem?_append_right (by simp; omega),
        List.getElem?_append_right (by simp; omega),
        List.getElem?_append_right (by simp; omega)]
      simpa only [List.length_cons, List.length_nil, List.getElem_cons_succ,
        show 3 * (i + 1) - 3 = 3 * i by omega,
        show 3 * (i + 1) + 1 - 3 = 3 * i + 1 by omega,
        show 3 * (i + 1) + 2 - 3 = 3 * i + 2 by omega] using And.intro h0 (And.intro h1 h2)

-- Sketch: The three-cell prefix shifts every packet by three positions.
theorem initial_packet (xs : List ℕ) (i : ℕ) (hi : i < xs.length) :
    (initial xs).tape (3 + 3 * i) = 1 ∧
      (initial xs).tape (3 + 3 * i + 1) = xs[i] ∧
      (initial xs).tape (3 + 3 * i + 2) = 0 := by
  obtain ⟨h0, h1, h2⟩ := packet xs i hi
  simp only [initial, inputTapeWords]
  rw [List.getElem?_append_right (by simp),
    List.getElem?_append_right (by simp; omega),
    List.getElem?_append_right (by simp; omega)]
  simp only [List.length_cons, List.length_nil,
    show 3 + 3 * i - 3 = 3 * i by omega,
    show 3 + 3 * i + 1 - 3 = 3 * i + 1 by omega,
    show 3 + 3 * i + 2 - 3 = 3 * i + 2 by omega, h0, h1, h2,
    Option.getD_some, and_self]

-- Sketch: Out-of-range reads on the finite prefix are blank.
theorem initial_tape_zero (xs : List ℕ) {i : ℕ} (hi : 3 + 3 * xs.length ≤ i) :
    (initial xs).tape i = 0 := by
  have h := hi
  rw [← inputTapeWords_length] at h
  simp [initial, List.getElem?_eq_none h]

-- Sketch: Every nonblank cell is either a marker or an input value.
theorem initial_tape_lt (xs : List ℕ) {W : ℕ} (hW : 1 < W)
    (hx : ∀ v ∈ xs, v < W) (i : ℕ) : (initial xs).tape i < W := by
  unfold initial
  cases h : (inputTapeWords xs)[i]? with
  | none => simp [h]; omega
  | some v =>
    have hv := List.mem_of_getElem? h
    simp only [inputTapeWords, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_flatMap] at hv
    simp only [h, Option.getD_some]
    rcases hv with h0 | ⟨u, hu, hv⟩
    · rcases h0 with rfl | rfl | rfl <;> omega
    · rcases hv with rfl | rfl | rfl
      · omega
      · exact hx _ hu
      · omega

-- Sketch: Truncation at any larger tape bound preserves the initial state.
theorem initial_truncate (xs : List ℕ) {maxTape : ℕ}
    (h : 3 + 3 * xs.length ≤ maxTape) :
    (fun i => if i < maxTape then (initial xs).tape i else 0) = (initial xs).tape := by
  funext i
  by_cases hi : i < maxTape
  · simp [hi]
  · rw [if_neg hi, initial_tape_zero xs (by omega)]

end MachineKit.Wide
