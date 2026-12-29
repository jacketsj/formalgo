import MachineKit.Growth

/-! A polynomial number of calls, each with a polynomial cost in its
original input and bounded index, has a polynomial aggregate cost. -/
namespace MachineKit.Control.Growth
open Formalgo Formalgo.Lib.IR
variable {A : Type} [Code A Nat]

private theorem foldr_max_le (xs : List Nat) {init cap : Nat} (hinit : init ≤ cap)
    (bound : ∀ n ∈ xs, n ≤ cap) : xs.foldr Nat.max init ≤ cap := by
  induction xs with
  | nil => exact hinit
  | cons x xs ih =>
    exact Nat.max_le.mpr
      ⟨bound x List.mem_cons_self, ih (fun n hn => bound n (List.mem_cons_of_mem _ hn))⟩

/-- Adding an index increases both the encoding length and the maximum
encoded value by at most the index and one additional word. -/
theorem metric_pair_nat_le (x : A) (i : Nat) : inputMetric (x, i) ≤ inputMetric x + i + 1 := by
  have hlen := length_le_inputMetric x
  change (Code.encode (Value := Nat) x ++ [i]).foldr Nat.max
    (Code.encode (Value := Nat) x ++ [i]).length ≤ inputMetric x + i + 1
  apply foldr_max_le
  · simp only [List.length_append, List.length_singleton]
    omega
  · intro n hn
    rcases List.mem_append.mp hn with hn | hn
    · have h := le_inputMetric x hn
      omega
    · obtain rfl := List.mem_singleton.mp hn
      omega

private theorem sum_map_le_mul {B : Type} (xs : List B) (f : B → Nat) (cap : Nat)
    (bound : ∀ x ∈ xs, f x ≤ cap) : (xs.map f).sum ≤ xs.length * cap := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := bound x List.mem_cons_self
    have hs := ih (fun i hi => bound i (List.mem_cons_of_mem _ hi))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- Sum the cost of indexed calls using the polynomial envelopes for the
number of calls and a single call. -/
instance rangeSum (n : A → Nat) (fee : A → Nat → Nat)
    [Growth n] [hfee : Growth (fun x : A × Nat => fee x.1 x.2)] :
    Growth (fun a => ((List.range (n a)).map (fee a)).sum) := by
  obtain ⟨C, d, hc⟩ := hfee.bound
  let cap (a : A) := C * (inputMetric a + n a + 3) ^ d
  letI : Growth cap := by
    dsimp [cap]
    infer_instance
  apply Growth.of_le (g := fun a => n a * cap a)
  intro a
  have h := sum_map_le_mul (List.range (n a)) (fee a) (cap a) (by
    intro i hi
    have hi' := List.mem_range.mp hi
    have hm := metric_pair_nat_le a i
    have hle : inputMetric (a, i) + 2 ≤ inputMetric a + n a + 3 := by omega
    exact (hc (a, i)).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hle d)))
  simpa only [List.length_range] using h

end MachineKit.Control.Growth
