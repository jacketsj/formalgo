import BlockFlow.MaxFlow.Start.Seed
import Engine.Library.BitLength

/-!
# Computing the loop limits from integer data

Read the maximum original capacity in one scan. The decision scale is
an integer. Its ceiling binary logarithm is a floor logarithm of the
preceding integer plus one, including exact powers of two.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Gen BlockFlow.Impl.Stage

/-- Scan a nonnegative list, using zero for an empty graph. -/
def peak : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (peak xs)

-- Sketch: A bound on the maximum is equivalent to pointwise bounds.
theorem peak_le (xs : List ℕ) (b : ℕ) : peak xs ≤ b ↔ ∀ x ∈ xs, x ≤ b := by
  induction xs with
  | nil => simp [peak]
  | cons x xs ih => simp [peak, ih]

/-- Materialize the scale from stored capacities and public dimensions. -/
def scalePlan (cap : Vector ℕ P.m) : Charged ℕ :=
  let c := peak (List.ofFn (vectorFn cap))
  Charged.pay (3 * P.m + 9) (16 * (P.n + P.m + 2) ^ 3 * (c + 2))

-- Sketch: Use the pointwise description on the supplied vector.
theorem peak_eq (cap : Vector ℕ P.m) (hc : vectorFn cap = P.cap) :
    peak (List.ofFn (vectorFn cap)) = P.capMax := by
  rw [hc]
  apply le_antisymm
  · apply (peak_le _ _).mpr
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact P.cap_le_capMax i
  · apply Finset.sup_le
    intro i _
    exact (peak_le _ _).mp le_rfl _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

-- Sketch: The formula is integral, so taking the ceiling is exact.
theorem scalePlan_eq (cap : Vector ℕ P.m) (hc : vectorFn cap = P.cap) :
    (P.scalePlan cap).value = ⌈P.decisionScale⌉₊ := by
  have he : P.decisionScale = ((P.scalePlan cap).value : ℝ) := by
    simp [decisionScale, scalePlan, P.peak_eq cap hc]
  rw [he, Nat.ceil_natCast]

-- Sketch: At both ends compare a power of two to the two adjacent integers.
theorem ceil_bits_eq {x : ℕ} (h : 1 < x) : (x - 1).log2 + 1 = Nat.clog 2 x := by
  rw [Nat.log2_eq_log_two]
  apply le_antisymm
  · apply Nat.log_lt_of_lt_pow (by omega : x - 1 ≠ 0)
    have := Nat.le_pow_clog (by decide : 1 < 2) x
    omega
  · apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (x - 1)
    omega

/-- Charge the verified binary logarithm loop at the preceding argument. -/
def bitsPlan (cap : Vector ℕ P.m) : Charged ℕ :=
  (P.scalePlan cap).thenDo fun x =>
    Charged.pay (Engine.Library.log2.cost (x - 1) + 2) ((x - 1).log2 + 1)

-- Sketch: The scale is at least sixteen even with zero edges.
theorem bitsPlan_eq (cap : Vector ℕ P.m) (hc : vectorFn cap = P.cap) :
    (P.bitsPlan cap).value = scaleBits P.decisionScale := by
  have hx : 1 < (P.scalePlan cap).value := by
    simp only [scalePlan, Charged.pay_value]
    have hp : 0 < (P.n + P.m + 2) ^ 3 *
        (peak (List.ofFn (vectorFn cap)) + 2) := by positivity
    rw [Nat.mul_assoc]
    omega
  rw [bitsPlan, Charged.thenDo_value, Charged.pay_value, ceil_bits_eq hx,
    P.scalePlan_eq cap hc, scaleBits]

-- Sketch: One scan, one logarithm and constant integer overhead.
theorem bitsPlan_cost (cap : Vector ℕ P.m) :
    (P.bitsPlan cap).cost = 3 * P.m + 2 * (P.bitsPlan cap).value + 12 := by
  simp only [bitsPlan, Charged.thenDo_cost, Charged.thenDo_value, Charged.pay_cost,
    Charged.pay_value, scalePlan, Engine.Library.log2]
  omega

end BlockFlow.MaxFlow.Input
