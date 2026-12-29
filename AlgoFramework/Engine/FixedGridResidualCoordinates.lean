import Engine.FixedGridCoordinateBounds
import Engine.FixedGridResidualCheckPlan

/-!
# Cost of checking a bounded coordinate vector

The scan only uses the logarithms of the grid and current coordinate
numerators. Its cost is independent of cached dot product sizes, the
norm counter and the outcome of the residual test.
-/

namespace Engine.FixedGrid.Residual

open Storage

private theorem logWork {b n : Nat} {v : Parts}
    (hn : n ≤ 2 ^ b) (hv : magnitude v ≤ 2 ^ b) :
    Price.hWork n v ≤ 4 * b + 13 := by
  have hs : v.1 + v.2 + n ≤ 2 ^ (b + 1) := by
    rw [pow_succ]
    unfold magnitude at hv
    omega
  have hl : (v.1 + v.2 + n).log2 ≤ b + 1 := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_mono_right hs).trans_eq (Nat.log_pow (by decide) _)
  unfold Price.hWork
  omega

def scanBound (s : Static) (b : Nat) :=
  2 * storedSupport s + s.2.2.length * (4 * b + 24) + s.1.length * (4 * b + 40) + 9

-- Sketch: Add the indexed reads to the two uniform height bounds.
theorem checkWork_of_coordinates (x : CheckInput) {b : Nat}
    (hn : x.2.1.1 ≤ 2 ^ b) (ht : CoordinatesWithin (2 ^ b) x.2.2.1) :
    checkWorkStaged x ≤ scanBound x.1 b := by
  have hp (is : List Nat) :
      (is.map fun j => priceFee x j + 3).sum ≤ is.length * (4 * b + 20) := by
    induction is with
    | nil => simp
    | cons j js ih =>
      have h : priceFee x j ≤ 4 * b + 17 := by
        have hh := logWork hn (ht.readPrice j)
        change Price.hWork x.2.1.1 (Storage.read x.2.2.1.2.1 j).1 + 2 + 2 ≤ _
        omega
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  have hb (is : List Nat) :
      (is.map fun i => primalFee x i + 3).sum ≤
        2 * (is.map (rowCount x.1)).sum + is.length * (4 * b + 28) := by
    induction is with
    | nil => simp
    | cons i js ih =>
      have h : primalFee x i ≤ 2 * rowCount x.1 i + 4 * b + 25 := by
        have hh := logWork hn (ht.readPrimal (blockAt x.1 i).1)
        change 2 * rowCount x.1 i + (Price.hWork x.2.1.1
          (Storage.read x.2.2.1.1 (blockAt x.1 i).1) + 2) + 10 ≤ _
        omega
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  have hp' := hp (List.range x.1.2.2.length)
  have hb' := hb (List.range x.1.1.length)
  simp only [List.length_range, Nat.mul_add] at hp' hb'
  unfold checkWorkStaged checkWork scanBound storedSupport
  simp only [Nat.mul_add]
  omega

end Engine.FixedGrid.Residual
