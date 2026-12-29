import BlockFlow.Impl.Finite.Serialization.Columns
import BlockFlow.Impl.Finite.Serialization.Header

/-!
# Serializing a rational sparse system

The signed value at zero is obtained from the closed-form coefficients.
The stored absolute value alone does not determine the sign of this
field. The other coefficient is the product of the two barrier factors.
-/

namespace BlockFlow.Impl.Finite.Serialization

open BlockFlow.Gen BlockFlow.Gen.NaturalSampler BlockFlow.Rbcd BlockFlow.Rbcd.ScalarData
open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.FixedGrid.Storage.Assemble

variable {N p q : ℕ}

def row (d : SysData ℚ N p q) (n : ℕ) (i : Fin q) : List Entry :=
  let c := d.coord i
  List.ofFn fun l => ((d.rowCol c l).val, encode n (d.rowVal c l))

def origin (f : FCoefs ℚ N) (c : Fin N) := f.1 c * (f.2.1 c - f.2.2 c)

def barrier (f : FCoefs ℚ N) (c : Fin N) := f.1 c * f.2.2 c

def block (d : SysData ℚ N p q) (f : FCoefs ℚ N) (n : ℕ) (i : Fin q) : Meta :=
  let c := d.coord i
  (c.val, encode n (origin f c), encode n (barrier f c))

def payload (d : SysData ℚ N p q) (f : FCoefs ℚ N) (n : ℕ) : Payload :=
  (((columns d n).words (height q), List.ofFn fun j => encode n (d.g j)),
    Segments.countEncode (List.ofFn (row d n)), List.ofFn (block d f n))

variable {S : SaddleSystem} (a : ScalarData S) (d : SysData ℚ S.N S.p S.q) (f : FCoefs ℚ S.N)

structure Coefficients : Prop where
  zero : ∀ c, (origin f c : ℝ) = S.F 0 c
  factor : ∀ c, (barrier f c : ℝ) = a.B c

theorem row_eq (n : ℕ) : row d n = rowFields (S := S) d.real n := by
  funext i
  simp only [row, rowFields, encode_eq, SysData.real]

theorem block_eq (hf : Coefficients a f) (n : ℕ) : block d f n = blockFields a d.real n := by
  funext i
  simp only [block, blockFields, encode_eq, hf.zero, hf.factor, SysData.real]

-- Sketch: The prefix difference, offset, row and block conversions
-- respect the stored order. The packing function is identical.
theorem payload_eq (hd : d.real.Rep S) (hf : Coefficients a f)
    (R : ℝ) (k g n D : ℕ) (U s lo hi : ℝ) :
    payload d f n = (primitiveInput a d.real R k g n D U s lo hi).1 := by
  rw [payload, columns_eq d hd, row_eq (S := S), block_eq a d f hf]
  simp only [primitiveInput, offsets, encode_eq, SysData.real]

end BlockFlow.Impl.Finite.Serialization
