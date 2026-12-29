import BlockFlow.Applications.Circuit.Precision.FiniteService
import Engine.Coordinates

/-! # Flat physical circuit records

The immutable circuit table contains one row per topological gate.
Each row records its tag, predecessor or input indices, and
literal words. It represents source indices directly and
does not contain evaluated intermediate values. The mutable
forward and adjoint arrays are allocated separately.
-/
namespace BlockFlow.Applications.Circuit.Precision.Physical

open FloatWords Engine.Coordinates

abbrev Row := Nat × Nat × Nat × Words
abbrev Header := Nat × Nat × Nat × Nat -- precision, scale, magnitude cap, output
abbrev Static := Header × List Words × List Row

def precision (x : Static) : Nat := x.1.1
def gridScale (x : Static) : Nat := x.1.2.1
def magnitudeCap (x : Static) : Nat := x.1.2.2.1
def outputIndex (x : Static) : Nat := x.1.2.2.2
def inputCount (x : Static) : Nat := x.2.1.length
def gateCount (x : Static) : Nat := x.2.2.length
def gateAt (x : Static) (i : Nat) : Row := Engine.Coordinates.read x.2.2 i

def zeroWord : Words := ((0,0),0)

variable {J n : Nat}

def gateRow (literal : ℝ → Words) : Gate J n → Row
  | .input j => (0,j.val,0,zeroWord)
  | .constant a _ => (1,0,0,literal a)
  | .add i j => (2,i.val,j.val,zeroWord)
  | .mul i j => (3,i.val,j.val,zeroWord)
  | .div i j => (4,i.val,j.val,zeroWord)

/-- Traverse the source snoc sequence with a tail accumulator.
Only the structural row metadata and literal encodings are used. -/
def rowsInto (literal : ℝ → Words) : {n : Nat} → DAG J n → List Row → List Row
  | _, .empty, tail => tail
  | _, .snoc d g, tail => rowsInto literal d (gateRow literal g::tail)

def rows (literal : ℝ → Words) (d : DAG J n) : List Row := rowsInto literal d []

theorem rows_into (literal : ℝ → Words) (d : DAG J n) (tail : List Row) :
    rowsInto literal d tail = rows literal d ++ tail := by
  induction d generalizing tail with
  | empty => rfl
  | snoc d g ih =>
    unfold rows
    simp only [rowsInto]
    rw [ih,ih]
    simp

theorem rows_snoc (literal : ℝ → Words) (d : DAG J n) (g : Gate J n) :
    rows literal (d.snoc g) = rows literal d ++ [gateRow literal g] :=
  rows_into literal d _

theorem rows_length (literal : ℝ → Words) (d : DAG J n) :
    (rows literal d).length = n := by
  induction d with
  | empty => rfl
  | snoc d g ih => simp [rows_snoc,ih]

def sourceStatic (b C : Nat) (c : Circuit J) (literal : ℝ → Words)
    (input : Fin J → Words) : Static :=
  ((b,scale b,C,c.out.val),List.ofFn input,rows literal c.dag)

theorem source_counts (b C : Nat) (c : Circuit J) (literal : ℝ → Words)
    (input : Fin J → Words) :
    inputCount (sourceStatic b C c literal input) = J ∧
      gateCount (sourceStatic b C c literal input) = c.size := by
  simp [sourceStatic,inputCount,gateCount,rows_length]

def clampParts (C : Nat) (p : Engine.FixedGrid.Parts) : Engine.FixedGrid.Parts :=
  (min C p.1,min C p.2)

def clampWord (C : Nat) (w : Words) : Words :=
  (clampParts C w.1,min C w.2)

def FitsParts (C : Nat) (p : Engine.FixedGrid.Parts) : Prop := p.1 ≤ C ∧ p.2 ≤ C
def FitsWord (C : Nat) (w : Words) : Prop := FitsParts C w.1 ∧ w.2 ≤ C

theorem clampParts_fit (C : Nat) (p : Engine.FixedGrid.Parts) : FitsParts C (clampParts C p) :=
  ⟨min_le_left _ _,min_le_left _ _⟩

theorem clampWord_fit (C : Nat) (w : Words) : FitsWord C (clampWord C w) :=
  ⟨clampParts_fit _ _,min_le_left _ _⟩

theorem clampParts_exact (C : Nat) (p : Engine.FixedGrid.Parts) (hp : FitsParts C p) :
    clampParts C p = p := by
  simp [clampParts,min_eq_right hp.1,min_eq_right hp.2]

theorem clampWord_exact (C : Nat) (w : Words) (hw : FitsWord C w) :
    clampWord C w = w := by
  simp [clampWord,clampParts_exact _ _ hw.1,min_eq_right hw.2]

theorem read_ofFn {A : Type} [Inhabited A] {n : Nat} (f : Fin n → A) (i : Fin n) :
    Engine.Coordinates.read (List.ofFn f) i.val = f i := by
  unfold Engine.Coordinates.read
  rw [List.getElem?_eq_getElem (by simpa using i.isLt)]
  simp only [List.getElem_ofFn,Option.getD_some]

theorem read_vectorList {A : Type} [Inhabited A] {n : Nat}
    (v : Vector A n) (i : Fin n) : Engine.Coordinates.read v.toList i.val = v[i.val] := by
  unfold Engine.Coordinates.read
  rw [List.getElem?_eq_getElem (by simpa using i.isLt)]
  simp

end BlockFlow.Applications.Circuit.Precision.Physical
