import Engine.Library.Provider
import Engine.NumberedTable

/-! Numbering-based materialization of finite affine constraints. -/

namespace Engine.Numbering

variable {I J α : Type} [Numbering I] [Numbering J] [Inhabited α]

/-- Row-major materialization coincides with numbering the product of
the two index types. -/
theorem materialize_matrix_table (a : I → J → α) :
    Rectangle.materialize (fun i : Fin (count I) => fun j : Fin (count J) =>
      a (element i) (element j)) = table (fun ij : I × J => a ij.1 ij.2) := by
  apply Rectangle.matrix_ext (m := count I) (n := count J)
  · exact Rectangle.length_materialize _
  · exact length_table _
  · rw [Rectangle.matrix_materialize]
    funext i j
    symm
    change Coordinates.read (table (fun ij : I × J => a ij.1 ij.2))
      (i.val * count J + j.val) = a (element i) (element j)
    simpa only [index_prod, index_element] using
      (read_table (fun ij : I × J => a ij.1 ij.2) (element i, element j))

end Engine.Numbering

namespace Engine.Library.Averaging.Dense

open Engine.Numbering

variable {I J : Type} [Numbering I] [Numbering J]

/-- Express the dense input using numbered scalar and product tables. -/
def packNumbered (p q : I → Form J) (B : Nat) : Input :=
  (count I, count J, B,
    (table (fun i => (p i).base), table (fun ij : I × J => (p ij.1).coeff ij.2)),
    (table (fun i => (q i).base), table (fun ij : I × J => (q ij.1).coeff ij.2)))

theorem pack_eq_packNumbered (p q : I → Form J) (B : Nat) :
    pack (equiv (ι := I)) (equiv (ι := J)) p q B = packNumbered p q B := by
  unfold pack packNumbered
  rw [← materialize_matrix_table (fun i j => (p i).coeff j),
    ← materialize_matrix_table (fun i j => (q i).coeff j)]
  rfl

@[simp] theorem rounds_packNumbered [Fintype I] (p q : I → Form J) (B : Nat) :
    rounds (packNumbered p q B) = Form.scale I B := by
  rw [← pack_eq_packNumbered, rounds_pack]

@[simp] theorem work_packNumbered (p q : I → Form J) (B : Nat) :
    work (packNumbered p q B) =
      (count I * B ^ 2 + 2) * (count I + 1) * (count J + 1) := rfl

theorem packNumbered_size (p q : I → Form J) (B : Nat) :
    (packNumbered p q B).2.2.2.1.1.length + (packNumbered p q B).2.2.2.1.2.length +
      (packNumbered p q B).2.2.2.2.1.length + (packNumbered p q B).2.2.2.2.2.length =
      2 * count I * (count J + 1) := by
  rw [← pack_eq_packNumbered]
  exact pack_size _ _ _ _ _

end Engine.Library.Averaging.Dense

namespace Engine.Library.Form.Provider

open Engine.Numbering Engine.Library.Averaging.Dense

variable (I J : Type) [Fintype I] [Fintype J] [Numbering I] [Numbering J]

/-- The dense provider in the numbering order of its rows and coordinates. -/
def tabulated (B : Nat) : Provider I J B :=
  materialized (equiv (ι := I)) (equiv (ι := J)) B

variable {I J}

/-- The provider's entire answer, in numbering order, is the materialized
dense solution of the numbered input. This holds at every declared width. -/
theorem table_run_tabulated (p q : I → Form J) (B : Nat) :
    Numbering.table ((tabulated I J B).run p q) =
      Coordinates.materialize (solve (packNumbered p q B)) := by
  rw [← pack_eq_packNumbered]
  unfold Numbering.table tabulated materialized
  congr 1
  funext j
  simp [element]

/-- Recover individual coordinates from the concrete solution table. -/
theorem run_tabulated (p q : I → Form J) (B : Nat) :
    (tabulated I J B).run p q =
      fromTable J (Coordinates.materialize (solve (packNumbered p q B))) := by
  rw [← table_run_tabulated, fromTable_table]

end Engine.Library.Form.Provider
