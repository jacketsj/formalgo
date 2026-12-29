import MachineKit.Layout
import MachineKit.Codec

/-! A list of flat records is stored as a logical length and a contiguous
payload of encoded fields. The layout itself is independent of the codec. -/
namespace MachineKit.Control

/-- The mathematical view of a packed row array. -/
def rows {A : Type} [Formalgo.Code A Nat] (xs : List A) : Nat × List Nat :=
  (xs.length, xs.flatMap words)

instance Layout.rows {A B : Type} [Formalgo.Code A Nat] [Formalgo.Code B Nat] :
    Layout (List (A × B)) := Layout.via (MachineKit.Control.rows (A := A × B))

theorem words_rows {A : Type} [Formalgo.Code A Nat] (xs : List A) :
    words xs = xs.length :: (rows xs).2 := rfl

/-- Every row contributes exactly its fixed local width to the payload. -/
theorem length_payload {A : Type} [Layout A] [Formalgo.Code A Nat] [Layout.Flat A]
    (xs : List A) : (rows xs).2.length = Layout.width (A := A) * xs.length := by
  induction xs with
  | nil => simp [rows]
  | cons x xs ih =>
    change (words x ++ (rows xs).2).length = Layout.width (A := A) * (xs.length + 1)
    have hw : (words x).length = Layout.width (A := A) :=
      (congrArg List.length (Layout.Flat.encode x)).symm.trans (Layout.length x)
    rw [List.length_append, hw, ih, Nat.mul_succ, Nat.add_comm]

end MachineKit.Control
