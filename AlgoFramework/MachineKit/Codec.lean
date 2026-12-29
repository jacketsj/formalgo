import MachineKit.Field

/-! Reading and writing are independent. Each codec may choose scratch
variables above its live inputs. A decoder appends fresh owned arrays.
An encoder pays once for the contents of its own arrays. -/
namespace MachineKit.Control
open Formalgo.Lib.IR Layout

abbrev words {A : Type} [Formalgo.Code A Nat] (x : A) :=
  Formalgo.Code.encode (Value := Nat) x

/-- A decoder can be placed at any field offset. It leaves earlier
fields, the existing heap prefix and the remaining input intact. -/
class Reader (A : Type) [Layout A] [Formalgo.Code A Nat] where
  read : Nat → Stmt
  formed : ∀ b, (read b).wfCalls []
  factor : Nat
  sound : ∀ {W b : Nat} {x : A} {st : State} {rest : List Nat},
    1 < W → st.heap.length + count (A := A) < W →
    st.inStream = words x ++ rest → (∀ n ∈ words x, n < W) →
    ∃ out k, Exec [] W (read b) st out k ∧ k ≤ factor * ((words x).length + 1) ∧
      out.inStream = rest ∧ out.outStream = st.outStream ∧
      out.heap = st.heap ++ arrays x ∧ (∀ i < b, out.env i = st.env i) ∧
      Span b (fields x) out.env ∧ (∀ n ∈ fields x, n < W) ∧ Bounded W (arrays x)

/-- A writer takes a field offset, a block offset and a scratch boundary.
All fields below the boundary remain available to subsequent writers. -/
class Writer (A : Type) [Layout A] [Formalgo.Code A Nat] where
  write : Nat → Nat → Nat → Stmt
  formed : ∀ b d t, (write b d t).wfCalls []
  factor : Nat
  sound : ∀ {W b d t : Nat} {x : A} {st : State},
    1 < W → st.heap.length < W → Bounded W st.heap →
    b + width (A := A) ≤ t → Span b (fields x) st.env → (∀ n ∈ fields x, n < W) →
    Slice d (arrays x) st.heap →
    ∃ out k, Exec [] W (write b d t) st out k ∧ k ≤ factor * (heapWords (arrays x) + 1) ∧
      out.inStream = st.inStream ∧ out.outStream = st.outStream ++ words x ∧
      out.heap = st.heap ∧ ∀ i < t, out.env i = st.env i

end MachineKit.Control
