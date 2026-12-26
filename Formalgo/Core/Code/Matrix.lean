import Mathlib.LinearAlgebra.Matrix.Defs
import Formalgo.Core.Code

/-!
# Codes for matrices
Codes for Mathlib's matrices.
-/

namespace Formalgo.Code

/-- A matrix is written row by row, as a function from rows to functions from columns to entries. -/
instance matrix {m n α Value : Type*} [Code (m → n → α) Value] : Code (Matrix m n α) Value where
  encode M := encode (Matrix.of.symm M)
  decode stream :=
    let (f, stream) : (m → n → α) × _ := decode stream
    (Matrix.of f, stream)

end Formalgo.Code
