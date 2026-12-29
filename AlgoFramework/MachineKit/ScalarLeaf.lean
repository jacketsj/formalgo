import Lean
import Mathlib.Data.Real.Basic

/-! A scalar leaf is kept intact when representing finite families. Its
internal Lean record is proof infrastructure and must not become a machine
layout. This registration supplies only a representation boundary; each
execution backend is responsible for compiling operations on the leaf. -/

register_label_attr source_scalar_leaf

namespace MachineKit.Control.Quote
open Lean Meta

/-- Recognize an explicitly registered scalar type after reducing aliases.
An indexed family of scalars has a uniform list representation, irrespective
of which executable target supports its arithmetic. -/
def isScalarLeaf (A : Expr) : MetaM Bool := do
  let t ← whnf A
  let .const name _ := t | return false
  return [``Nat, ``Bool, ``Real].contains name || (← labelled `source_scalar_leaf).contains name

end MachineKit.Control.Quote
