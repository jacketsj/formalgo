import Formalgo.Core.Code

namespace MachineKit.Framed

open Formalgo

/-- A natural-valued code recovers its value from any stream beginning with
that value's encoding. The stream after the encoded prefix is arbitrary. -/
class Decodes (A : Type*) [Code A Nat] : Prop where
  decode_prefix (x : A) (s : Nat → Nat)
    (h : ∀ i (hi : i < (Code.encode (Value := Nat) x).length),
      s i = (Code.encode (Value := Nat) x)[i]) : (Code.decode (α := A) s).1 = x

end MachineKit.Framed
