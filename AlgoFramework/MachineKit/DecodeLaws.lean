import MachineKit.Decodes
import Formalgo.Lib.IR.CodeCompatBase

/-! Compositional prefix round trips for the standard natural-valued codes. -/
namespace MachineKit.Framed

open Formalgo Formalgo.Lib.IR

/-- A code recovers both its encoded value and the rest of the stream. -/
class RoundTrip (A : Type*) [Code A Nat] : Prop where
  decode_prepend (x : A) (rest : Nat → Nat) :
    Code.decode (prependStream (Code.encode (Value := Nat) x) rest) = (x, rest)

namespace RoundTrip

variable {A B : Type*}

instance nat : RoundTrip Nat where
  decode_prepend n rest := by
    change (prependStream [n] rest 0, fun i => prependStream [n] rest (i + 1)) = (n, rest)
    apply Prod.ext
    · rfl
    · funext i
      simp [prependStream]

instance prod [Code A Nat] [Code B Nat] [RoundTrip A] [RoundTrip B] :
    RoundTrip (A × B) where
  decode_prepend p rest := by
    rcases p with ⟨a, b⟩
    change Code.decode (prependStream (Code.encode a ++ Code.encode b) rest) = _
    rw [prependStream_append]
    dsimp only [Code.decode]
    rw [decode_prepend]
    dsimp only
    rw [decode_prepend]

instance sigma {B : A → Type*} [Code A Nat] [∀ a, Code (B a) Nat]
    [RoundTrip A] [∀ a, RoundTrip (B a)] : RoundTrip (Σ a, B a) where
  decode_prepend p rest := by
    rcases p with ⟨a, b⟩
    change Code.decode (prependStream (Code.encode a ++ Code.encode b) rest) = _
    rw [prependStream_append]
    dsimp only [Code.decode]
    rw [decode_prepend]
    dsimp only
    rw [decode_prepend]

theorem decodeMany_prepend [Code A Nat] [RoundTrip A] (xs : List A) (rest : Nat → Nat) :
    Code.decodeMany xs.length (prependStream (xs.flatMap Code.encode) rest) = (xs, rest) := by
  induction xs with
  | nil => simp [Code.decodeMany]
  | cons x xs ih =>
    rw [List.flatMap_cons, prependStream_append]
    simp only [List.length_cons, Code.decodeMany, decode_prepend, ih]

instance list [Code Nat Nat] [RoundTrip Nat] [Code A Nat] [RoundTrip A] : RoundTrip (List A) where
  decode_prepend xs rest := by
    change (let n := Code.decode (α := Nat) (prependStream
          (Code.encode xs.length ++ xs.flatMap Code.encode) rest)
        Code.decodeMany (α := A) n.1 n.2) = (xs, rest)
    rw [prependStream_append, decode_prepend]
    exact decodeMany_prepend xs rest

/-- Express the full round trip for a stream specified only by its encoded prefix. -/
theorem decode_prefix [Code A Nat] [RoundTrip A] (x : A) (s : Nat → Nat)
    (h : ∀ i (hi : i < (Code.encode (Value := Nat) x).length),
      s i = (Code.encode (Value := Nat) x)[i]) :
    Code.decode s = (x, fun i => s (i + (Code.encode (Value := Nat) x).length)) := by
  let rest : Nat → Nat := fun i => s (i + (Code.encode (Value := Nat) x).length)
  have e : prependStream (Code.encode x) rest = s := by
    funext i
    by_cases hi : i < (Code.encode (Value := Nat) x).length
    · simp [prependStream, hi, h i hi]
    · simp only [prependStream, dif_neg hi, rest, Nat.sub_add_cancel (Nat.le_of_not_gt hi)]
  calc
    Code.decode s = Code.decode (prependStream (Code.encode x) rest) := congrArg Code.decode e.symm
    _ = (x, rest) := decode_prepend x rest

instance (priority := low) decodes [Code A Nat] [RoundTrip A] : Decodes A where
  decode_prefix x s h := congrArg Prod.fst (RoundTrip.decode_prefix x s h)

end RoundTrip
end MachineKit.Framed
