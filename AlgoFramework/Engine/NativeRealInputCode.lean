import Formalgo.Core.Code.Real
import Mathlib.Tactic

/-! Exact input codes on real RAM tapes. The native indexed backend may
retain arbitrary original fields that do not participate in the arithmetic
expression. These prefix-decoding laws ensure that the retained input data
uniquely describes the original source. -/

namespace Engine.NativeReal
open Formalgo

def prepend (words : List ℝ) (tail : Nat → ℝ) : Nat → ℝ :=
  fun i => if h : i < words.length then words[i] else tail (i - words.length)

theorem prepend_append (xs ys : List ℝ) (tail : Nat → ℝ) :
    prepend (xs ++ ys) tail = prepend xs (prepend ys tail) := by
  funext i
  unfold prepend
  by_cases hx : i < xs.length
  · have h : i < (xs ++ ys).length := by simp; omega
    rw [dif_pos h, dif_pos hx, List.getElem_append_left hx]
  · by_cases hy : i - xs.length < ys.length
    · have h : i < (xs ++ ys).length := by simp; omega
      rw [dif_pos h, dif_neg hx, dif_pos hy, List.getElem_append_right (Nat.le_of_not_gt hx)]
    · have h : ¬ i < (xs ++ ys).length := by simp; omega
      rw [dif_neg h, dif_neg hx, dif_neg hy, List.length_append]
      congr 1
      omega

/-- Decoding must recover both the exact encoded value and the next stream. -/
class RoundTrip (A : Type) [Formalgo.Code A ℝ] : Prop where
  decode_prepend (x : A) (tail : Nat → ℝ) :
    Formalgo.Code.decode (prepend (Formalgo.Code.encode x) tail) = (x, tail)

namespace RoundTrip

variable {A B : Type}

instance real : RoundTrip ℝ where
  decode_prepend x tail := by
    change (prepend [x] tail 0, fun i => prepend [x] tail (i + 1)) = _
    apply Prod.ext
    · rfl
    · funext i
      simp [prepend]

instance nat : RoundTrip Nat where
  decode_prepend x tail := by
    change (⌊prepend [(x : ℝ)] tail 0⌋₊, fun i => prepend [(x : ℝ)] tail (i + 1)) = _
    apply Prod.ext
    · change ⌊(x : ℝ)⌋₊ = x
      simp
    · funext i
      simp [prepend]

instance prod [Formalgo.Code A ℝ] [Formalgo.Code B ℝ] [RoundTrip A] [RoundTrip B] :
    RoundTrip (A × B) where
  decode_prepend x tail := by
    rcases x with ⟨a, b⟩
    change Formalgo.Code.decode (prepend
      (Formalgo.Code.encode a ++ Formalgo.Code.encode b) tail) = _
    rw [prepend_append]
    dsimp only [Formalgo.Code.decode]
    rw [decode_prepend]
    dsimp only
    rw [decode_prepend]

theorem decodeMany_prepend [Formalgo.Code A ℝ] [RoundTrip A] (xs : List A) (tail : Nat → ℝ) :
    Formalgo.Code.decodeMany xs.length (prepend (xs.flatMap Formalgo.Code.encode) tail) =
      (xs, tail) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons, prepend_append]
    simp only [List.length_cons, Formalgo.Code.decodeMany, decode_prepend, ih]

instance list [Formalgo.Code A ℝ] [RoundTrip A] : RoundTrip (List A) where
  decode_prepend xs tail := by
    let stream := prepend (Formalgo.Code.encode xs.length ++ xs.flatMap Formalgo.Code.encode) tail
    change Formalgo.Code.decodeMany (Formalgo.Code.decode (α := Nat) stream).1
      (Formalgo.Code.decode (α := Nat) stream).2 = _
    unfold stream
    rw [prepend_append, decode_prepend]
    exact decodeMany_prepend xs tail

theorem injective [Formalgo.Code A ℝ] [RoundTrip A] :
    Function.Injective (Formalgo.Code.encode (α := A) (Value := ℝ)) := by
  intro x y h
  have hx := decode_prepend x (fun _ => 0)
  rw [h, decode_prepend] at hx
  exact (congrArg Prod.fst hx).symm

end RoundTrip
end Engine.NativeReal
