import Engine.BitWords
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Fixed-width loading is a bijection on bit tapes

Group contiguous slices and number each binary word by successively
appending digits. The zero-width case gives the unique zero word.
-/

namespace Engine.BitWords

def binary : (b : Nat) → (Fin b → Fin 2) ≃ Fin (2 ^ b)
  | 0 => Equiv.ofUnique (Fin 0 → Fin 2) (Fin 1)
  | b + 1 =>
    (Fin.snocEquiv (fun _ : Fin (b + 1) => Fin 2)).symm.trans
      ((Equiv.prodComm _ _).trans
        ((Equiv.prodCongr (binary b) (Equiv.refl _)).trans finProdFinEquiv))

-- Sketch: The stored prefix never reaches the cap. The final
-- addition is the product numbering of the prefix and new digit.
theorem word_eq (s : Slice) (b : Nat) (f : Fin b → Fin 2)
    (hc : 2 ^ b ≤ s.2.2) (h : ∀ j : Fin b, s.1.getD (j.val + s.2.1) 0 = (f j).val) :
    word s b = (binary b f).val := by
  induction b with
  | zero =>
    have hv := (binary 0 f).isLt
    simp only [pow_zero] at hv
    change (0 : Nat) = _
    omega
  | succ b ih =>
    let g : Fin b → Fin 2 := fun j => f j.castSucc
    have hg := ih g (le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)) hc)
      (fun j => h j.castSucc)
    have hb : word s (b + 1) = step s (word s b) b := by
      simp [word, List.range_succ, List.foldl_append]
    have hj := h (Fin.last b)
    have hv := (binary b g).isLt
    have ht := (f (Fin.last b)).isLt
    rw [hb, hg, step]
    change min s.2.2 (min 1 (s.1.getD ((Fin.last b).val + s.2.1) 0) +
      2 * (binary b g).val) = (f (Fin.last b)).val + 2 * (binary b g).val
    rw [hj]
    rw [pow_succ] at hc
    omega

def group (A : Type) (k b : Nat) : (Fin (k * b) → A) ≃ (Fin k → Fin b → A) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl A)).trans (Equiv.curry _ _ _)

def unpack (k b : Nat) : (Fin (k * b) → Fin 2) ≃ (Fin k → Fin (2 ^ b)) :=
  (group _ k b).trans (Equiv.arrowCongr (Equiv.refl _) (binary b))

def encode {n : Nat} (f : Fin n → Fin 2) := List.ofFn fun j => (f j).val

theorem build_encode (k b : Nat) (f : Fin (k * b) → Fin 2) :
    build (k, b, 2 ^ b, encode f) = List.ofFn (fun i => (unpack k b f i).val) := by
  unfold build
  apply List.ext_getElem
  · simp
  · intro i hi _
    have hi' : i < k := by simpa using hi
    let a : Fin k := ⟨i, hi'⟩
    rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    apply word_eq _ b (group _ k b f a) le_rfl
    intro j
    let ij := finProdFinEquiv (a, j)
    change (encode f).getD ij.val 0 = (f ij).val
    simp [encode, List.getD_eq_getElem?_getD]

end Engine.BitWords
