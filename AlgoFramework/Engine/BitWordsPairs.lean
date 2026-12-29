import Engine.BitWordsEquiv
import Engine.FixedGridFlatTrial

/-!
# Packing independent fixed-width pairs

Consecutive machine words are precisely the adjacent pair layout
of the finite loop, including when the requested width is zero.
-/

namespace Engine.BitWords

open Engine.FixedGrid.Storage

def pairs (A : Type) (k : Nat) : (Fin (k * 2) → A) ≃ (Fin k → A × A) :=
  (group A k 2).trans (Equiv.arrowCongr (Equiv.refl _) (finTwoArrowEquiv A))

def draws (k b : Nat) :
    (Fin (k * 2 * b) → Fin 2) ≃ (Fin k → Fin (2 ^ b) × Fin (2 ^ b)) :=
  (unpack (k * 2) b).trans (pairs _ k)

theorem pair_layout {k D : Nat} (w : Fin (k * 2) → Fin D) :
    List.ofFn (fun i => (w i).val) =
      packDraws ((List.ofFn (pairs (Fin D) k w)).map fun z => (z.1.val, z.2.val)) := by
  rw [List.ofFn_mul, packDraws, List.flatMap_def, List.map_map, List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  dsimp only [pairs, group, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.symm_symm,
    Equiv.refl_apply, Function.comp_apply, finTwoArrowEquiv, Equiv.curry]
  simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

theorem build_draws (k b : Nat) (f : Fin (k * 2 * b) → Fin 2) :
    build (k * 2, b, 2 ^ b, encode f) =
      packDraws ((List.ofFn (draws k b f)).map fun z => (z.1.val, z.2.val)) := by
  rw [build_encode]
  exact pair_layout (unpack (k * 2) b f)

end Engine.BitWords
