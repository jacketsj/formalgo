import Engine.SlicedRetry
import Engine.BitWordsEquiv
import Engine.Chance

/-!
# Sliced retries on independent bits

The indexed loop agrees pathwise with first-success retry on the
sequence of equal-width rows. A failure leaves the payload unspecified
and the verdict false, so it decodes to no result.
-/

namespace Engine.SlicedRetry

open Stochastic

variable {P A : Type}

def observe (y : A × Bool) := if y.2 = true then some y.1 else none

variable (f : P × List Nat → A × Bool)

def attempt (p : P) {n : Nat} (g : Fin n → Fin 2) := observe (f (p, BitWords.encode g))

def data (p : P) (k n : Nat) (g : Fin (k * n) → Fin 2) : Input P :=
  (p, k, n, BitWords.encode g)

theorem slice_eq (p : P) (k n : Nat) (g : Fin (k * n) → Fin 2) (i : Fin k) :
    slice (data p k n g) i.val = BitWords.encode (BitWords.group _ k n g i) := by
  apply List.ext_getElem
  · simp [slice, data, BitWords.encode]
  · intro j hj _
    have hj' : j < n := by simpa [slice, data] using hj
    let ij := finProdFinEquiv (i, (⟨j, hj'⟩ : Fin n))
    simp only [slice, List.getElem_map, List.getElem_range, BitWords.encode, List.getElem_ofFn]
    change (BitWords.encode g).getD ij.val 0 = (g ij).val
    simp [BitWords.encode, List.getD_eq_getElem?_getD]

theorem run_eq [Inhabited A] (p : P) (k n : Nat) (g : Fin (k * n) → Fin 2) :
    observe (run f (data p k n g)) =
      (Process.retry (attempt f p)).run (List.ofFn (BitWords.group _ k n g)) none := by
  let row (i : Nat) : Fin n → Fin 2 :=
    if h : i < k then BitWords.group _ k n g ⟨i, h⟩ else fun _ => 0
  have rows : List.ofFn (BitWords.group _ k n g) = (List.range k).map row := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      have h : i < k := by simpa using hi
      simp [row, h]
  have aux (is : List Nat) (hi : ∀ i ∈ is, i < k) (s : A × Bool) :
      observe (is.foldl (step f (data p k n g)) s) =
      (Process.retry (attempt f p)).run (is.map row) (observe s) := by
    induction is generalizing s with
    | nil => rfl
    | cons i is ih =>
      have h := hi i (by simp)
      rw [List.foldl_cons, ih (fun j hj => hi j (List.mem_cons_of_mem _ hj)), List.map_cons]
      rcases s with ⟨v, b⟩
      cases b
      · have ha : observe (step f (data p k n g) (v, false) i) = attempt f p (row i) := by
          simp only [step, Bool.false_eq_true, if_false, argument, row, dif_pos h,
            attempt, slice_eq p k n g ⟨i, h⟩]
          rfl
        rw [ha]
        rfl
      · simp [step, observe]
  rw [rows]
  exact aux (List.range k) (fun i h => List.mem_range.mp h) (default, false)

end Engine.SlicedRetry
