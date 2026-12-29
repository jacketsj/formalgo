import Engine.Tabulate
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! A fresh, charged copy for layouts whose consumer takes ownership. -/

namespace Engine.Algorithm

variable {A : Type} [Inhabited A]

def duplicateRows (A : Type) [Inhabited A] :
    Algorithm (fun xs : List A => (xs, xs)) :=
  (appendEntries List.length (fun xs i => xs.getD i default)
    (act (fun z : List A × Nat => z.1.getD z.2 default))).congr (by
      intro xs
      refine Prod.ext rfl ?_
      dsimp only
      apply List.ext_getElem
      · simp
      · intro i _ hj
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj])

theorem duplicateRows_cost (xs : List A) :
    (duplicateRows A).cost xs = 7 * xs.length + 4 := by
  change xs.length + 1 + (((List.range xs.length).map (fun _ => (6 : Nat))).sum + 3) = _
  rw [List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul]
  change xs.length + 1 + (xs.length * 6 + 3) = _
  omega

end Engine.Algorithm
