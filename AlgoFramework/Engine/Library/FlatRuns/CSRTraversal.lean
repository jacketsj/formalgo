import Engine.Library.FlatRuns.CSRCorrect
import Mathlib.Data.List.OfFn

/-! Convert a dependent finite row enumeration to its consecutive
labeled occurrence stream, and expand a two-slot indexed pass. -/

namespace Engine.Library.FlatRuns.CSR

theorem encodeRows_ofFn {n : Nat} (B s : Nat) (r : Fin n → List Nat) :
    encodeRows B s (List.ofFn r) =
      (List.ofFn (fun i : Fin n => (r i).map (fun a => (s+i.val)*B+a))).flatten := by
  induction n generalizing s with
  | zero => simp [encodeRows]
  | succ n ih =>
    rw [List.ofFn_succ,encodeRows,ih (s+1),List.ofFn_succ,List.flatten_cons]
    simp only [Fin.val_zero,Nat.add_zero]
    congr 1
    congr 1
    apply congrArg List.ofFn
    funext i
    simp [Nat.add_assoc,Nat.add_comm 1]

theorem two_slots {A : Type} (n : Nat) (f : Nat → A) :
    (List.range (2*n)).map f =
      (List.range n).flatMap (fun i => [f (2*i),f (2*i+1)]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,List.range_succ,List.range_succ,
      List.map_append,List.map_append,ih,List.range_succ,List.flatMap_append]
    simp [List.append_assoc]

end Engine.Library.FlatRuns.CSR
