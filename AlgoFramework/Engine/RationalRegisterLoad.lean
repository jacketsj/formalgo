import Engine.RationalRegistersWord
import MachineKit.RowChanges

/-! Refill a previously allocated register bank from a retained input
view. The number of writes is fixed by the local circuit, and each
uses the ordinary indexed replacement. No new register array is
allocated at a row boundary. -/

namespace Engine.RationalWords.Registers
open MachineKit.Control

variable {A : Type} (n : Nat) (field : A → Nat → Words)

def load (x : A × List Words) : A × List Words :=
  (x.1,(List.range n).foldl (fun s i => s.set i (field x.1 i)) x.2)

def loadPlan : Algorithm (load n field) where
  kernel := Kernel.forRange (fun _ => n) (fun x i => (x.1,x.2.set i (field x.1 i)))
  cost _ := 2*n+3
  correct x := by
    let I (i : Nat) (s : A × List Words) : Prop :=
      s.1 = x.1 ∧ s.2 = (List.range i).foldl (fun s i => s.set i (field x.1 i)) x.2
    have h := Kernel.meets_forRange (fun _ => n)
      (fun s : A × List Words => fun i => (s.1,s.2.set i (field s.1 i))) I
      (x := x) (by exact ⟨rfl,rfl⟩) (by
        intro i s hs _ _
        refine ⟨rfl,hs.1,?_⟩
        simp [hs.1,hs.2,List.range_succ,List.foldl_append])
    exact h.weaken (fun y hy => Prod.ext hy.1 hy.2) le_rfl

theorem load_length (x : A × List Words) : (load n field x).2.length = x.2.length := by
  unfold load
  have aux (is : List Nat) (s : List Words) :
      (is.foldl (fun s i => s.set i (field x.1 i)) s).length = s.length := by
    induction is generalizing s with
    | nil => rfl
    | cons i is ih => simp [ih]
  exact aux _ _

/-- With an exactly sized bank, the loaded values are independent of
all previous register contents. -/
theorem load_eq (x : A × List Words) (h : x.2.length = n) :
    load n field x = (x.1,(List.range n).map (field x.1)) := by
  have aux (i : Nat) (hi : i ≤ x.2.length) :
      (List.range i).foldl (fun s j => s.set j (field x.1 j)) x.2 =
        (List.range i).map (field x.1) ++ x.2.drop i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
        ih (by omega),List.set_append_right _ _ (by simp)]
      simp only [List.length_map,List.length_range,Nat.sub_self,List.map_append,List.map_cons,List.map_nil]
      rw [List.drop_eq_getElem_cons (by omega : i < x.2.length)]
      simp [List.set,List.append_assoc]
  unfold load
  rw [aux _ (by omega)]
  simp [← h]

/-- Filling existing rows preserves packed payload length, so a caller
can maintain a single live-size bound across any number of loads. -/
theorem load_size {M : Nat} (x : A × List Words) (h : SizeOK M x.2)
    (hf : ∀ i, SizeOK M (field x.1 i)) : SizeOK M (load n field x).2 := by
  have aux (is : List Nat) (s : List Words) (hs : SizeOK M s) :
      SizeOK M (is.foldl (fun s i => s.set i (field x.1 i)) s) := by
    induction is generalizing s with
    | nil => exact hs
    | cons i is ih => exact ih _ (SizeOK.rowSet hs (hf i))
  exact aux _ _ h

end Engine.RationalWords.Registers
