import MachineKit.FunctionPlans

/-! Two checks on the scope of known comparisons. The left and right
actions in the first tree contain unreachable traversals. A second tree
tests the same predicate after a write has made its truth value change. -/
namespace Bench.DecisionTree
open Engine

abbrev State := Nat × Nat

def dead := Kernel.act fun s : State => (List.range s.1).sum

def select : Kernel State Nat :=
  Kernel.branch (fun s => s.1 - s.2 = 0)
    (Kernel.branch (fun s => s.2 < s.1) dead (Kernel.act Prod.snd))
    (Kernel.branch (fun s => 0 < s.1 - s.2) (Kernel.act Prod.fst) dead)

theorem select_ok : select.Solves (fun s r => r = max s.1 s.2) (fun _ => 3) := by
  intro s
  by_cases h : s.1 ≤ s.2
  · exact ⟨s.2,3,Or.inl ⟨Nat.sub_eq_zero_of_le h,2,
      Or.inr ⟨not_lt.mpr h,1,⟨rfl,rfl⟩,rfl⟩,rfl⟩,(max_eq_right h).symm,le_rfl⟩
  · have pos : 0 < s.1 - s.2 := by omega
    exact ⟨s.1,3,Or.inr ⟨ne_of_gt pos,2,
      Or.inl ⟨pos,1,⟨rfl,rfl⟩,rfl⟩,rfl⟩,(max_eq_left (by omega)).symm,le_rfl⟩

build_all maximum from select_ok

def afterWrite : Kernel Nat Nat :=
  Kernel.branch (· = 0)
    ((Kernel.act (fun _ => 1)).thenDo
      (Kernel.branch (· = 0) (Kernel.act (fun _ => 0)) (Kernel.act (fun _ => 1))))
    (Kernel.act (fun _ => 1))

theorem afterWrite_ok : afterWrite.Solves (fun _ r => r = 1) (fun _ => 4) := by
  intro n
  by_cases h : n = 0
  · exact ⟨1,4,Or.inl ⟨h,3,⟨1,1,2,⟨rfl,rfl⟩,
      Or.inr ⟨by decide,1,⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl,le_rfl⟩
  · exact ⟨1,2,Or.inr ⟨h,1,⟨rfl,rfl⟩,rfl⟩,rfl,show 2 ≤ 4 by decide⟩

build_all changed from afterWrite_ok
end Bench.DecisionTree
