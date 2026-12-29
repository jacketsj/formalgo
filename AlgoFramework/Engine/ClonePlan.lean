import Engine.DuplicateRows
import MachineKit.Growth

/-!
# Structural copy plans for independently owned arrays

A scalar field is copied by one scalar action. Each list field has a
fresh array allocated and filled from the original indexed records.
Product plans compose the two independent copies and arrange their
resulting fields into two records. The source equality is plain
duplication, and the cost explicitly pays for every copied record.
The machine compiler still checks that a chosen row layout can be
implemented; the plan does not establish any mutable alias.
-/

namespace Engine

class ClonePlan (A : Type) where
  algorithm : Algorithm (fun x : A => (x,x))

namespace ClonePlan

def plan (A : Type) [h : ClonePlan A] : Algorithm (fun x : A => (x,x)) := h.algorithm

def work {A : Type} [ClonePlan A] (x : A) : Nat := (plan A).cost x

instance : ClonePlan Nat where
  algorithm := Algorithm.act fun x => (x,x)

instance : ClonePlan Unit where
  algorithm := Algorithm.act fun x => (x,x)

instance {A : Type} [Inhabited A] : ClonePlan (List A) where
  algorithm := Algorithm.duplicateRows A

instance {A B : Type} [ClonePlan A] [ClonePlan B] : ClonePlan (A × B) where
  algorithm :=
    (((plan A).first B).thenDo ((plan B).second (A × A))).map
      (fun y => ((y.1.1,y.2.1),(y.1.2,y.2.2)))

@[simp] theorem work_nat (x : Nat) : work x=1 := rfl

@[simp] theorem work_unit (x : Unit) : work x=1 := rfl

@[simp] theorem work_list {A : Type} [Inhabited A] (xs : List A) :
    work xs=7*xs.length+4 := Algorithm.duplicateRows_cost xs

@[simp] theorem work_prod {A B : Type} [ClonePlan A] [ClonePlan B] (x : A × B) :
    work x=work x.1+work x.2+1 := rfl

open MachineKit.Control Formalgo

instance : Growth (work (A := Nat)) := by
  change Growth (fun _ : Nat => 1)
  infer_instance

instance {A : Type} [Code A Nat] [Inhabited A] : Growth (work (A := List A)) := by
  have h : Growth (fun x : List A => 7*x.length+4) := inferInstance
  exact Growth.of_le (g := fun x : List A => 7*x.length+4) (fun x => (work_list x).le)

instance {A B : Type} [Code A Nat] [Code B Nat] [ClonePlan A] [ClonePlan B]
    [Growth (work (A := A))] [Growth (work (A := B))] : Growth (work (A := A × B)) := by
  letI := Growth.fst (B := B) (work (A := A))
  letI := Growth.snd (A := A) (work (A := B))
  change Growth (fun x : A × B => work x.1+work x.2+1)
  infer_instance

end ClonePlan
end Engine
