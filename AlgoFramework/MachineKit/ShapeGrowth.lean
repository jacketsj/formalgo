import MachineKit.Growth
import Engine.Fold

/-! Work in a later stage can depend on the sizes of intermediate
collections. Bound those sizes without evaluating or encoding the elements. -/
namespace MachineKit.Control.Growth
open Engine Formalgo
variable {A B C : Type} [Code A Nat]
    {xs ys : A → List B} {n : A → Nat}

instance mapped (f : A → B → C) [Growth fun x => (xs x).length] :
    Growth (fun x => ((xs x).map (f x)).length) :=
  of_le (g := fun x => (xs x).length) (by simp)

instance filtered (f : A → B → Bool) [Growth fun x => (xs x).length] :
    Growth (fun x => ((xs x).filter (f x)).length) :=
  of_le (g := fun x => (xs x).length) (fun _ => List.length_filter_le ..)

-- A suffix search can be priced by the position it returns. Expose
-- the recursive head also when Lean has already unfolded List.findIdx.
instance indexOfFirst (p : A → B → Bool)
    [Growth fun x => (xs x).length] :
    Growth (fun x => List.findIdx.go (p x) (xs x) 0) :=
  of_le (g := fun x => (xs x).length) (fun x => List.findIdx_le_length (p := p x) (xs := xs x))

instance reversed [Growth fun x => (xs x).length] :
    Growth (fun x => (xs x).reverse.length) :=
  of_le (g := fun x => (xs x).length) (by simp)

instance append [Growth fun x => (xs x).length] [Growth fun x => (ys x).length] :
    Growth (fun x => (xs x ++ ys x).length) :=
  of_le (g := fun x => (xs x).length + (ys x).length) (by simp)

instance take [Growth fun x => (xs x).length] :
    Growth (fun x => ((xs x).take (n x)).length) :=
  of_le (g := fun x => (xs x).length) (by simp)

instance drop [Growth fun x => (xs x).length] :
    Growth (fun x => ((xs x).drop (n x)).length) :=
  of_le (g := fun x => (xs x).length) (by simp)

instance range [Growth n] :
    Growth (fun x => (List.range (n x)).length) :=
  of_le (g := n) (by simp)

instance replicate (v : A → B) [Growth n] :
    Growth (fun x => (List.replicate (n x) (v x)).length) :=
  of_le (g := n) (by simp)

instance scanned {S : Type} (f : S → B → S × C) (init : A → S)
    [Growth fun x => (xs x).length] :
    Growth (fun x => (Kernel.scanResult f (xs x) (init x)).1.length) :=
  of_le (g := fun x => (xs x).length) (by simp [Kernel.scanResult_length])

end MachineKit.Control.Growth
