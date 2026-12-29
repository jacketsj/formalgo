import Applications.Portfolio
import Engine.WorkBound

/-! The mathematical proof and its resource projections are separate files. -/
namespace Portfolio
open Engine
variable {A B K : Type} [Fintype B] [Fintype K]
    [DecidableEq A] [DecidableEq B] [DecidableEq K]
    [Dictionary.Storage A] [Dictionary.Storage B] [Dictionary.Storage K]
    (systems : A → Pipeline.System K) (limit : Nat) (members : B → List K)
    (deadline : B → Nat) (rows : Enumeration A) (cols : Enumeration B)

def sampled (xs : List A) (s : Finset B) :=
  (table systems limit members deadline rows cols).sample xs s

def chosen (n : Nat) (s : Finset B) :=
  (table systems limit members deadline rows cols).greedy rows n s

derive_work buildWork for table
derive_work sampleWork for sampled table
derive_work greedyWork for chosen table

end Portfolio
