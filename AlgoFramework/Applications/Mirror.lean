import Engine.Steps
open Engine

namespace Mirror

inductive Tree (α : Type) where
  | leaf : α → Tree α
  | branch : Tree α → Tree α → Tree α

def mirror {α : Type} : Tree α → Tree α
  | .leaf x => .leaf x
  | .branch l r => .branch (mirror r) (mirror l)

def leaves {α : Type} : Tree α → List α
  | .leaf x => [x]
  | .branch l r => leaves l ++ leaves r

theorem mirror_involution {α : Type} (t : Tree α) : mirror (mirror t) = t := by
  prove_steps [mirror]

theorem leaves_mirror {α : Type} (t : Tree α) : leaves (mirror t) = (leaves t).reverse := by
  prove_steps [mirror, leaves]

end Mirror
