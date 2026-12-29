import Engine.Library.StoredSeed

/-! A list node has a payload and one link to the tail. The payload
can itself contain a persistent reference. This lets lists of lists
share exactly the same backing store as lists of plain values. -/
namespace Engine.Stored
open BinaryStore

/-- Encode a value in the label and the first child of a row. The
second child is available to the container. -/
structure Head {α V X : Type} (v : Stored α V X) where
  label : V → α
  child : V → BinaryTree α
  put : X → α × Nat
  get : α × Nat → X
  save : ∀ {rows x a}, v.rep rows x a →
    (put x).1 = label a ∧ Rep rows (put x).2 (child a)
  load : ∀ {rows p a}, Rep rows p (child a) → v.rep rows (get (label a, p)) a

variable {α A B V X Y Z : Type} {v : Stored α V X}

namespace Head

def value (α : Type) : Head (plain α α) where
  label := id
  child _ := .nil
  put x := (x, 0)
  get := Prod.fst
  save h := ⟨h, Rep.empty _⟩
  load _ := rfl

/-- Reuse an existing tree representation without copying its nodes. -/
def pointer [Inhabited α] {v : Stored α V Nat} (encode : V → BinaryTree α)
    (law : ∀ rows p a, v.rep rows p a ↔ Rep rows p (encode a)) : Head v where
  label _ := default
  child := encode
  put x := (default, x)
  get := Prod.snd
  save h := ⟨rfl, (law _ _ _).mp h⟩
  load h := (law _ _ _).mpr h

def subtree (α : Type) [Inhabited α] : Head (tree α) :=
  pointer id (fun _ _ _ => Iff.rfl)

def encode (h : Head v) : List V → BinaryTree α
  | [] => .nil
  | a :: xs => .node (h.label a) (h.child a) (h.encode xs)

end Head

def spine (h : Head v) : Stored α (List V) Nat where
  rep rows p xs := Rep rows p (h.encode xs)
  extend h rest := Rep.extend h rest

def Head.nested [Inhabited α] (h : Head v) : Head (spine h) :=
  pointer h.encode (fun _ _ _ => Iff.rfl)

def Seed.nil (h : Head v) : Seed (spine h) [] := ⟨0, Rep.empty []⟩

def Read.empty (s : Stored α A Y) (h : Head v) : Read s (spine h) (fun _ => []) where
  run _ _ := 0
  ok _ _ := Rep.empty _

/-- Prepend with one persistent allocation and preserve any existing roots. -/
def Write.cons (h : Head v) : Write (v.prod (spine h)) (spine h)
    (fun z => z.1 :: z.2) where
  run rows z := BinaryStore.node rows (h.put z.1).1 (h.put z.1).2 z.2
  ok := by
    rintro rows ⟨x, p⟩ ⟨a, xs⟩ wf ⟨hx, hp⟩
    obtain ⟨eq, below⟩ := h.save hx
    have good := node_ok wf (h.put x).1 below (show Rep rows p (h.encode xs) from hp)
    refine ⟨good.1, ⟨[_], rfl⟩, ?_⟩
    change Rep _ _ (.node (h.label a) (h.child a) (h.encode xs))
    exact eq ▸ good.2

end Engine.Stored
