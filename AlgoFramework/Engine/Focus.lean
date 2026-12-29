import Mathlib.Data.List.Basic

/-! A lawful focus lets an abstract algorithm read and replace a component
of its state, independently of its representation. -/
namespace Engine

structure Focus (A B : Type) where
  get : A → B
  put : A → B → A
  get_put : ∀ x y, get (put x y) = y
  put_get : ∀ x, put x (get x) = x
  put_put : ∀ x y z, put (put x y) z = put x z

namespace Focus
attribute [simp] get_put put_get put_put
variable {A B C : Type}

def root (A : Type) : Focus A A where
  get := id
  put := fun _ y => y
  get_put _ _ := rfl
  put_get _ := rfl
  put_put _ _ _ := rfl

def zoom (p : Focus A B) (q : Focus B C) : Focus A C where
  get x := q.get (p.get x)
  put x z := p.put x (q.put (p.get x) z)
  get_put _ _ := by simp
  put_get _ := by simp
  put_put _ _ _ := by simp

def fst (p : Focus A (B × C)) : Focus A B where
  get x := (p.get x).1
  put x y := p.put x (y, (p.get x).2)
  get_put _ _ := by simp
  put_get x := p.put_get x
  put_put _ _ _ := by simp

def snd (p : Focus A (B × C)) : Focus A C where
  get x := (p.get x).2
  put x y := p.put x ((p.get x).1, y)
  get_put _ _ := by simp
  put_get x := p.put_get x
  put_put _ _ _ := by simp

/-- Replace a single list entry, with the usual total `List.set` semantics. -/
def set (p : Focus A (List Nat)) (index value : A → Nat) : A → A :=
  fun x => p.put x ((p.get x).set (index x) (value x))

/-- Read a single entry and carry the original state along with its value. -/
def read (p : Focus A (List Nat)) (index : A → Nat) : A → A × Nat :=
  fun x => (x, ((p.get x)[index x]?).getD 0)

end Focus
end Engine
