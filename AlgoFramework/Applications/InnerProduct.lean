import Mathlib.Algebra.Group.Nat.Defs

/-! The entire source is a mathematical definition and proof. Each term is a
pair of factors. The specification uses a sum and the recurrence keeps a total. -/
namespace InnerProduct

def term (p : Nat × Nat) := p.1 * p.2
def addTerm (s : Nat) (p : Nat × Nat) := s + term p
def value (xs : List (Nat × Nat)) := xs.foldl addTerm 0

theorem agrees (xs : List (Nat × Nat)) : value xs = (xs.map term).sum := by
  suffices ∀ s, xs.foldl addTerm s = s + (xs.map term).sum by
    simpa [value] using this 0
  induction xs with
  | nil => simp
  | cons a xs ih => intro s; simp [addTerm, ih, Nat.add_assoc]

end InnerProduct
