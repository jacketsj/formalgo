import Engine.AccessFacts
import Mathlib.Logic.Function.Basic

/-! A table of cursors into immutable linked lists. Each three-cell record
has a cursor and two mutable fields. The records share an immutable arena. -/
namespace Engine.Access.Linked

variable {n : ℕ}

def addr (v : Fin n) := 3*v.val+4

inductive Chain (a : Array ℕ) : ℕ → List (Fin n) → Prop
  | nil : Chain a 0 []
  | cons {e : ℕ} {v : Fin n} {vs : List (Fin n)} :
      3*n + 3 ≤ e → cell a e = addr v →
      Chain a (cell a (e-1)) vs → Chain a e (v::vs)

def Table (a : Array ℕ) (rest : Fin n → List (Fin n)) :=
  ∀ v, Chain a (cell a (addr v)) (rest v)

variable {a : Array ℕ} {rest : Fin n → List (Fin n)}

theorem Chain.frame {i j : ℕ} {xs : List (Fin n)}
    (h : Chain a j xs) (hi : i < 3*n+2) (x : ℕ) :
    Chain (a.setIfInBounds i x) j xs := by
  induction h with
  | nil => exact .nil
  | @cons e v vs he hv _ ih =>
    refine .cons he ?_ ?_
    · simpa [cell_write, show e ≠ i by omega] using hv
    · simpa [cell_write, show e-1 ≠ i by omega] using ih

theorem Table.empty (h : Table a rest) (u : Fin n) (hu : rest u = []) :
    cell a (addr u) = 0 := by
  have c := h u
  rw [hu] at c
  generalize cell a (addr u) = e at *
  cases c
  rfl

theorem Table.pop (h : Table a rest) (u v : Fin n) (vs : List (Fin n))
    (hu : rest u = v :: vs) (hs : 3*n+2 ≤ a.size) :
    let e := cell a (addr u)
    e ≠ 0 ∧ cell a e = addr v ∧
      Table (a.setIfInBounds (addr u) (cell a (e-1))) (Function.update rest u vs) := by
  have c := h u
  rw [hu] at c
  generalize he : cell a (addr u) = e at *
  cases c with
  | cons bound value tail =>
    have hi : addr u < 3*n+2 := by unfold addr; omega
    refine ⟨by omega, value, ?_⟩
    intro w
    by_cases hw : w = u
    · subst w
      rw [Function.update_self, cell_write, if_pos ⟨Nat.lt_of_lt_of_le hi hs, rfl⟩]
      exact tail.frame hi _
    · have ne : addr w ≠ addr u := by unfold addr; omega
      rw [Function.update_of_ne hw, cell_write, if_neg (fun h => ne h.2)]
      exact (h w).frame hi _

theorem Table.frame (h : Table a rest) {i : ℕ} (hi : i < 3*n+2)
    (hne : ∀ v : Fin n, addr v ≠ i) (x : ℕ) : Table (a.setIfInBounds i x) rest := by
  intro v
  rw [cell_write, if_neg (fun h => hne v h.2)]
  exact (h v).frame hi x

theorem Table.mark (h : Table a rest) (v : Fin n) (x : ℕ) :
    Table (a.setIfInBounds (addr v-1) x) rest :=
  h.frame (by unfold addr; omega) (by intro w; unfold addr; omega) x

theorem Table.link (h : Table a rest) (v : Fin n) (x : ℕ) :
    Table (a.setIfInBounds (addr v-1-1) x) rest :=
  h.frame (by unfold addr; omega) (by intro w; unfold addr; omega) x

theorem Table.header (h : Table a rest) (x : ℕ) :
    Table (a.setIfInBounds 1 x) rest :=
  h.frame (by omega) (by intro w; unfold addr; omega) x

end Engine.Access.Linked
