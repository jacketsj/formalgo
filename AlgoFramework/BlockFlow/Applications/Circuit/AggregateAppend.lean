import BlockFlow.Applications.Circuit.Basic

/-! # Concatenate shared circuit tables

A second topological sequence can be appended to the first by
shifting its predecessor indices once. The two tables remain
independent and both read the original load coordinates. This
operation traverses only the added sequence.
-/
namespace BlockFlow.Applications.Circuit

variable {J a b : ℕ}

namespace Gate

def shift (a : ℕ) (g : Gate J b) : Gate J (a+b) :=
  match g with
  | .input j => .input j
  | .constant c h => .constant c h
  | .add i j => .add (Fin.natAdd a i) (Fin.natAdd a j)
  | .mul i j => .mul (Fin.natAdd a i) (Fin.natAdd a j)
  | .div i j => .div (Fin.natAdd a i) (Fin.natAdd a j)

-- Sketch: Every predecessor read addresses the added table at
-- its shifted index, while input and constant gates are unchanged.
theorem shift_eval (g : Gate J b) (x : Fin J → ℝ)
    (u : Vector ℝ (a+b)) (v : Vector ℝ b)
    (h : ∀ i : Fin b, u[(Fin.natAdd a i).val] = v[i.val]) :
    (g.shift a).eval x u = g.eval x v := by
  have h' (i : Fin b) : u[a+i.val] = v[i.val] := h i
  cases g <;> simp [shift,eval,h']

theorem shift_defined (g : Gate J b) (u : Vector ℝ (a+b)) (v : Vector ℝ b)
    (h : ∀ i : Fin b, u[(Fin.natAdd a i).val] = v[i.val]) :
    (g.shift a).Defined u ↔ g.Defined v := by
  have h' (i : Fin b) : u[a+i.val] = v[i.val] := h i
  cases g <;> simp [shift,Defined,h']

end Gate

namespace DAG

/-- Concatenate a retained prefix with one independent DAG. -/
def append (d : DAG J a) : {b : ℕ} → DAG J b → DAG J (a+b)
  | _, .empty => d
  | _, .snoc e g => (d.append e).snoc (g.shift a)

-- Sketch: The appended gates write fresh positions, so all
-- previously evaluated entries remain unchanged.
theorem append_prefix (d : DAG J a) (e : DAG J b) (x : Fin J → ℝ) (i : Fin a) :
    ((d.append e).values x)[(Fin.castAdd b i).val] = (d.values x)[i.val] := by
  induction e with
  | empty => rfl
  | @snoc b e g ih =>
    change (((d.append e).snoc (g.shift a)).values x)[i.val] = _
    exact (values_prior _ _ _ (Fin.castAdd b i)).trans ih

-- Sketch: Old positions in the new suffix are inherited by
-- induction. Its last gate has exactly the independent suffix's
-- operands, by the shifted-read property.
theorem append_suffix (d : DAG J a) (e : DAG J b) (x : Fin J → ℝ) (i : Fin b) :
    ((d.append e).values x)[(Fin.natAdd a i).val] = (e.values x)[i.val] := by
  induction e with
  | empty => exact Fin.elim0 i
  | @snoc b e g ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change (((d.append e).snoc (g.shift a)).values x)[a+b] = ((e.snoc g).values x)[b]
      rw [values_last]
      change (g.shift a).eval x ((d.append e).values x) = ((e.snoc g).values x)[b]
      rw [values_last]
      exact Gate.shift_eval g x _ _ ih
    · change (((d.append e).snoc (g.shift a)).values x)[(Fin.natAdd a j).val] =
        ((e.snoc g).values x)[j.val]
      exact (values_prior _ _ _ (Fin.natAdd a j)).trans
        ((ih j).trans (values_prior e g x j).symm)

-- Sketch: The appended divisor is nonzero exactly when the
-- original suffix divisor is nonzero. Keep the whole prefix's
-- safety condition, including unused vertices.
theorem append_defined (d : DAG J a) (e : DAG J b) (x : Fin J → ℝ) :
    (d.append e).Defined x ↔ d.Defined x ∧ e.Defined x := by
  induction e with
  | empty => simp [append,Defined]
  | @snoc b e g ih =>
    change (d.append e).Defined x ∧ (g.shift a).Defined ((d.append e).values x) ↔
      d.Defined x ∧ (e.Defined x ∧ g.Defined (e.values x))
    rw [ih,Gate.shift_defined g _ _ (append_suffix d e x)]
    exact and_assoc

end DAG
end BlockFlow.Applications.Circuit
