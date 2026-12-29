import Engine.MethodBudget
import BlockFlow.Gen.DyadicTape

/-!
# Deterministic replay for binary methods

The unit-priced height is finite because every node has two
children. A sharper external bound can be substituted directly
without changing the replay function or its law.
-/

namespace BlockFlow.Gen.BinaryReplay

open Engine Engine.Independent

abbrev Ret (_ : Unit) := Fin 2

variable {A : Type}

/-- Read in order and pad by zero on malformed short inputs. -/
def play : Method Ret A → List (Fin 2) → A
  | .done x, _ => x
  | .call _ k, xs => play (k (xs.headD 0)) xs.tail

-- Sketch: Every digit, including padding, selects a legal branch.
theorem sound {m : Method Ret A} {P : A → Prop} (h : m.Ensures P)
    (xs : List (Fin 2)) : P (play m xs) := by
  induction m generalizing xs with
  | done => exact h
  | call q k ih => exact ih (xs.headD 0) (h _) xs.tail

-- Sketch: Bound each of the two subtrees by their maximum,
-- then pay for the digit at the current node.
theorem bounded (m : Method Ret A) : ∃ n, m.Within (fun _ => 1) n := by
  induction m with
  | done => exact ⟨0, le_rfl⟩
  | call q k ih =>
    obtain ⟨s, hs⟩ := ih 0
    obtain ⟨t, ht⟩ := ih 1
    refine ⟨1 + max s t, ?_⟩
    intro i
    change Fin 2 at i
    fin_cases i
    · exact Method.Accounts.weaken hs (fun _ _ h => Nat.add_le_add_left (h.trans (le_max_left _ _)) _)
    · exact Method.Accounts.weaken ht (fun _ _ h => Nat.add_le_add_left (h.trans (le_max_right _ _)) _)

-- Sketch: On a live node the budget is positive. Split the uniform
-- tape at its head and use the remaining allowance for the chosen child.
theorem law {m : Method Ret A} {n : ℕ} (h : m.Within (fun _ => 1) n) :
    (tapePMF (Law.uniform (Fin 2)) n).map (play m) =
      m.interpret (fun _ => PMF.uniformOfFintype (Fin 2)) := by
  induction m generalizing n with
  | done a => exact PMF.map_const _ a
  | call q k ih =>
    cases n with
    | zero =>
      obtain ⟨_, t, ht⟩ := Method.Accounts.exists_result
        (R := Ret) (fun _ => ⟨0⟩) (h 0)
      exact False.elim (by change 1 + t ≤ 0 at ht; omega)
    | succ n =>
      rw [tapePMF, ← uniform_lawPMF, PMF.map_bind, Method.interpret]
      congr 1
      funext x
      rw [PMF.map_comp]
      have hk : (k x).Within (fun _ => 1) n :=
        Method.Accounts.weaken (h x) (fun _ t ht => by
          change 1 + t ≤ n + 1 at ht
          omega)
      exact ih x hk

end BlockFlow.Gen.BinaryReplay
