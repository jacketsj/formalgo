import Engine.MethodIteration
import Mathlib.Data.Nat.GCD.Basic

/-! A descent proof that does not choose how to reduce a pair. -/
namespace OpenArithmetic
open Engine
abbrev Pair := Nat × Nat
def rank (s : Pair) := s.1 + 2 * s.2
def value (s : Pair) := Nat.gcd s.1 s.2
abbrev Reply (s : Pair) := {t : Pair // s.2 ≠ 0 → rank t < rank s ∧ value t = value s}

def algorithm : OpenIteration Reply Pair Nat where
  test := Prod.snd
  next s := do
    let t ← Method.ask s
    return t.val
  result := Prod.fst

theorem move {s t} (h : algorithm.model.step s t) : rank t < rank s ∧ value t = value s := by
  obtain ⟨more,step⟩ := h
  simp only [algorithm,Method.returns_bind,Method.returns_pure] at step
  obtain ⟨r,_,rfl⟩ := step
  exact r.property more

theorem sound : algorithm.model.Correct (fun s y => y = value s) := by
  apply algorithm.model.byPreservation
  · rintro ⟨a,b⟩ _ ⟨stop,rfl⟩
    change b = 0 at stop
    simp [algorithm,value,stop]
  · exact fun _ _ h _ e => e.trans (move h).2

theorem duration : algorithm.model.Duration rank :=
  algorithm.model.byRank rank fun _ _ h => (move h).1

theorem correct : algorithm.Solves (fun s y => y = value s) rank := ⟨sound,duration⟩

end OpenArithmetic
