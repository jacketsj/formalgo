import Engine.Realization
import Mathlib.Data.Nat.Basic

namespace DirectedPaths
open Engine

variable {n : Nat}
abbrev Graph (n : Nat) := Fin n → List (Fin n × Nat)

inductive Walk (g : Graph n) (source : Fin n) : Fin n → Nat → Prop
  | start : Walk g source source 0
  | step {u v d w} : Walk g source u d → (v,w) ∈ g u → Walk g source v (d+w)

def routing (g : Graph n) (source : Fin n) : Routing (Fin n) Nat (Fin n × Nat) where
  seeds := [(source, 0)]
  rules := g
  fire := fun d e => (e.1, d + e.2)

theorem realizes (g : Graph n) (source : Fin n) :
    (routing g source).Realizes id (Walk g source) := by
  apply Routing.Realizes.of_induction
  · intro a b e h
    exact ⟨rfl, Nat.add_le_add_right h _⟩
  · intro v e
    exact Nat.le_add_right _ _
  · intro k v h
    simp [routing] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .start
  · intro k v e h he
    exact Walk.step h he
  · intro P seed step k v h
    induction h with
    | start => exact seed (by simp [routing])
    | step h he ih => exact step ih he

end DirectedPaths
