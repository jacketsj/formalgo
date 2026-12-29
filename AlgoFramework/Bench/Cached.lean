import Bench.Weights

namespace Cached

open Weights
open scoped BigOperators

variable {m n : ℕ}

structure Schedule (m n : ℕ) where
  weights : Vector ℚ (m + 1)
  loads : Vector ℚ (m + 1)
  counts : Vector ℚ (n + 1)

def initial : Schedule m n :=
  ⟨Vector.ofFn (fun _ => 1), Vector.ofFn (fun _ => 0), Vector.ofFn (fun _ => 0)⟩

def advance (A : Fin (m + 1) → Fin (n + 1) → ℚ) (η : ℚ)
    (state : Schedule m n) : Schedule m n :=
  let scores := Vector.ofFn (rationalScore A (fun i => state.weights[i]))
  let chosen := bestColumn (fun j => scores[j]) 0 (List.finRange (n + 1))
  ⟨Vector.ofFn (fun i => state.weights[i] * (1 + η * A i chosen)),
   Vector.ofFn (fun i => state.loads[i] + A i chosen),
   Vector.ofFn (fun j => state.counts[j] + if chosen = j then 1 else 0)⟩

def run (A : Fin (m + 1) → Fin (n + 1) → ℚ) (η : ℚ) : ℕ → Schedule m n
  | 0 => initial
  | t + 1 => advance A η (run A η t)

theorem run_spec (A : Fin (m + 1) → Fin (n + 1) → ℚ) (η : ℚ) (T : ℕ) :
    (∀ i : Fin (m + 1), (run A η T).weights[i] = rationalWeight A η T i) ∧
    (∀ i : Fin (m + 1), (run A η T).loads[i] = rationalLoad A η T i) ∧
    (∀ j : Fin (n + 1), (run A η T).counts[j] =
      ∑ t ∈ Finset.range T, if rationalPick A η t = j then (1 : ℚ) else 0) := by
  induction T with
  | zero => simp [run, initial, rationalWeight, rationalLoad]
  | succ T ih =>
    obtain ⟨weights, loads, counts⟩ := ih
    have hs : (fun j : Fin (n + 1) =>
        (Vector.ofFn (rationalScore A (fun i => (run A η T).weights[i])))[j]) =
        rationalScore A (rationalWeight A η T) := by
      funext j
      simp [rationalScore, weights]
    have hp : bestColumn
        (fun j : Fin (n + 1) =>
          (Vector.ofFn (rationalScore A (fun i => (run A η T).weights[i])))[j])
        0 (List.finRange (n + 1)) = rationalPick A η T := by
      rw [hs]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [run, advance, hp]
      simp [weights, rationalWeight, rationalPick]
    · intro i
      rw [run, advance, hp]
      simp [loads, rationalLoad, Finset.sum_range_succ]
    · intro j
      rw [run, advance, hp]
      simp only [Fin.getElem_fin, Vector.getElem_ofFn, counts, Finset.sum_range_succ]

/-- Materialize the schedule and normalize its column counts once. -/
def packingVector (A : Fin (m + 1) → Fin (n + 1) → ℚ) (η : ℚ) (T : ℕ) :
    Vector ℚ (n + 1) :=
  let state := run A η T
  let f := fun i : Fin (m + 1) => state.loads[i]
  let denom := max 1 (f (bestColumn (fun i => -f i) 0 (List.finRange (m + 1))))
  Vector.ofFn (fun j => state.counts[j] / denom)

theorem packingVector_spec (A : Fin (m + 1) → Fin (n + 1) → ℚ) (η : ℚ) (T : ℕ)
    (j : Fin (n + 1)) :
    (packingVector A η T)[j] = rationalPacking A η T j := by
  obtain ⟨_, loads, counts⟩ := run_spec A η T
  simp [packingVector, rationalPacking, denominator, loads, counts]

#guard (packingVector (m := 1) (n := 1) (fun i j => if i = j then 1 else 0)
  (1 / 2) 128).toList == [1, 1]

end Cached
