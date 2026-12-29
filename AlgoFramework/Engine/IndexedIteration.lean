import Engine.Algorithm
import Mathlib.Logic.Function.Iterate

/-! A dependent mathematical state may be iterated through a uniform
encoded state while retaining the original parameter. -/

namespace Engine.Algorithm

/-- Transfer a certified iteration plan to its dependent mathematical
function using local agreement of initialization, update and observation. -/
def viaIndexedIteration {X U Y : Type} {S : X → Type}
    (encode : ∀ x, S x → U) (init : ∀ x, S x) (step : ∀ x, S x → S x)
    (ticks : X → Nat) (finish : ∀ x, S x → Y)
    (start : X → U) (move : X → U → U) (read : X → U → Y)
    (first : ∀ x, encode x (init x) = start x)
    (next : ∀ x s, encode x (step x s) = move x (encode x s))
    (last : ∀ x s, finish x s = read x (encode x s))
    (plan : Algorithm (fun x =>
      let z := (fun p : X × U => (p.1, move p.1 p.2))^[ticks x] (x, start x)
      read z.1 z.2)) : Algorithm (fun x => finish x ((step x)^[ticks x] (init x))) :=
  plan.congr (fun x => by
    have repeated (n : Nat) :
        (fun p : X × U => (p.1, move p.1 p.2))^[n] (x, start x) =
          (x, encode x ((step x)^[n] (init x))) := by
      induction n with
      | zero => simp [first x]
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, next]
    dsimp only
    rw [repeated (ticks x), last])

/-- A consumer can name the final state through other definitions. It
need only agree with the proposed observation at the actual endpoint.
The representation and update laws remain uniform over all states. -/
def viaIndexedResult {X U Y : Type} {S : X → Type}
    (encode : ∀ x, S x → U) (init : ∀ x, S x) (step : ∀ x, S x → S x)
    (ticks : X → Nat) (result : X → Y)
    (start : X → U) (move : X → U → U) (read : X → U → Y)
    (first : ∀ x, encode x (init x) = start x)
    (next : ∀ x s, encode x (step x s) = move x (encode x s))
    (last : ∀ x, result x = read x (encode x ((step x)^[ticks x] (init x))))
    (plan : Algorithm (fun x =>
      let z := (fun p : X × U => (p.1, move p.1 p.2))^[ticks x] (x, start x)
      read z.1 z.2)) : Algorithm result :=
  (viaIndexedIteration encode init step ticks (fun x s => read x (encode x s))
    start move read first next (fun _ _ => rfl) plan).congr fun x => (last x).symm

end Engine.Algorithm
