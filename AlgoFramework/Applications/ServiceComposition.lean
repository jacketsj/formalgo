import Engine.Basic

/-! Initializing two components and composing their history contracts.
The second specification sees a whole list. Its implementation keeps a scalar. -/
namespace ServiceComposition
open Engine

def previous := Component.function (id : Nat → Nat) (fun x old : Nat => (old, x))

def peak : Component Nat Nat Nat :=
  Component.simple id (fun x => (max x.1 x.2, max x.1 x.2))

def greatest (seed : Nat) (xs : List Nat) := xs.foldr (fun x old => max old x) seed

def maxima (seed : Nat) : Protocol Nat Nat (List Nat) :=
  .history (fun xs v => v = greatest seed xs)

theorem peak_ok : peak.Provides maxima (fun _ => 1) (fun _ _ => 1) :=
  Component.summarize id (fun x => (max x.1 x.2, max x.1 x.2)) greatest
    (answer := fun seed xs v => v = greatest seed xs)
    (fun _ => rfl) (fun _ _ _ => ⟨rfl, rfl⟩)

/-- At each request, report the maximum of the two seeds and the strictly
earlier requests. The observer never sees an intermediate reply. -/
theorem pipeline :
    (previous.pipe peak).batch.Solves
      (fun x => ((Protocol.function x.2.1 (fun i old => (old, i))).pipe
        (maxima x.2.2)).accepts x.1)
      (fun x => 2 + 6 * x.1.length + 2) :=
  ((Component.function_ok id (fun x old : Nat => (old, x))).pipe peak_ok).uniform

end ServiceComposition
