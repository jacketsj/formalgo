import Engine.CallRange
import Engine.Captured
import Engine.Into

/-! A read-only calculation returns both its argument and its answer.
A reduction can therefore depend on a second reduction over the same
data without making an extra copy of that data. -/
namespace Engine.Algorithm

variable {X S : Type}

/-- Evaluate a range fold while retaining the entire input for later
uses. Its own step is allowed to make read-only calls over that input. -/
def observeRange (len : X → Nat) (step : X → S → Nat → S) (seed : X → S)
    (inner : Algorithm (fun z : X × S × Nat => (z, step z.1 z.2.1 z.2.2))) :
    Algorithm (fun x => (x, (List.range (len x)).foldl (step x) (seed x))) :=
  let advance := (inner.prepare (fun z : Nat × (X × S) × Nat =>
      (z.2.1.1, z.2.1.2, z.2.2))).map fun r => (r.1.1, r.2)
  let loop := rangeCalls id (fun _ (z : X × S) i => (z.1, step z.1 z.2 i)) advance
  ((loop.prepare (fun x => (len x, x, seed x))).map Prod.snd).congr fun x =>
    Kernel.foldl_captured step (List.range (len x)) x (seed x)

/-- A constant-work step can update the accumulator directly while
retaining the rest of the input. -/
def observeRangeAction (len : X → Nat) (step : X → S → Nat → S) (seed : X → S) :
    Algorithm (fun x => (x, (List.range (len x)).foldl (step x) (seed x))) :=
  ((Algorithm.rangeFold (fun x : X × S => fun i => (x.1, step x.1 x.2 i))).prepare
    (fun x => (len x, x, seed x))).congr fun x =>
      Kernel.foldl_captured step (List.range (len x)) x (seed x)

end Engine.Algorithm
