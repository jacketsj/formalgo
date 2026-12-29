import Engine.Algorithm
import Engine.Domain
import Mathlib.Logic.Function.Iterate

/-! An iteration is insensitive to its private representation whenever
one step preserves the observation. Only the initial encoding needs to
be in the image. No condition is imposed on unused codes. -/
namespace Engine.Domain
variable {X S U Y : Type} (d : Domain S U)

/-- Derive a representation of one step by translating its input and output. -/
def conjugate (step : S → S) (u : U) : U := d.encode (step (d.decode u))

theorem conjugate_iterate (step : S → S) (n : Nat) (s : S) :
    (d.conjugate step)^[n] (d.encode s) = d.encode (step^[n] s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, conjugate, d.left]

def iteratePlan (step : X → S → S) (seed : X → S) (count : X → Nat) (use : X → S → Y)
    (inner : Algorithm (fun x => use x (d.decode
      ((d.conjugate (step x))^[count x] (d.encode (seed x)))))) :
    Algorithm (fun x => use x ((step x)^[count x] (seed x))) :=
  inner.congr (fun x => by rw [conjugate_iterate, d.left])

/-- A plan may use any representation that commutes with the initial
value, one step, and the final observation. These equations are checked
on the image, so unused representation values are unconstrained. -/
def iterateEncoded {X S U Y : Type} (d : Domain S U)
    (step : X → S → S) (seed : X → S) (count : X → Nat) (finish : X → S → Y)
    (start : X → U) (move : X × U → U) (read : X × U → Y)
    (first : ∀ x, start x = d.encode (seed x))
    (next : ∀ p : X × S, move (p.1,d.encode p.2) = d.encode (step p.1 p.2))
    (last : ∀ p : X × S, read (p.1,d.encode p.2) = finish p.1 p.2)
    (inner : Algorithm (fun x => read (x,(fun u => move (x,u))^[count x] (start x)))) :
    Algorithm (fun x => finish x ((step x)^[count x] (seed x))) :=
  inner.congr (fun x => by
    have comm : Function.Semiconj d.encode (step x) (fun u => move (x,u)) :=
      fun s => (next (x,s)).symm
    rw [first, ← comm.iterate_right (count x) (seed x)]
    exact last (x,_))

end Engine.Domain
