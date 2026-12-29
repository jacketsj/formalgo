import Engine.Contract

/-! A caller using two dependent evaluations. No ring laws are needed. -/
namespace PortableMethod
open Engine
variable {V : Type} [Mul V] [Add V]

abbrev Product (q : V × V) := {z : V // z = q.1 * q.2}

def eval (x : V × V) : Method (Product (V := V)) V := do
  let a ← Method.ask x
  let b ← Method.ask (a.val + x.1, x.2)
  return b.val + x.1

theorem correct : Method.Solves (eval (V := V))
    (fun x y => y = (x.1 * x.2 + x.1) * x.2 + x.1) := by
  intro x
  simp only [eval, Method.ensures_bind, Method.ensures_ask, Method.ensures_pure]
  intro a b
  rw [b.property]
  simp only [a.property]

end PortableMethod
