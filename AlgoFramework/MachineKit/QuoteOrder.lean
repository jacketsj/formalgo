import Engine.TripleDomain
import MachineKit.Entry
import MachineKit.Dispatch

/-! A uniform hidden factor can be chosen for the implementation proof
and then absorbed at the publication boundary. The author never needs
a particular numerical value for this factor. -/
namespace MachineKit.Control.Quote
open Engine Lean Meta

private theorem account {A B : Type} {p : Kernel A B} {goal : A → B → Prop}
    {time : A → Nat} (h : p.RunsIn goal time) :
    p.Solves goal (fun x => h.choose * (time x + 1)) := h.choose_spec

private theorem uniform {A B : Type} [Formalgo.Code A Nat] [Formalgo.Code B Nat]
    {p : Formalgo.Lib.IR.Prog} {goal : Formalgo.IOSpec A B}
    (time : A → Nat) (k : Nat)
    (h : Portable.Certificate p goal (total (fun x => k * (time x + 1)))) :
    Portable.Certificate p goal (total time) := by
  apply h.bound
  refine ⟨k + 1, fun x => ?_⟩
  dsimp only [total]
  rw [Nat.add_mul, Nat.one_mul]
  have le := Nat.mul_le_mul_left k
    (show time x + 1 ≤ time x + (words x).length + 1 by omega)
  omega

private theorem accountOn {A X B : Type} {p : Kernel A B} {d : Domain X A}
    {goal : X → B → Prop} {time : A → Nat} (h : p.RunsOn d goal time) :
    p.SolvesOn d goal (fun x => h.choose * (time x + 1)) := h.choose_spec

private def publishUniform (precise time : Expr) : MetaM Expr := do
  let k := (← inferType precise).appArg!.bindingBody!.appFn!.appArg!
  let cert ← Portable.fromProof precise
  -- Preserve the encoding selected for this proof, even when the
  -- mathematical type has no canonical serialization.
  let params := (← inferType cert).getAppArgs.pop
  let result := mkAppN (mkConst ``uniform) (params ++ #[time,k,cert])
  check result
  return result

@[certificate_compiler Engine.Kernel.RunsIn]
def certificateOrder : Frontend := fun proof => do
  publishUniform (← mkAppM ``account #[proof]) (← inferType proof).appArg!

@[certificate_compiler Engine.Kernel.RunsOn]
def certificateDomainOrder : Frontend := fun proof => do
  let ty ← inferType proof
  let d := ty.appFn!.appFn!.appArg!
  let X := (← inferType d).appFn!.appArg!
  let time ← withLocalDeclD `x X fun x => do
    mkLambdaFVars #[x] (mkApp ty.appArg! (← mkAppM ``Domain.encode #[d,x]))
  publishUniform (← mkAppM ``accountOn #[proof]) time

def closeTriple (h : Expr) : MetaM Expr := do
  unless (← inferType h).isAppOf ``Kernel.Triple do return h
  let some closed ← observing? (mkAppM ``Kernel.Triple.close #[h]) |
    throwError "supply a public input with Triple.on or Triple.restrict before building"
  return closed

@[certificate_compiler Engine.Kernel.Triple]
def certificateTriple : Frontend := fun proof => do
  Portable.fromProof (← closeTriple proof)

end MachineKit.Control.Quote
