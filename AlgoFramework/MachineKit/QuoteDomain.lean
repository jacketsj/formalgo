import MachineKit.Represented
import MachineKit.Dispatch
import Engine.Presentation

/-! Connect a mathematical input domain to the portable build without
installing any global representation on the mathematical type. -/
namespace MachineKit.Control.Quote
open Lean Meta Engine

@[certificate_input Engine.Domain.code]
def useDomain : Portable.Encoding := fun input cert allowed => do
  let d := input.appFn!.appFn!.appArg!
  let output := (← inferType cert).getAppArgs[3]!
  if output.isAppOf ``Domain.code then
    return ← mkAppM ``Domain.representedAll #[d,output.appFn!.appFn!.appArg!,cert,allowed]
  mkAppM ``Domain.certificateAll #[d,cert,allowed]

variable {A B X Y : Type} {p : Kernel X B} {goal : A → B → Prop}
    {d : Domain A X} {budget : X → Nat}

theorem domainCost (time : X → Nat) (h : p.SolvesOn d goal time) :
    p.SolvesOn d goal time := h

theorem domainReturn {out : Y → B} {q : Kernel X Y} {c : Nat}
    (h : Kernel.Projection id out p q c) (s : p.SolvesOn d goal budget) :
    (q.map out).SolvesOn d goal (fun x => c * budget x + 1) := by
  intro x
  obtain ⟨y, k, hp, hy, hk⟩ := s x
  obtain ⟨z, j, hq, hz, hj⟩ := h.run (x := d.encode x) hp
  subst y
  exact ⟨out z, j+1, ⟨z, j, 1, hq, ⟨rfl,rfl⟩, rfl⟩, hy,
    Nat.add_le_add_right (hj.trans (Nat.mul_le_mul_left _ hk)) 1⟩

theorem domainAbsorb [Formalgo.Code X Nat] [Formalgo.Code B Nat]
    {code : Formalgo.Lib.IR.Prog} {spec : Formalgo.IOSpec A B}
    (d : Domain A X) (time : X → Nat) (c : Nat)
    (h : @Portable.Certificate A B (d.code Nat) _ code spec
      (fun x => total (fun y => c * time y + 1) (d.encode x))) :
    @Portable.Certificate A B (d.code Nat) _ code spec (fun x => total time (d.encode x)) := by
  letI := d.code Nat
  apply h.bound
  refine ⟨c + 2, fun x => ?_⟩
  dsimp only [total]
  rw [Nat.add_mul, Nat.mul_add c, Nat.mul_add c]
  omega

end MachineKit.Control.Quote
