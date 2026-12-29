import Engine.NativeRealActionRelations

/-! Exercise repeated calls of a verified reduction, preserving a
natural-valued (or arbitrary real) protected countdown and sharing the
same row table. -/
namespace NativeRealActionTest
open Engine Engine.NativeReal Formalgo

private def l : FoldLayout := ⟨1, 1, 2⟩

private def update : ScanExpr l :=
  ⟨.app .add (.slot 2) (.slot 0), by decide, by decide⟩

private def counter : Fin l.params := ⟨0, by decide⟩

private noncomputable def body : Action l := Action.scan update
private noncomputable def controller : Action l :=
  Action.iterate body counter (Action.preserves_scan counter update)

noncomputable def source (x : l.Input) : ℝ :=
  (fun s => x.order.foldr (fun i v => x.rows i ⟨0, by decide⟩ + v) s)^[
    ⌊x.parameters counter⌋₊] x.initial

theorem agrees (x : l.Input) :
    (controller.run x (l.initialRegisters x)).acc = source x := by
  apply Action.iterate_relation body counter _ x Registers.acc
  intro s
  rfl

theorem realMachine :
    @Semantics.SolvableWithin Instruction Bool Nat ℝ l.Input ℝ
      inferInstance inferInstance inferInstance inferInstance
      (@FoldLayout.sourceCoding l l.Input l.Input l.coding (Domain.id l.Input) id)
      (scalarOutput (Equiv.refl ℝ)) sem ⟨fun x r => r = source x⟩
      (@Action.sourceWork l l.Input l.Input l.coding controller (Domain.id l.Input) id) :=
  @Action.source_solvable l l.Input l.Input ℝ l.coding controller (Domain.id l.Input) id
    l.faithfulCoding (Equiv.refl ℝ) source
    (fun x => agrees (@FoldLayout.retain l l.Input l.Input l.coding (Domain.id l.Input) id x))
    (fun x r => r = source x) (fun _ => rfl)

#print axioms realMachine
end NativeRealActionTest
