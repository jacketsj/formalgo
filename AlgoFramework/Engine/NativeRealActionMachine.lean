import Engine.NativeRealActionRepeat
import Engine.NativeRealFoldView

/-! Turn verified actions into ordinary native-real RAM theorems. The
complete input representation is retained, and a scalar output may be
reported through any one-cell equivalence, including a singleton family. -/

namespace Engine.NativeReal
open Formalgo

/-- A result with exactly one real coordinate is encoded in one cell. -/
@[implicit_reducible] def scalarOutput {Y : Type} (output : ℝ ≃ Y) : Formalgo.Code Y ℝ where
  encode y := [output.symm y]
  decode stream := (output (stream 0), fun j => stream (j + 1))

/-- A singleton-indexed output family is equivalent to one real scalar. -/
def singletonOutput : ℝ ≃ (Fin 1 → ℝ) where
  toFun v := fun _ => v
  invFun f := f 0
  left_inv _ := rfl
  right_inv f := by
    funext j
    have h : j = 0 := Subsingleton.elim _ _
    rw [h]

namespace Action
variable {l : FoldLayout}

/-- Execute a verified action and write its final accumulator after the
entire original encoded input. -/
def finish (a : Action l) : Code := a.code.thenDo (store l.finish 0)

theorem finish_runs (a : Action l) (x : l.Input) :
    ∃ u, a.finish.Runs sem (l.tapeCoding.encode x) u
      (a.work x (l.initialRegisters x) + 1) ∧
      l.tapeCoding.decode u = (a.run x (l.initialRegisters x)).acc := by
  obtain ⟨t, hr, hs⟩ := a.correct x (l.tapeCoding.encode x) _ (l.initial_holds x)
  let u := t.write (l.endAddr x) (t.read 0)
  have hstore : (store l.finish 0).Runs sem t u 1 := store_runs t _ _ _ hs.1.finish
  refine ⟨u, hr.thenDo hstore, ?_⟩
  have hsize : u.read l.size = (x.n : ℝ) := by
    have hn : l.size ≠ l.endAddr x := by
      unfold FoldLayout.size FoldLayout.endAddr FoldLayout.orderEnd FoldLayout.orderStart
        FoldLayout.rowOffset FoldLayout.base FoldLayout.scratch
      omega
    simpa [u, Tape.write, hn] using (hs.1 _ (by simp [FoldLayout.Immutable])).trans (l.size_read x)
  have hcount : u.read l.count = (x.order.length : ℝ) := by
    have hn : l.count ≠ l.endAddr x := by
      unfold FoldLayout.count FoldLayout.endAddr FoldLayout.orderEnd FoldLayout.orderStart
        FoldLayout.rowOffset FoldLayout.base FoldLayout.scratch
      omega
    simpa [u, Tape.write, hn] using hs.1.count
  have hretained : u.read l.retainedCount = (x.retained.length : ℝ) := by
    have hn : l.retainedCount ≠ l.endAddr x := by
      unfold FoldLayout.retainedCount FoldLayout.endAddr FoldLayout.orderEnd FoldLayout.orderStart
        FoldLayout.rowOffset FoldLayout.base FoldLayout.scratch
      omega
    simpa [u, Tape.write, hn] using
      (hs.1 _ (by simp [FoldLayout.Immutable])).trans (l.retainedCount_read x)
  change (l.coding.decode u.read).2 0 = _
  rw [l.decode_tail x u.read hsize hcount hretained]
  simp [u, Tape.write, hs.2.1]

variable {A P Y : Type} [Formalgo.Code P ℝ]

/-- The time bound charges the explicit original-source encoding, all
action instructions, the output store and halt. -/
noncomputable def sourceWork (a : Action l) (d : Domain A P) (view : A → l.Input) (x : A) :
    Nat :=
  let y := l.retain d view x
  a.work y (l.initialRegisters y) + 2 + ((l.sourceCoding d view).encode x).length

/-- A checked state-transition equation and existing source correctness
proof yield a machine theorem for the entire original input/output
relation. The output code uses exactly one real cell. -/
theorem source_solvable (a : Action l) (d : Domain A P) (view : A → l.Input)
    (_ : RoundTrip P) (output : ℝ ≃ Y) (source : A → Y)
    (agree : ∀ x, output (a.run (l.retain d view x)
      (l.initialRegisters (l.retain d view x))).acc = source x)
    (post : A → Y → Prop) (correct : ∀ x, post x (source x)) :
    letI := l.sourceCoding d view
    letI := scalarOutput output
    sem.SolvableWithin ⟨post⟩ (a.sourceWork d view) := by
  letI := l.sourceCoding d view
  letI := scalarOutput output
  apply CodeFragment.solvableWithin a.finish sem .halt (fun _ => rfl)
  intro x
  let y := l.retain d view x
  obtain ⟨u, hu, hout⟩ := a.finish_runs y
  refine ⟨u, a.work y (l.initialRegisters y) + 1, hu, ?_, ?_⟩
  · change post x (output (l.tapeCoding.decode u))
    rw [hout, agree]
    exact correct x
  · change a.work y (l.initialRegisters y) + 1 + 1 ≤
      a.work y (l.initialRegisters y) + 2 + ((l.sourceCoding d view).encode x).length
    omega

end Action
end Engine.NativeReal
