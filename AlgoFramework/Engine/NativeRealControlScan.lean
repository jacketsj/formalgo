import Engine.NativeRealControlExpr

/-! Reusable calls of the read-only indexed reduction, with mutable scalar
registers. Each call installs its seed and resets the scan cursor and guard.
The row table and selection order are shared across all calls. -/

namespace Engine.NativeReal.FoldLayout
open Formalgo

variable (l : FoldLayout)

def resetScan : Code :=
  ((copy l.seed 0).thenDo (binary .add l.ptr l.start l.count)).thenDo
    (binary .less l.flag l.start l.ptr)

/-- Restore the loop invariant using exactly three instructions. -/
theorem resetScan_runs (e : Expr) (x : l.Input) (t : Memory) (s : Registers l.params)
    (h : l.Holds x t s) :
    ∃ u, l.resetScan.Runs sem t u 3 ∧
      l.Scan (l.withRegisters x s) u x.order.length
        (l.suffixValue e (l.withRegisters x s) x.order.length) := by
  let t₁ := t.write l.seed s.acc
  have hr₁ : (copy l.seed 0).Runs sem t t₁ 1 := by
    simpa only [t₁, h.2.1] using copy_runs t l.seed 0
  have hd₁ : l.Dataset x t₁ := h.1.write _ _ (fun hi => (l.immutable_safe hi).2.1 rfl)
  let t₂ := t₁.write l.ptr (l.orderEnd x : ℝ)
  have hadd : evalOp .add (t₁.read l.start) (t₁.read l.count) = (l.orderEnd x : ℝ) := by
    rw [hd₁.start, hd₁.count]
    simp [evalOp, orderEnd]
  have hr₂ : (binary .add l.ptr l.start l.count).Runs sem t₁ t₂ 1 := by
    simpa only [t₂, hadd] using binary_runs t₁ .add l.ptr l.start l.count
  have hd₂ : l.Dataset x t₂ := hd₁.write _ _ (fun hi => l.not_fixed_ptr (l.immutable_fixed hi))
  have hp₂ : t₂.read l.ptr = (l.orderEnd x : ℝ) := by simp [t₂, Tape.write]
  let testValue : ℝ := if x.order.length = 0 then 0 else 1
  let t₃ := t₂.write l.flag testValue
  have hless : evalOp .less (t₂.read l.start) (t₂.read l.ptr) = testValue := by
    rw [hd₂.start, hp₂]
    simp [evalOp, orderEnd, testValue, Nat.pos_iff_ne_zero]
  have hr₃ : (binary .less l.flag l.start l.ptr).Runs sem t₂ t₃ 1 := by
    simpa only [t₃, hless] using binary_runs t₂ .less l.flag l.start l.ptr
  have hd₃ : l.Dataset x t₃ := hd₂.write _ _ (fun hi => l.not_fixed_flag (l.immutable_fixed hi))
  have hseed : t₃.read l.seed = s.acc := by
    simp [t₃, t₂, t₁, Tape.write, seed, flag, ptr]
  have hacc : t₃.read 0 = s.acc := by
    have hf : 0 ≠ l.flag := by unfold flag; omega
    have hp : 0 ≠ l.ptr := by unfold ptr args; omega
    have hs : 0 ≠ l.seed := by unfold seed; omega
    simp [t₃, t₂, t₁, Tape.write, hf, hp, hs, h.2.1]
  have hparams (j : Fin l.params) : t₃.read (l.paramCell j) = s.paramsValue j := by
    have hf : l.paramCell j ≠ l.flag := by unfold paramCell flag args; omega
    have hp : l.paramCell j ≠ l.ptr := by unfold paramCell ptr args; omega
    have hs : l.paramCell j ≠ l.seed := by unfold paramCell seed args; omega
    simp [t₃, t₂, t₁, Tape.write, hf, hp, hs, h.2.2]
  refine ⟨t₃, (hr₁.thenDo hr₂).thenDo hr₃, hd₃.stable s hparams hseed, ?_, ?_, ?_⟩
  · rw [hacc, suffixValue]
    change s.acc = (x.order.drop x.order.length).foldr _ s.acc
    simp
  · change t₃.read l.ptr = (l.orderEnd x : ℝ)
    have hne : l.ptr ≠ l.flag := by unfold ptr flag; omega
    simp [t₃, Tape.write, hne, hp₂]
  · simp [t₃, Tape.write, testValue]

/-- Calling the compiled fold computes its new accumulator using the
current scalar parameters, leaving all parameter registers unchanged. -/
def scanCall (e : ScanExpr l) : Code := l.resetScan.thenDo (l.scanCode e.expr)

def scanCallWork (e : ScanExpr l) (x : l.Input) : Nat :=
  3 + l.loopWork e.expr x.order.length

theorem scanCall_runs (e : ScanExpr l) (x : l.Input) (t : Memory) (s : Registers l.params)
    (h : l.Holds x t s) :
    ∃ u, (l.scanCall e).Runs sem t u (l.scanCallWork e x) ∧
      l.Holds x u (s.setAcc (l.evaluate e.expr (l.withRegisters x s))) := by
  obtain ⟨t₁, hr₁, hscan⟩ := l.resetScan_runs e.expr x t s h
  obtain ⟨u, hr₂, hstable, hv⟩ := l.scan_runs e.expr e.readBound e.scratchBound
    (l.withRegisters x s) t₁ x.order.length (Nat.le_refl _) hscan
  refine ⟨u, hr₁.thenDo hr₂, (Dataset.ofStable hstable).untransfer s, hv, ?_⟩
  intro j
  exact hstable.param j

end Engine.NativeReal.FoldLayout
