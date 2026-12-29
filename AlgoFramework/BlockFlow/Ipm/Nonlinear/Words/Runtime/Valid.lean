import BlockFlow.Ipm.Nonlinear.Words.Runtime.Clock
import BlockFlow.Ipm.Nonlinear.Words.Runtime.Initial

/-! # Preservation for recognized transactions and charged runs -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Rbcd BlockFlow.Rbcd.Budget BlockFlow.Ipm.Driver BlockFlow.Impl.Finite

variable {S : SaddleSystem} {z : Mutable} {n : ℕ}

open BlockFlow.Ipm.Nonlinear.Cap.Stored BlockFlow.Rbcd.SaddleSystem
variable {D K : ℕ} {t : Trial S D K}

variable {a : Layout} {q : Precision t} {extra : Mutable → Prop} {f : Handlers}

def Valid (q : Precision t) (n : ℕ) (a : Layout) (extra : Mutable → Prop) (z : Mutable) :=
  Retained q n a extra z ∧ S.Dom (observe S n z).1

theorem Correct.keep_valid (hf : Correct q n a extra f) (ha : Config q n a)
    (hz : Valid q n a extra z) (hl : z.1.2.2 < a.stop) (l : Fin (S.p+S.q)) :
    Valid q n a extra (f.act a S.p S.q z l) := by
  have live : Live S n a z := ⟨hz.2,hl⟩
  have h := hf.act hz.1 live l
  refine ⟨⟨h.1,hf.keep z hz.1 live l⟩,?_⟩
  rw [h.2.1]
  have small := lt_of_not_ge fun e => (not_le.mpr hl) ((ha.stopped hz.1.1).mpr e)
  clear h
  induction l using Fin.addCases with
  | left j =>
    rw [optStep, Fin.addCases_left]
    exact hz.2
  | right i =>
    rw [optStep, Fin.addCases_right]
    exact t.region.domain _ _ hz.2 small i

theorem Correct.run_valid (hf : Correct q n a extra f) (ha : Config q n a)
    (hz : Valid q n a extra z) (xs : List (Draw D)) (b : ℕ) {y : Mutable}
    (hy : f.packedRun S.p S.q xs a z b = some y) : Valid q n a extra y := by
  rw [Handlers.packedRun_eq] at hy
  induction xs generalizing b z with
  | nil => cases hy; exact hz
  | cons x xs ih =>
    rw [Cap.run] at hy
    split at hy
    · cases hy; exact hz
    · rename_i hs
      split at hy
      · refine ih ?_ _ hy
        change Valid q n a extra (f.update a S.p S.q z x)
        unfold Handlers.update
        split
        · exact hz
        · exact hf.keep_valid ha hz (lt_of_not_ge fun e => hs (decide_eq_true e)) _
      · contradiction

end BlockFlow.Ipm.Nonlinear.Words.Runtime
