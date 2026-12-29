import BlockFlow.Ipm.Nonlinear.Words.Runtime.Handlers
import BlockFlow.Ipm.Nonlinear.Cap.Congr

/-! # Capped retries with physical stopping, selection and updates -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Rbcd BlockFlow.Rbcd.Budget BlockFlow.Ipm.Driver BlockFlow.Impl.Finite

variable {S : SaddleSystem} {z : Mutable} {n : ℕ}

open BlockFlow.Ipm.Nonlinear.Cap.Stored BlockFlow.Rbcd.SaddleSystem
variable {D K : ℕ} [NeZero D] {t : Trial S D K}

open Engine.Independent Engine.Stochastic BlockFlow.Gen BlockFlow.Algo

def Handlers.process (f : Handlers) (a : Layout) (p q D : ℕ) : Process (Draw D) Mutable where
  stop z := decide (a.stop ≤ z.1.2.2)
  step := f.update a p q

def Layout.fee (a : Layout) (p q : ℕ) (z : Mutable) (x : Draw D) : ℕ :=
  match a.pick p q z x with
  | none => 0
  | some l => if p ≤ l.val then 1 else 0

variable {a : Layout} {q : Precision t} {extra : Mutable → Prop} {f : Handlers}

/-- A test only needs to accept live states with tight residuals. -/
theorem Correct.retry_test (test : Mutable → Prop) (hf : Correct q n a extra f) (ha : Config q n a)
    (hz : Retained q n a extra z) (hzero : observe S n z = (0,0))
    (accept : ∀ y, Retained q n a extra y → Live S n a y →
      Passes S (t.η - slack t.η t.LF t.s) (observe S n y) → test y)
    (retries : ℕ) :
    Almost (Cap.draw (f.process a S.p S.q D) (a.fee S.p S.q) z
      test (2/t.k) K retries) (fun o => o ≠ none)
      (ENNReal.ofReal ((1/4 : ℝ)^retries)) := by
  let P := Trial.process (observe S n) (f.update a S.p S.q) t
  let Inv := fun y => Retained q n a extra y ∧ S.Dom (observe S n y).1
  have hi : Inv z := ⟨hz,by rw [hzero]; exact S.lo_neg⟩
  have hreal := hf.realizes ha
  have eq := Cap.draw_congr_live (P := P) (Q := f.process a S.p S.q D)
    (fee := q.fee (observe S n)) (fee' := a.fee S.p S.q)
    (Inv := Inv) (fun y hy => by
      simp only [P,Trial.process,Handlers.process,ha.stopped hy.1.1])
    (fun y hy _ x => by
      unfold Precision.fee Layout.fee Cache.blockCharge
      rw [ha.pick hy.1.1]
      cases q.select (observe S n y).1 (observe S n y).2 x <;> simp [Cap.IsBlock])
    (fun _ _ _ _ => rfl) (by
      intro y hy hs x
      have hl : (∑ c, |(observe S n y).1 c|) + ∑ j, |(observe S n y).2 j| < cutoff t.U :=
        not_le.mp (of_decide_eq_false hs)
      obtain ⟨rounded,_,h⟩ := hreal y hy.1 hy.2 hl
      change Inv (f.update a S.p S.q y x)
      refine ⟨(h x).1,?_⟩
      rw [(h x).2]
      exact gridStep_dom hy.2 _ _ rounded (t.region.domain _ _ hy.2 hl) x)
    z hi test (2/t.k) K retries
  rw [← eq]
  apply q.retry_test _ _ test hreal hz hzero _ retries
  intro y hy hd hl
  exact accept y hy ⟨hd,lt_of_not_ge fun h => (not_le.mpr hl) ((ha.stopped hy.1).mp h)⟩

/-- The probability of exhausting all attempts. The residual predicate
on the return is still the mathematical acceptance test. -/
theorem Correct.retry (hf : Correct q n a extra f) (ha : Config q n a)
    (hz : Retained q n a extra z) (hzero : observe S n z = (0,0)) (retries : ℕ) :
    Almost (Cap.draw (f.process a S.p S.q D) (a.fee S.p S.q) z
      (fun y => Passes S t.η (observe S n y)) (2/t.k) K retries) (fun o => o ≠ none)
      (ENNReal.ofReal ((1/4 : ℝ)^retries)) := by
  apply hf.retry_test _ ha hz hzero _ retries
  intro y _ _ ht
  have he : t.η - slack t.η t.LF t.s ≤ t.η :=
    sub_le_self _ (by unfold slack; positivity [t.budget.target, t.region.lip_nonneg, t.hs])
  exact ⟨fun j => (ht.1 j).trans he,fun c => (ht.2.1 c).trans he,ht.2.2⟩

end BlockFlow.Ipm.Nonlinear.Words.Runtime
