import BlockFlow.Ipm.Nonlinear.Words.Runtime.BlockStep
import BlockFlow.Ipm.Nonlinear.Words.Runtime.PriceStep

/-! # One draw and one transaction on the retained buffers

The two local routines see the selected index and the old arrays.
No pricing, response or writes are evaluated on an idle draw. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Rbcd BlockFlow.Rbcd.Budget BlockFlow.Ipm.Driver BlockFlow.Impl.Finite

variable {S : SaddleSystem} {z : Mutable} {n : ℕ}

open BlockFlow.Ipm.Nonlinear.Cap.Stored BlockFlow.Rbcd.SaddleSystem
variable {D K : ℕ} [NeZero D] {t : Trial S D K}

structure Handlers where
  price : Mutable → ℕ → Updates.ColumnUpdate
  block : Mutable → ℕ → List Update.Entry × Updates.BlockOutput

def Handlers.act (f : Handlers) (a : Layout) (p q : ℕ) (z : Mutable) (l : Fin (p+q)) :=
  Fin.addCases (motive := fun _ => Mutable)
    (fun j => applyPrice (a.shape p q) z (f.price z j.val))
    (fun i => let u := f.block z i.val
              Update.apply (a.shape p q,i.val,u.1,u.2,z)) l

def Handlers.update (f : Handlers) (a : Layout) (p q : ℕ) (z : Mutable) (x : Draw D) :=
  match a.pick p q z x with
  | none => z
  | some l => f.act a p q z l

def Live (S : SaddleSystem) (n : ℕ) (a : Layout) (z : Mutable) :=
  S.Dom (observe S n z).1 ∧ z.1.2.2 < a.stop

def Retained (q : Precision t) (n : ℕ) (a : Layout) (extra : Mutable → Prop) (z : Mutable) :=
  State q n a z ∧ extra z

/-- Extra cache invariants are local to the two handlers. -/
structure Correct (q : Precision t) (n : ℕ) (a : Layout) (extra : Mutable → Prop)
    (f : Handlers) : Prop where
  price : ∀ z, Retained q n a extra z → Live S n a z → ∀ j : Fin S.p,
    PriceValid q n z j (f.price z j.val)
  block : ∀ z, Retained q n a extra z → Live S n a z → ∀ i : Fin S.q,
    let u := f.block z i.val
    ∃ target, BlockValid q n z i u.1 u.2 target
  keep : ∀ z, Retained q n a extra z → Live S n a z → ∀ l,
    extra (f.act a S.p S.q z l)

variable {a : Layout} {q : Precision t} {extra : Mutable → Prop} {f : Handlers}

omit [NeZero D] in
theorem Correct.act (hf : Correct q n a extra f)
    (hz : Retained q n a extra z) (hl : Live S n a z) (l : Fin (S.p+S.q)) :
    let y := f.act a S.p S.q z l
    let r := (observe S n z).1
    let v := (observe S n z).2
    let goal := S.optStep (t.approx r v) r v l
    State q n a y ∧ (observe S n y).1 = goal.1 ∧
      ∑ j, |(observe S n y).2 j - goal.2 j| ≤ q.p := by
  induction l using Fin.addCases with
  | left j =>
    simpa only [Handlers.act,optStep,Fin.addCases_left,SaddleSystem.priceStep] using
      price_step hz.1 (hf.price z hz hl j)
  | right i =>
    simpa only [Handlers.act,optStep,Fin.addCases_right,SaddleSystem.blockStep] using
      block_transaction hz.1 i _ _ (hf.block z hz hl i)

theorem Correct.realizes (hf : Correct q n a extra f) (ha : Config q n a) :
    q.Realizes (observe S n) (f.update a S.p S.q) (Retained q n a extra) := by
  intro z hz hd hsmall
  have hl : Live S n a z := ⟨hd, lt_of_not_ge fun h =>
    (not_le.mpr hsmall) ((ha.stopped hz.1).mp h)⟩
  refine ⟨fun l => (observe S n (f.act a S.p S.q z l)).2,
    fun l => (hf.act hz hl l).2.2,?_⟩
  intro x
  unfold Handlers.update Precision.step gridStep
  rw [ha.pick hz.1]
  cases q.select (observe S n z).1 (observe S n z).2 x with
  | none => exact ⟨hz,rfl⟩
  | some l =>
    have h := hf.act hz hl l
    exact ⟨⟨h.1,hf.keep z hz hl l⟩,Prod.ext h.2.1 rfl⟩

end BlockFlow.Ipm.Nonlinear.Words.Runtime
