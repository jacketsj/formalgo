import MachineKit.MobileProbe
import MachineKit.MobileInvariant

/-! A loop shares its live-value bound between expression guards and
computed tests. Handle changes are internal to a completed iteration. -/
namespace MachineKit.Control.Mobile
open Engine Formalgo.Lib.IR Layout Handles

variable {A : Type} [Layout A] {limit : Nat} {p : Kernel A A} {g : A → Prop}

private def cycleStmt (test : Probe g limit) (body : Mobile p limit) : Stmt :=
  .seq test.stmt (.whileLoop (liftExpr test.expr) (.seq body.stmt test.stmt))

private theorem cycleRun (test : Probe g limit) (body : Mobile p limit)
    (bound : CostInvariant p) (m budget : Nat) (hm : 1 < m)
    {count x y k st} (h : Kernel.Repeat g p x y k) (hbudget : count + k ≤ budget)
    (hr : Resident limit (bound.cap.eval m budget) x st) (hinv : bound.inv m count x) :
    ∃ out steps, Run ((test.range.join body.range).eval (bound.cap.eval m budget) budget)
      (cycleStmt test body) st out steps ∧
      Resident limit (bound.cap.eval m budget) y out ∧
      steps ≤ max (test.factor+1) body.factor * k := by
  have cf : test.factor+1 ≤ max (test.factor+1) body.factor := le_max_left _ _
  have bf : body.factor ≤ max (test.factor+1) body.factor := le_max_right _ _
  have hw := (test.range.join body.range).covers (bound.cap.eval m budget) budget
  have ht : test.range.eval (bound.cap.eval m budget) 1 ≤
      (test.range.join body.range).eval (bound.cap.eval m budget) budget := by
    have : 1 ≤ k := by cases h <;> omega
    exact (test.range.mono le_rfl (by omega)).trans (le_max_left _ _)
  induction h generalizing count st with
  | stop hf =>
    obtain ⟨mid,i,v,run,last,he,hg,ct⟩ := test.sound hr
    have hv : v = 0 := by by_contra hne; exact hf (hg.mp hne)
    exact ⟨_,_,(run.widen ht).seq (.whileFalse (widen_eval (hv ▸ he) hw)),
      last,by rw [Nat.mul_one]; omega⟩
  | @step x y z i j active hb _ ih =>
    obtain ⟨mid,a,v,pr,ready,he,hg,ct⟩ := test.sound hr
    obtain ⟨next,b,run,hs,work⟩ := body.sound hb ready
    have hnext := bound.step hinv hb (n := count + 1 + i) le_rfl
    have hcap : bound.cap.eval m (count + 1 + i) ≤ bound.cap.eval m budget :=
      bound.cap.mono le_rfl (by omega)
    have rep := recap ready hs ((bound.fits hm hnext).widen hcap)
    obtain ⟨out,c,tail,last,cost⟩ := ih (count := count + 1 + i) (by omega) rep hnext
    have room : body.range.eval (bound.cap.eval m budget) i ≤
        (test.range.join body.range).eval (bound.cap.eval m budget) budget :=
      (body.range.mono le_rfl (by omega)).trans (le_max_right _ _)
    refine ⟨_,_, (pr.widen ht).seq
      (.checkedStep (widen_eval he hw) (hg.mpr active) (run.widen room) tail),last,?_⟩
    have := work.trans (Nat.mul_le_mul_right i bf)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega

def loop (test : Probe g limit) (body : Mobile p limit) (bound : CostInvariant p) :
    Mobile (Kernel.loop g p) limit where
  stmt := cycleStmt test body
  formed := ⟨test.formed,body.formed,test.formed⟩
  factor := max (test.factor+1) body.factor
  range := bound.cap.thenDo (test.range.join body.range)
  sound := by
    intro W x y k st h hr
    obtain ⟨out,steps,he,hs,hc⟩ :=
      cycleRun test body bound W k hr.one h (count := 0) (by simp)
        (hr.widen (bound.cap.covers W k)) (bound.start hr.sizeOK)
    exact ⟨_,_,he,hs.widen ((test.range.join body.range).covers _ _),hc⟩

def loopDrift (test : Probe g limit) (body : Mobile p limit) (d : Drift p) :=
  loop test body d.toCostInvariant

def loopBound (test : Probe g limit) (body : Mobile p limit) (d : IterationBound p) :=
  loop test body d.toCostInvariant

def loopRate (test : Probe g limit) (body : Mobile p limit) {d : Nat}
    (rate : body.range.Rate d) :=
  loopDrift test body (ofRate body rate)

def during (body : Mobile p limit) (g : A → Prop) : Mobile (Kernel.during g p) limit where
  stmt := body.stmt
  formed := body.formed
  factor := body.factor
  range := body.range
  sound h hr := body.sound h.2 hr

private def fromDuringLoop {g : A → Prop} (c : Mobile (Kernel.loop g (Kernel.during g p)) limit) :
    Mobile (Kernel.loop g p) limit where
  stmt := c.stmt
  formed := c.formed
  factor := c.factor
  range := c.range
  sound h hr := c.sound (Kernel.Repeat.during h) hr

def loopDuring (test : Probe g limit) (body : Mobile p limit)
    (d : Drift (Kernel.during g p)) : Mobile (Kernel.loop g p) limit :=
  fromDuringLoop (loopDrift test (body.during g) d)

end MachineKit.Control.Mobile
