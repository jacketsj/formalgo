import MachineKit.Drift

/-! Bound the live represented values after a given number of iterations.
Only the body's temporary calculations require its additional envelope. -/
namespace MachineKit.Control
open Engine Formalgo.Lib.IR Layout

/-- An invariant indexed by the initial cap and the number of completed
iterations, bounding all live values independently of temporary work. -/
structure IterationBound {A : Type} [Layout A] (p : Kernel A A) where
  cap : Envelope
  inv : Nat → Nat → A → Prop
  start : ∀ {m x}, SizeOK m x → inv m 0 x
  step : ∀ {m k x y j}, inv m k x → p.run x y j → inv m (k + 1) y
  fits : ∀ {m k x}, 1 < m → inv m k x → SizeOK (cap.eval m k) x

/-- An invariant indexed by the initial cap and abstract work
already consumed, bounding the live values before another iteration. -/
structure CostInvariant {A : Type} [Layout A] (p : Kernel A A) where
  cap : Envelope
  inv : Nat → Nat → A → Prop
  start : ∀ {m x}, SizeOK m x → inv m 0 x
  step : ∀ {m k x y j n}, inv m k x → p.run x y j → k + 1 + j ≤ n → inv m n y
  fits : ∀ {m k x}, 1 < m → inv m k x → SizeOK (cap.eval m k) x

/-- Completed iterations are bounded by consumed work, since every
iteration includes its successful guard test. -/
def IterationBound.toCostInvariant {A : Type} [Layout A] {p : Kernel A A}
    (bound : IterationBound p) : CostInvariant p where
  cap := bound.cap
  inv m k x := ∃ count ≤ k, bound.inv m count x
  start h := ⟨0, le_rfl, bound.start h⟩
  step := by
    intro m k x y j n hinv hr hn
    obtain ⟨count, hc, held⟩ := hinv
    exact ⟨count + 1, by omega, bound.step held hr⟩
  fits hm hinv := by
    obtain ⟨count, hc, held⟩ := hinv
    exact (bound.fits hm held).widen (bound.cap.mono le_rfl hc)

namespace Pass
variable {A : Type} [Layout A] {limit : Nat} {p : Kernel A A}

/-- Recover the live cap after a body uses a larger temporary cap. The
heap has a fixed number of blocks at every state of the same layout. -/
private theorem recapBound {n cap : Nat} {x y : A} {st mid : State}
    (prev : Resident limit n x st) (r : Resident limit cap y mid)
    (size : SizeOK n y) : Resident limit n y mid := by
  have hs := prev.space
  rw [prev.heap, blocks] at hs
  refine ⟨prev.room, r.input, r.output, r.heap, ?_, ?_, size.fits, r.values⟩
  · rw [r.heap, blocks]
    exact hs
  · rw [r.heap]
    exact size.bounded

/-- All body executions use a common cap on live values, obtained
from the invariant at the abstract work consumed so far. -/
private theorem loopCostInvariant_run {g : A → Prop} (test : Guard g (ready A limit))
    (body : Pass p limit) (bound : CostInvariant p) (m budget : Nat) (hm : 1 < m)
    {count x y k st} (h : Kernel.Repeat g p x y k) (hbudget : count + k ≤ budget)
    (hr : Resident limit (bound.cap.eval m budget) x st) (hinv : bound.inv m count x) :
    ∃ out steps, Exec [] (body.range.eval (bound.cap.eval m budget) budget)
      (.whileLoop test.expr body.stmt) st out steps ∧
      Resident limit (bound.cap.eval m budget) y out ∧ steps ≤ max 1 body.factor * k := by
  have hcost : 1 ≤ max 1 body.factor := le_max_left _ _
  have hfactor : body.factor ≤ max 1 body.factor := le_max_right _ _
  have hw := body.range.covers (bound.cap.eval m budget) budget
  induction h generalizing count st with
  | stop hf =>
    obtain ⟨v, he, hg⟩ := test.sound hr
    have hv : v = 0 := by
      by_contra hz
      exact hf (hg.mp hz)
    exact ⟨st, 1, Exec.whileFalse (widen_eval (hv ▸ he) hw), hr, by simp [hcost]⟩
  | @step x y z i j ht hb htail ih =>
    obtain ⟨v, he, hg⟩ := test.sound hr
    obtain ⟨mid, steps, heBody, hs, hc⟩ := body.sound hb hr
    have hnext := bound.step hinv hb (n := count + 1 + i) le_rfl
    have hcap : bound.cap.eval m (count + 1 + i) ≤ bound.cap.eval m budget :=
      bound.cap.mono le_rfl (by omega)
    have hsize := (bound.fits hm hnext).widen hcap
    have hnextRep := recapBound hr hs hsize
    obtain ⟨out, tailSteps, heTail, hfinal, htailCost⟩ :=
      ih (count := count + 1 + i) (by omega) hnextRep hnext
    have hBody : body.range.eval (bound.cap.eval m budget) i ≤
        body.range.eval (bound.cap.eval m budget) budget := body.range.mono le_rfl (by omega)
    refine ⟨out, 1 + steps + tailSteps,
      Exec.whileTrue (widen_eval he hw) (hg.mpr ht) (widen_exec heBody hBody) heTail,
      hfinal, ?_⟩
    have hc' := hc.trans (Nat.mul_le_mul_right i hfactor)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega

/-- Compile a loop from a certified bound on its live state after each
iteration. The common envelope covers the body at any reachable iteration. -/
def loopBound {g : A → Prop} (test : Guard g (ready A limit))
    (body : Pass p limit) (bound : IterationBound p) : Pass (Kernel.loop g p) limit where
  stmt := .whileLoop test.expr body.stmt
  formed := body.formed
  factor := max 1 body.factor
  range := bound.cap.thenDo body.range
  sound := by
    intro W x y k st h hr
    obtain ⟨out, steps, he, hs, hc⟩ :=
      loopCostInvariant_run test body bound.toCostInvariant W k hr.one h (count := 0) (by simp)
        (hr.widen (bound.cap.covers W k)) (bound.toCostInvariant.start hr.sizeOK)
    exact ⟨out, steps, he, hs.widen (body.range.covers _ _), hc⟩

/-- Compile a loop using a live-value invariant indexed by consumed
abstract work. The common envelope covers every body execution. -/
def loopCostInvariant {g : A → Prop} (test : Guard g (ready A limit))
    (body : Pass p limit) (bound : CostInvariant p) : Pass (Kernel.loop g p) limit where
  stmt := .whileLoop test.expr body.stmt
  formed := body.formed
  factor := max 1 body.factor
  range := bound.cap.thenDo body.range
  sound := by
    intro W x y k st h hr
    obtain ⟨out, steps, he, hs, hc⟩ :=
      loopCostInvariant_run test body bound W k hr.one h (count := 0) (by simp)
        (hr.widen (bound.cap.covers W k)) (bound.start hr.sizeOK)
    exact ⟨out, steps, he, hs.widen (body.range.covers _ _), hc⟩

end Pass
end MachineKit.Control
