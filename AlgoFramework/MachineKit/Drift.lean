import MachineKit.Pass

/-! Loop growth can depend on read-only data preserved by an invariant.
A drift certificate bounds the net increase in live values even when a
single body execution needs a larger temporary cap. -/

namespace MachineKit.Control
open Engine Formalgo.Lib.IR Layout

/-- All live scalar fields and owned array contents fit below a cap. -/
structure SizeOK {A : Type} [Layout A] (n : Nat) (x : A) : Prop where
  fits : ∀ v ∈ fields x, v < n
  bounded : Bounded n (arrays x)

theorem SizeOK.widen {A : Type} [Layout A] {m n : Nat} {x : A}
    (h : SizeOK m x) (le : m ≤ n) : SizeOK n x :=
  ⟨fun v hv => (h.fits v hv).trans_le le,
    fun a ha v hv => (h.bounded a ha v hv).trans_le le⟩

theorem Resident.sizeOK {A : Type} [Layout A] {limit n : Nat} {x : A} {st : State}
    (r : Resident limit n x st) : SizeOK n x := by
  refine ⟨r.fits, ?_⟩
  rw [← r.heap]
  exact r.bounded

/-- A drift invariant refers to the original cap throughout iteration.
The increment may depend polynomially on that cap and the body's work. -/
structure Drift {A : Type} [Layout A] (p : Kernel A A) where
  invariant : Nat → A → Prop
  delta : Envelope
  start : ∀ {m x}, SizeOK m x → invariant m x
  step : ∀ {m n x y i}, 1 < m → m ≤ n → SizeOK n x → invariant m x →
    p.run x y i → SizeOK (n + delta.eval m i) y ∧ invariant m y

namespace Envelope

/-- Allow an increment at every loop step, then give the body its own
envelope for the enlarged cap. -/
def drift (body delta : Envelope) : Envelope where
  eval m k := body.eval (m + k * delta.eval m k) k
  mono hm hk := body.mono (Nat.add_le_add hm (Nat.mul_le_mul hk (delta.mono hm hk))) hk
  covers m k := (Nat.le_add_right m (k * delta.eval m k)).trans (body.covers _ _)
  small := by
    intro A _ f g hf hg
    letI := hf
    letI := hg
    letI := delta.small hf hg
    exact body.small (Growth.add (f := f) (g := fun x => g x * delta.eval (f x) (g x))) hg

end Envelope

namespace Pass
variable {A : Type} [Layout A] {limit : Nat} {p : Kernel A A}

/-- The concrete execution supplies the representation; the drift bound
supplies the new cap. Fixed layout size guarantees that the heap still
fits whenever the cap is at least the prior resident's cap. -/
private theorem recap {n cap n' : Nat} {x y : A} {st mid : State}
    (prev : Resident limit n x st) (r : Resident limit cap y mid)
    (size : SizeOK n' y) (le : n ≤ n') : Resident limit n' y mid := by
  have hs := prev.space
  rw [prev.heap, blocks] at hs
  refine ⟨prev.room.trans_le le, r.input, r.output, r.heap, ?_, ?_, size.fits, r.values⟩
  · rw [r.heap, blocks]
    exact hs.trans_le le
  · rw [r.heap]
    exact size.bounded

/-- Each successful test pays for one allowance D, irrespective of the
body's work. All executions are widened to the final common cap. -/
private theorem loopDrift_run {g : A → Prop} (test : Guard g (ready A limit))
    (body : Pass p limit) (d : Drift p) (m budget D : Nat)
    (hm : 1 < m) (hD : d.delta.eval m budget ≤ D)
    {n x y k st} (h : Kernel.Repeat g p x y k) (hbudget : k ≤ budget) (hmn : m ≤ n)
    (hr : Resident limit n x st) (hinv : d.invariant m x) :
    ∃ out steps, Exec [] (body.range.eval (n + k * D) k)
      (.whileLoop test.expr body.stmt) st out steps ∧
      Resident limit (n + k * D) y out ∧ steps ≤ max 1 body.factor * k := by
  have hcost : 1 ≤ max 1 body.factor := le_max_left _ _
  have hfactor : body.factor ≤ max 1 body.factor := le_max_right _ _
  induction h generalizing n st with
  | stop hf =>
    obtain ⟨v, he, hg⟩ := test.sound hr
    have hv : v = 0 := by
      by_contra hz
      exact hf (hg.mp hz)
    have hn : n ≤ n + 1 * D := Nat.le_add_right _ _
    have hw := hn.trans (body.range.covers (n + 1 * D) 1)
    exact ⟨st, 1, Exec.whileFalse (widen_eval (hv ▸ he) hw), hr.widen hn, by simp [hcost]⟩
  | @step x y z i j ht hb htail ih =>
    obtain ⟨v, he, hg⟩ := test.sound hr
    obtain ⟨mid, steps, heBody, hs, hc⟩ := body.sound hb hr
    obtain ⟨hsize, hnext⟩ := d.step hm hmn hr.sizeOK hinv hb
    have hdelta : d.delta.eval m i ≤ D :=
      (d.delta.mono le_rfl (show i ≤ budget by omega)).trans hD
    have hsize' := hsize.widen (Nat.add_le_add_left hdelta n)
    have hnextRep := recap hr hs hsize' (Nat.le_add_right n D)
    obtain ⟨out, tailSteps, heTail, hfinal, htailCost⟩ :=
      ih (by omega : j ≤ budget) (hmn.trans (Nat.le_add_right n D)) hnextRep hnext
    have hn : n ≤ n + (1 + i + j) * D := Nat.le_add_right _ _
    have hsum : n + D + j * D ≤ n + (1 + i + j) * D := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega
    have hw := hn.trans (body.range.covers (n + (1 + i + j) * D) (1 + i + j))
    have hBody := body.range.mono hn (show i ≤ 1 + i + j by omega)
    have hTail := body.range.mono hsum (show j ≤ 1 + i + j by omega)
    refine ⟨out, 1 + steps + tailSteps,
      Exec.whileTrue (widen_eval he hw) (hg.mpr ht) (widen_exec heBody hBody)
        (widen_exec heTail hTail), hfinal.widen hsum, ?_⟩
    have hc' := hc.trans (Nat.mul_le_mul_right i hfactor)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega

/-- Compile an iterative transformation with a certified polynomial
drift of live data relative to its initial state. -/
def loopDrift {g : A → Prop} (test : Guard g (ready A limit))
    (body : Pass p limit) (d : Drift p) : Pass (Kernel.loop g p) limit where
  stmt := .whileLoop test.expr body.stmt
  formed := body.formed
  factor := max 1 body.factor
  range := body.range.drift d.delta
  sound := by
    intro W x y k st h hr
    have hi := d.start hr.sizeOK
    obtain ⟨out, steps, he, hs, hc⟩ :=
      loopDrift_run test body d W k (d.delta.eval W k) hr.one le_rfl
        h le_rfl le_rfl hr hi
    exact ⟨out, steps, he, hs.widen (body.range.covers _ _), hc⟩

end Pass
end MachineKit.Control
