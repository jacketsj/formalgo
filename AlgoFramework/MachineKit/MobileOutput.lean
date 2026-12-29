import MachineKit.LayoutMetric
import MachineKit.Mobile

/-!
# A live output bound from a verified mobile region

Initialize a resident heap from an arbitrary value fitting the
incoming cap. Soundness of the region bounds the output at the
actual execution cost. A polynomial resource bound removes the
execution cost from the live size estimate.
-/

namespace MachineKit.Control

open Engine Formalgo.Lib.IR Layout

variable {A B : Type} [Layout A] [Layout B] {p : Kernel A B} {limit : Nat}

/-- A bound on the result of applying a region once. -/
structure OutputBound (f : A → B) where
  cap : Envelope
  size : ∀ {m x}, SizeOK m x → SizeOK (cap.eval m 0) (f x)

private theorem resident_of_size {m : Nat} {x : A} (h : SizeOK m x)
    (hr : limit + 1 < m) (hc : count (A := A) < m) : ∃ st, Resident limit m x st := by
  let st : State := ⟨fun i => (fields x).getD i 0, arrays x, [], []⟩
  refine ⟨st, hr, rfl, rfl, rfl, (blocks x).trans_lt hc, h.bounded, h.fits, ?_⟩
  intro i hi
  change (fields x).getD i 0 = _
  simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- Supply both the static layout space and a polynomial work
budget to the actual compiled region's range. -/
def Envelope.forInput (e : Envelope) (extra w C d : Nat) : Envelope where
  eval m _ := e.eval (m + extra) (C * (w * m + 2) ^ d)
  mono := by
    intro m n i j hm _
    exact e.mono (Nat.add_le_add_right hm _)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ hm) _) _))
  covers m _ := (Nat.le_add_right m extra).trans (e.covers _ _)
  small := by
    intro X _ f g hf _
    letI := hf
    apply e.small <;> infer_instance

-- Sketch: Execute the verified region on the in-memory input and
-- retain its postcondition on all local fields and heap cells.
theorem Mobile.outputBound [Formalgo.Code A Nat] [MetricBound A]
    {f : A → B} {time : A → Nat} [ht : Growth time] (c : Mobile p limit)
    (h : p.Solves (fun x y => y = f x) time) : Nonempty (OutputBound f) := by
  obtain ⟨C, d, hcost⟩ := ht.bound
  let extra := limit + count (A := A) + 2
  refine ⟨c.range.forInput extra (width (A := A)) C d, ?_⟩
  intro m x hx
  have hm := MetricBound.bound hx
  have hx' := hx.widen (Nat.le_add_right m extra)
  obtain ⟨st, hst⟩ := resident_of_size (limit := limit) hx'
    (by unfold extra; omega) (by unfold extra; omega)
  obtain ⟨_, k, hrun, rfl, hk⟩ := h x
  obtain ⟨_, _, _, hout, _⟩ := c.sound hrun hst
  apply hout.sizeOK.widen
  apply c.range.mono le_rfl
  exact hk.trans ((hcost x).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right hm _) _)))

end MachineKit.Control
