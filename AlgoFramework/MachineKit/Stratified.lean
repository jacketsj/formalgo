import MachineKit.SliceIncrementRules
import MachineKit.IterationBound

/-! A protected portion controls the growth of a live slice, which in
turn controls the growth of the whole state. This gives a polynomial
bound even when one common additive increment cannot be obtained
from the initial cap alone. -/

namespace MachineKit.Control.SliceIncrement
open Engine

theorem drift_step (delta : Envelope) {m k n d : Nat}
    (hk : k + 1 ≤ n) (hd : d ≤ delta.eval m n) :
    (Envelope.stable.drift delta).eval m k + d ≤
      (Envelope.stable.drift delta).eval m n := by
  change m + k * delta.eval m k + d ≤ m + n * delta.eval m n
  have hprev := Nat.mul_le_mul_left k (delta.mono (m := m) (n := m) le_rfl
    (show k ≤ n by omega))
  have htotal := Nat.mul_le_mul_right (delta.eval m n) hk
  rw [Nat.add_mul, Nat.one_mul] at htotal
  omega

/-- Accumulate growth of the live slice against the original protected cap,
and then bound growth of the entire state against that enlarged slice.
Only completed body runs and their work enter the invariant index. -/
def stratified {A : Type} [Layout A] {keep live out : A → A} {p : Kernel A A}
    (slice : SliceIncrement keep live live p) (fixed : Preserves keep keep p)
    (full : Flow live out p) (ka : Protected (id : A → A) keep)
    (la : Protected (id : A → A) live) : CostInvariant p := by
  let C := Envelope.stable.drift slice.delta
  let growth := C.thenDo full.cap
  let D := Envelope.stable.drift growth
  let bound := C.add D
  refine {
    cap := bound
    inv := fun m k x => 1 < m → SizeOK m (keep x) ∧ SizeOK (C.eval m k) (live x) ∧
      SizeOK (bound.eval m k) x
    start := ?_
    step := ?_
    fits := ?_ }
  · intro m x hs hm
    exact ⟨ka.start hm hs, (la.start hm hs).widen (C.covers _ _), hs.widen (bound.covers _ _)⟩
  · intro m k x y j n hi hr hwork hm
    obtain ⟨hkeep, hlive, hwhole⟩ := hi hm
    have hmn := C.covers m k
    have hCn : C.eval m k ≤ C.eval m n := C.mono le_rfl (by omega)
    have hlive' := slice.sound hm hmn hlive hkeep hr
    have hslice : slice.delta.eval m j ≤ slice.delta.eval m n :=
      slice.delta.mono le_rfl (by omega)
    have hC : C.eval m k + slice.delta.eval m j ≤ C.eval m n :=
      drift_step slice.delta (by omega) hslice
    have hwhole' := (full.sound (hm.trans_le hmn) (show C.eval m k ≤ bound.eval m k from
      Nat.le_add_right _ _) hwhole hlive hr).1
    have hfull : full.cap.eval (C.eval m k) j ≤ growth.eval m n :=
      full.cap.mono hCn (by omega)
    have hD : D.eval m k + full.cap.eval (C.eval m k) j ≤ D.eval m n :=
      drift_step growth (by omega) hfull
    refine ⟨fixed hm hkeep hr, hlive'.widen hC, hwhole'.widen ?_⟩
    change C.eval m k + D.eval m k + full.cap.eval (C.eval m k) j ≤
      C.eval m n + D.eval m n
    omega
  · intro m k x hm hi
    exact (hi hm).2.2

end MachineKit.Control.SliceIncrement
