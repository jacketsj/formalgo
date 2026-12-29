import Engine.NativeRealIndexedStorage
import Engine.CodeFragmentUntil

/-!
# Natural quotient state for native real arithmetic

The natural integer division routine keeps its two integer-valued
operands, the current dyadic place, and the quotient accumulator in
real cells. A separate temporary product and comparison flag fit in
one fixed eight-cell region. The arithmetic specification uses
naturals only to prove integer-valued intermediate states.
-/
namespace Engine.NativeReal.Quotient
open Formalgo

/-- Every temporary used by the routine belongs to this region. -/
def reserved (r a : Nat) : Prop := r ≤ a ∧ a < r+8

/-- The six live registers, with the dyadic place supplied as a
natural power of two and two exact field constants. -/
structure Frame (r d b q z : Nat) (t : Memory) : Prop where
  place : t.read r = ((2^b:Nat):ℝ)
  divisor : t.read (r+1) = (d:ℝ)
  rem : t.read (r+2) = (z:ℝ)
  quo : t.read (r+3) = (q:ℝ)
  one : t.read (r+4) = 1
  two : t.read (r+5) = 2

/-- The control registers not changed by a product or comparison. -/
theorem Frame.scratch {r d b q z : Nat} {t : Memory} (h : Frame r d b q z t)
    (j : Nat) (hj : 6 ≤ j) (v : ℝ) : Frame r d b q z (t.write (r+j) v) where
  place := by simpa [Tape.write,show j ≠ 0 by omega] using h.place
  divisor := by simpa [Tape.write,show 1 ≠ j by omega] using h.divisor
  rem := by simpa [Tape.write,show 2 ≠ j by omega] using h.rem
  quo := by simpa [Tape.write,show 3 ≠ j by omega] using h.quo
  one := by simpa [Tape.write,show 4 ≠ j by omega] using h.one
  two := by simpa [Tape.write,show 5 ≠ j by omega] using h.two

-- Sketch: Replacing the place leaves all other live registers intact.
theorem Frame.setPlace {r d b q z : Nat} {t : Memory} (h : Frame r d b q z t)
    (b' : Nat) : Frame r d b' q z (t.write r ((2^b':Nat):ℝ)) where
  place := by simp [Tape.write]
  divisor := by simpa [Tape.write,show r+1 ≠ r by omega] using h.divisor
  rem := by simpa [Tape.write,show r+2 ≠ r by omega] using h.rem
  quo := by simpa [Tape.write,show r+3 ≠ r by omega] using h.quo
  one := by simpa [Tape.write,show r+4 ≠ r by omega] using h.one
  two := by simpa [Tape.write,show r+5 ≠ r by omega] using h.two

-- Sketch: Only the remainder and then quotient registers change.
theorem Frame.setValues {r d b q z : Nat} {t : Memory} (h : Frame r d b q z t)
    (q' z' : Nat) : Frame r d b q' z' ((t.write (r+2) (z':ℝ)).write (r+3) (q':ℝ)) where
  place := by simpa [Tape.write,show r ≠ r+2 by omega,show r ≠ r+3 by omega] using h.place
  divisor := by simpa [Tape.write,show r+1 ≠ r+2 by omega,show r+1 ≠ r+3 by omega] using h.divisor
  rem := by simp [Tape.write,show r+2 ≠ r+3 by omega]
  quo := by simp [Tape.write]
  one := by simpa [Tape.write,show r+4 ≠ r+2 by omega,show r+4 ≠ r+3 by omega] using h.one
  two := by simpa [Tape.write,show r+5 ≠ r+2 by omega,show r+5 ≠ r+3 by omega] using h.two

-- Sketch: Every designated control position lies within the
-- reserved interval, so its write preserves every external cell.
theorem reserved_write (r j : Nat) (hj : j < 8) (t : Memory) (v : ℝ) :
    PreservesOutside t (t.write (r+j) v) (reserved r) :=
  (PreservesOutside.write t _ _).mono (by intro a h; subst a; unfold reserved; omega)

-- Sketch: Reuse the frame law at each sequential step whose
-- permitted write set is the same scratch interval.
theorem reserved_trans {r : Nat} {t u v : Memory}
    (h₁ : PreservesOutside t u (reserved r)) (h₂ : PreservesOutside u v (reserved r)) :
    PreservesOutside t v (reserved r) :=
  fun a ha => (h₂ a ha).trans (h₁ a ha)

/-- Compute the current scaled divisor and its comparison with z. -/
def probe (r : Nat) : Code :=
  (binary .mul (r+6) r (r+1)).thenDo (binary .less (r+7) (r+2) (r+6))

-- Sketch: The exact product and comparison are two native requests.
-- Their assigned scratch cells preserve the six live registers.
theorem probe_runs {r d b q z : Nat} {t : Memory} (h : Frame r d b q z t) :
    ∃ u, (probe r).Runs sem t u 2 ∧ Frame r d b q z u ∧
      u.read (r+6) = ((2^b*d:Nat):ℝ) ∧
      u.read (r+7) = (if z < 2^b*d then 1 else 0) ∧
      PreservesOutside t u (reserved r) := by
  let t₁ := t.write (r+6) ((2^b*d:Nat):ℝ)
  have h₁ : (binary .mul (r+6) r (r+1)).Runs sem t t₁ 1 := by
    simpa [t₁,h.place,h.divisor,evalOp,Nat.cast_mul] using binary_runs t .mul (r+6) r (r+1)
  have hf := h.scratch 6 (by decide) (((2^b*d:Nat):ℝ))
  have hp : t₁.read (r+6) = ((2^b*d:Nat):ℝ) := by simp [t₁,Tape.write]
  let u := t₁.write (r+7) (if z < 2^b*d then 1 else 0)
  have h₂ : (binary .less (r+7) (r+2) (r+6)).Runs sem t₁ u 1 := by
    have hv : evalOp .less (t₁.read (r+2)) (t₁.read (r+6)) = (if z < 2^b*d then 1 else 0) := by
      rw [hf.rem,hp]
      simp only [evalOp]
      by_cases hlt : z < 2^b*d
      · have hh : (z:ℝ) < ((2^b*d:Nat):ℝ) := by exact_mod_cast hlt
        simp only [if_pos hlt,if_pos hh]
      · have hh : ¬(z:ℝ) < ((2^b*d:Nat):ℝ) := by exact_mod_cast hlt
        simp only [if_neg hlt,if_neg hh]
    simpa only [u,hv] using binary_runs t₁ .less (r+7) (r+2) (r+6)
  refine ⟨u,h₁.thenDo h₂,hf.scratch 7 (by decide) _,?_,?_,?_⟩
  · simp [u,t₁,Tape.write,show r+6 ≠ r+7 by omega]
  · simp [u,Tape.write]
  · exact reserved_trans (reserved_write r 6 (by decide) t _) (reserved_write r 7 (by decide) t₁ _)

end Engine.NativeReal.Quotient
