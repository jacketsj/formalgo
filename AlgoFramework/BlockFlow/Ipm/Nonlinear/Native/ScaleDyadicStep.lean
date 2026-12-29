import Engine.NativeRealIndexLoop
import BlockFlow.Ipm.Nonlinear.Parameters.DyadicMath

/-! # Runtime dyadic doubling in native real RAM cells

A five-cell control block holds the natural exponent, its power of
two, zero, one and the comparison flag. The scalar input is read
from a separate preserved cell. Each body doubles the power,
increments the exponent and refreshes the actual comparison.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Scale.Doubling

open Engine NativeReal Formalgo

/-- The only cells written by the initialization and repeated body. -/
def region (r i : ℕ) : Prop := r ≤ i ∧ i < r+5

def init (r input : ℕ) : Code :=
  ((((constant r 0).thenDo (constant (r+1) 1)).thenDo (constant (r+2) 0)).thenDo
    (constant (r+3) 1)).thenDo (binary .less (r+4) (r+1) input)

def body (r input : ℕ) : Code :=
  ((binary .add (r+1) (r+1) (r+1)).thenDo (binary .add r r (r+3))).thenDo
    (binary .less (r+4) (r+1) input)

structure State (r input : ℕ) (x : ℝ) (j : ℕ) (t : Memory) : Prop where
  source : t.read input = x
  exponent : t.read r = (j : ℝ)
  power : t.read (r+1) = (2 : ℝ)^j
  zero : t.read (r+2) = 0
  one : t.read (r+3) = 1
  flag : t.read (r+4) = evalOp .less ((2:ℝ)^j) x

variable {r input : ℕ} {x : ℝ} {t : Memory}

-- Sketch: Construct the five cells using four literal writes and
-- the native less instruction. The source cell is outside them.
theorem init_runs (hsep : ¬region r input) (hx : t.read input = x) :
    ∃ u, (init r input).Runs sem t u 5 ∧ State r input x 0 u ∧
      PreservesOutside t u (region r) := by
  let t₁ := t.write r 0
  let t₂ := t₁.write (r+1) 1
  let t₃ := t₂.write (r+2) 0
  let t₄ := t₃.write (r+3) 1
  have hsource : t₄.read input = x := by
    unfold region at hsep
    simp [t₄,t₃,t₂,t₁,Tape.write,hx,show input ≠ r by omega,
      show input ≠ r+1 by omega,show input ≠ r+2 by omega,show input ≠ r+3 by omega]
  have hp : t₄.read (r+1) = 1 := by simp [t₄,t₃,t₂,t₁,Tape.write]
  let u := t₄.write (r+4) (evalOp .less 1 x)
  have hlast : (binary .less (r+4) (r+1) input).Runs sem t₄ u 1 := by
    simpa [u,hp,hsource] using binary_runs t₄ .less (r+4) (r+1) input
  refine ⟨u,((((constant_runs t r 0).thenDo (constant_runs t₁ (r+1) 1)).thenDo
    (constant_runs t₂ (r+2) 0)).thenDo (constant_runs t₃ (r+3) 1)).thenDo hlast,?_,?_⟩
  · constructor
    · unfold region at hsep
      simp [u,Tape.write,hsource,show input ≠ r+4 by omega]
    · simp [u,t₄,t₃,t₂,t₁,Tape.write]
    · simp [u,t₄,t₃,t₂,t₁,Tape.write]
    · simp [u,t₄,t₃,t₂,t₁,Tape.write]
    · simp [u,t₄,t₃,t₂,t₁,Tape.write]
    · simp [u,Tape.write]
  · intro j hj
    unfold region at hj
    simp [u,t₄,t₃,t₂,t₁,Tape.write,show j ≠ r by omega,show j ≠ r+1 by omega,
      show j ≠ r+2 by omega,show j ≠ r+3 by omega,show j ≠ r+4 by omega]

-- Sketch: Doubling gives the next exact power, incrementing gives
-- the next natural exponent, and the new comparison reflects the
-- unchanged physical input scalar. No computed bound is used by code.
theorem State.advance {j : ℕ} (h : State r input x j t) (hsep : ¬region r input) :
    ∃ u, (body r input).Runs sem t u 3 ∧ State r input x (j+1) u ∧
      PreservesOutside t u (region r) := by
  let t₁ := t.write (r+1) ((2:ℝ)^(j+1))
  have hd : (binary .add (r+1) (r+1) (r+1)).Runs sem t t₁ 1 := by
    have he : (2:ℝ)^j+(2:ℝ)^j=(2:ℝ)^(j+1) := by rw [pow_succ]; ring
    simpa [t₁,evalOp,h.power,he] using binary_runs t .add (r+1) (r+1) (r+1)
  let t₂ := t₁.write r ((j+1:ℕ):ℝ)
  have hj : (binary .add r r (r+3)).Runs sem t₁ t₂ 1 := by
    simpa [t₂,t₁,Tape.write,evalOp,h.exponent,h.one] using binary_runs t₁ .add r r (r+3)
  have hp : t₂.read (r+1) = (2:ℝ)^(j+1) := by simp [t₂,t₁,Tape.write]
  have hs : t₂.read input = x := by
    unfold region at hsep
    simp [t₂,t₁,Tape.write,h.source,show input ≠ r by omega,show input ≠ r+1 by omega]
  let u := t₂.write (r+4) (evalOp .less ((2:ℝ)^(j+1)) x)
  have hlast : (binary .less (r+4) (r+1) input).Runs sem t₂ u 1 := by
    simpa [u,hp,hs] using binary_runs t₂ .less (r+4) (r+1) input
  refine ⟨u,(hd.thenDo hj).thenDo hlast,?_,?_⟩
  · constructor
    · unfold region at hsep
      simp [u,Tape.write,hs,show input ≠ r+4 by omega]
    · simp [u,t₂,Tape.write]
    · simp [u,Tape.write,hp]
    · simp [u,t₂,t₁,Tape.write,h.zero,show r+2 ≠ r+1 by omega,show r+2 ≠ r+4 by omega]
    · simp [u,t₂,t₁,Tape.write,h.one,show r+3 ≠ r+1 by omega,show r+3 ≠ r+4 by omega]
    · simp [u,Tape.write]
  · intro i hi
    unfold region at hi
    simp [u,t₂,t₁,Tape.write,show i ≠ r by omega,show i ≠ r+1 by omega,
      show i ≠ r+4 by omega]

end BlockFlow.Ipm.Nonlinear.Native.Scale.Doubling
