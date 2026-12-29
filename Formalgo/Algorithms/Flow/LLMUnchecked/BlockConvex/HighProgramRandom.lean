import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.HighProgramWork
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.Randomness

set_option linter.all false

/-! # Aggregate fresh tape lengths

In addition to scalar operations and the number of solver calls,
the mixed method accounts for every requested fair bit. A common
bound comes from the initial search interval and the per-solver
public tape theorem. The result covers adaptive midpoint choices.
-/
namespace Formalgo.Algorithms.BlockConvexFlow.HighProgram

open Engine BlockFlow.Ipm.Nonlinear.Execution.Field

def bitFee : Question → ℕ := Sum.elim (fun _ => 0) id

theorem lift_bits (b : Basic A) : (lift b).Within bitFee 0 := by
  have h : b.Within (fun _ => 0) 0 := by
    induction b with
    | done => exact Method.within_pure _ _
    | call q k ih =>
      intro a
      simpa only [Method.Within,Nat.zero_add] using ih a
  exact h.link _ (fun q => Method.within_ask (.inl q) bitFee)

end Formalgo.Algorithms.BlockConvexFlow.HighProgram

namespace Formalgo.Algorithms.BlockConvexFlow.PowerInput

open BlockFlow BlockFlow.Applications Scaling Scaling.Piecewise Engine Gen
open HighProgram Ipm.Nonlinear.Execution.Field

variable {n m J K : ℕ} {N : Network n m} {P : Partition m J K}
    {F : BaseFamily P} {p : ℕ} {L ε : ℝ}
variable (x : PowerInput N F p L ε) (c : Services.BaseCosts F) {T : ℕ}
    (hc : ∀ u, c.Priced u T)

theorem trialM_bits (a : ℕ) {r : ℝ} (hr : 0 < r) :
    (x.trialM c hc a hr).Within bitFee (bitBudget (x.valid hr) a) := by
  unfold trialM
  refine (Method.within_ask (R := HighProgram.Reply)
    (.inr (bitBudget (x.valid hr) a)) bitFee).bind (m := 0) ?_
  intro bits
  split
  · exact (lift_bits _).bind (m := 0) (fun _ => Method.within_pure _ _)
  · exact Method.within_pure _ _

theorem stepM_bits (a : ℕ) {lower upper : ℝ} (hl : 0 < lower)
    (s : SearchState (m := m) lower upper) (B : ℕ)
    (hb : ∀ r (hr : 0 < r), lower / 2 ≤ r → bitBudget (x.valid hr) a ≤ B) :
    (x.stepM c hc a hl s).Within bitFee B := by
  unfold stepM
  refine ((lift_bits (midM s.val)).bind (m := B) ?_).mono (by omega)
  intro r
  have h : lower/2 ≤ r.val := r.property.symm ▸ (mid_range s.property).1
  exact ((x.trialM_bits c hc a _).mono (hb r.val _ h)).bind (m := 0) fun f =>
    (lift_bits _).bind (m := 0) (fun _ => Method.within_pure _ _)

theorem loopM_bits (a : ℕ) {lower upper : ℝ} (hl : 0 < lower) (k : ℕ)
    (s : SearchState (m := m) lower upper) (B : ℕ)
    (hb : ∀ r (hr : 0 < r), lower / 2 ≤ r → bitBudget (x.valid hr) a ≤ B) :
    (x.loopM c hc a hl k s).Within bitFee (k*B) := by
  induction k generalizing s with
  | zero => exact Method.within_pure _ _
  | succ k ih =>
    rw [loopM,Nat.succ_mul,Nat.add_comm]
    exact (x.stepM_bits c hc a hl s B hb).bind ih

theorem startM_bits (a : ℕ) {lower upper : ℝ} (hl : 0 < lower) (hu : lower ≤ upper)
    (B : ℕ) (hb : ∀ r (hr : 0 < r), lower / 2 ≤ r → bitBudget (x.valid hr) a ≤ B) :
    (x.startM c hc a hl hu).Within bitFee (2*B) := by
  unfold startM
  rw [two_mul]
  refine ((lift_bits (lowerM lower)).bind (m := B+B) ?_).mono (by omega)
  intro l
  refine ((lift_bits (upperM upper)).bind (m := B+B) ?_).mono (by omega)
  intro u
  refine ((x.trialM_bits c hc a _).mono (hb l.val _ (by rw [l.property]))).bind (m := B) ?_
  intro f
  exact ((x.trialM_bits c hc a _).mono (hb u.val _ (by rw [u.property]; linarith))).bind
    (m := 0) (fun _ => Method.within_pure _ _)

-- Sketch: Every midpoint uses one freshly requested tape, with the
-- same common length allowance as both initial endpoint tapes.
theorem fixedProgram_bits {lower upper : ℝ} (a : ℕ) (hl : 0 < lower) (hu : lower ≤ upper)
    (B : ℕ) (hb : ∀ r (hr : 0 < r), lower / 2 ≤ r →
      bitBudget (x.valid hr) a ≤ B) :
    (x.fixedProgram c hc a hl hu).Within bitFee (Search.calls p lower upper * B) := by
  unfold fixedProgram Search.calls
  rw [Nat.add_mul,Nat.add_comm]
  exact (x.startM_bits c hc _ hl hu B hb).bind fun s =>
    (x.loopM_bits c hc _ hl _ s B hb).bind (m := 0) (fun _ => Method.within_pure _ _)

theorem highProgram_bits {lower upper : ℝ} (a : ℕ) (hl : 0 < lower) (hu : lower ≤ upper)
    (B : ℕ) (hb : ∀ r (hr : 0 < r), lower / 2 ≤ r →
      bitBudget (x.valid hr) (searchRisk p lower upper a) ≤ B) :
    (x.highProgram c hc a hl hu).Within bitFee (Search.calls p lower upper * B) :=
  x.fixedProgram_bits c hc (searchRisk p lower upper a) hl hu B hb

noncomputable def searchBitAllowance (C : ℝ) (d : ℕ) (lower : ℝ) : ℕ :=
  let I := Services.baseProblem F N
  ⌊C * m * (max 1 I.arity : ℕ) * (L / Real.sqrt (ε/2)) *
      ((blockFactor I : ℝ)+1) * ((scaleBits (x.searchScale lower) : ℝ)+1)^d⌋₊

/-- The same scale envelope controls the total requested randomness.
The constants are uniform for the amplified risk exponent. -/
theorem fixedProgram_randomness (risk : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ,
      ∀ {n m J K : ℕ} {N : Network n m} {P : Partition m J K}
        {F : BaseFamily P} {p : ℕ} {L ε : ℝ}
        (x : PowerInput N F p L ε) (c : Services.BaseCosts F) (T : ℕ)
        (hc : ∀ u, c.Priced u T) {lower upper : ℝ}
        (hl : 0 < lower) (hu : lower ≤ upper),
        (x.fixedProgram c hc risk hl hu).Within bitFee
          (Search.calls p lower upper * x.searchBitAllowance C d lower) := by
  obtain ⟨C,hC,d,hall⟩ := blockRandomBits risk
  refine ⟨C,hC,d,?_⟩
  intro n m J K N P F p L ε x c T hc lower upper hl hu
  refine x.fixedProgram_bits c hc risk hl hu _ ?_
  intro r hr hlo
  have hb : scaleBits (max 2 ((F.problem N p r hr).R x.start L (ε/2) (ε/16))) ≤
      scaleBits (x.searchScale lower) :=
    (Ipm.Nonlinear.Parameters.scaleBits_le_iff _ _).mpr
      ((x.trial_scale_le hl hr hlo).trans (le_dyadicScale _))
  have hpow : ((scaleBits (max 2 ((F.problem N p r hr).R x.start L (ε/2) (ε/16))) : ℝ)+1)^d ≤
      ((scaleBits (x.searchScale lower) : ℝ)+1)^d :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast (Nat.add_le_add_right hb 1)) _
  have h := hall (x.valid hr)
  apply Nat.le_floor
  exact h.trans (mul_le_mul_of_nonneg_left hpow (by positivity [x.relative.1,x.curvature]))

theorem highProgram_randomness (risk : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ,
      ∀ {n m J K : ℕ} {N : Network n m} {P : Partition m J K}
        {F : BaseFamily P} {p : ℕ} {L ε : ℝ}
        (x : PowerInput N F p L ε) (c : Services.BaseCosts F) (T : ℕ)
        (hc : ∀ u, c.Priced u T) {lower upper : ℝ} (a : ℕ)
        (hl : 0 < lower) (hu : lower ≤ upper)
        (_ : searchRisk p lower upper a = risk),
        (x.highProgram c hc a hl hu).Within bitFee
          (Search.calls p lower upper * x.searchBitAllowance C d lower) := by
  obtain ⟨C,hC,d,hall⟩ := fixedProgram_randomness risk
  refine ⟨C,hC,d,?_⟩
  intro n m J K N P F p L ε x c T hc lower upper a hl hu hrisk
  unfold highProgram
  rw [hrisk]
  exact hall x c T hc hl hu

end Formalgo.Algorithms.BlockConvexFlow.PowerInput
