import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.HighProgram

set_option linter.all false

/-! # Aggregate scalar work and fresh trial count

The trial allowance is uniform on the full initial bracket. Every
midpoint adds its actual three scalar geometry queries and one sparse
acceptance evaluation. The two endpoint solves need four geometry
queries in total, and do not re-evaluate their returned costs.
-/
namespace Formalgo.Algorithms.BlockConvexFlow.PowerInput

open BlockFlow BlockFlow.Applications Scaling Scaling.Piecewise Engine
open HighProgram Ipm.Nonlinear.Execution.Field

variable {n m J K : ℕ} {N : Network n m} {P : Partition m J K}
    {F : BaseFamily P} {p : ℕ} {L ε : ℝ}
variable (x : PowerInput N F p L ε) (c : Services.BaseCosts F) {T : ℕ}
    (hc : ∀ u, c.Priced u T)

theorem loopM_within (a : ℕ) {lower upper : ℝ} (hl : 0 < lower)
    (k : ℕ) (s : SearchState (m := m) lower upper) (A : ℕ)
    (h : ∀ r (hr : 0 < r), lower/2 ≤ r → ∀ bits,
      bits.length = bitBudget (x.valid hr) a →
      (x.trialProgram c hc a hr bits).Within (fun _ => 1) A) :
    (x.loopM c hc a hl k s).Within scalarFee (k*(3 + A + acceptFee m J K p T)) := by
  induction k generalizing s with
  | zero => exact Method.within_pure _ _
  | succ k ih =>
    rw [loopM,Nat.succ_mul,Nat.add_comm]
    exact (x.stepM_within c hc a hl s A h).bind ih

theorem loopM_draw (a : ℕ) {lower upper : ℝ} (hl : 0 < lower)
    (k : ℕ) (s : SearchState (m := m) lower upper) :
    (x.loopM c hc a hl k s).Within drawFee k := by
  induction k generalizing s with
  | zero => exact Method.within_pure _ _
  | succ k ih =>
    rw [loopM,Nat.add_comm k 1]
    exact (x.stepM_draw c hc a hl s).bind ih

/-- Aggregate scalar fee for a uniformly funded trial price A. -/
noncomputable def highFee (m J K p T A : ℕ) (lower upper : ℝ) : ℕ :=
  Search.calls p lower upper * A + 4 + Search.steps p lower upper * (3 + acceptFee m J K p T)

theorem fixedProgram_within {lower upper : ℝ} (a : ℕ) (hl : 0 < lower) (hu : lower ≤ upper)
    (A : ℕ) (h : ∀ r (hr : 0 < r), lower/2 ≤ r → ∀ bits,
      bits.length = bitBudget (x.valid hr) a →
      (x.trialProgram c hc a hr bits).Within (fun _ => 1) A) :
    (x.fixedProgram c hc a hl hu).Within scalarFee (highFee m J K p T A lower upper) := by
  unfold fixedProgram
  refine ((x.startM_within c hc _ hl hu A h).bind
      (m := Search.steps p lower upper * (3+A+acceptFee m J K p T)) (fun s =>
    (x.loopM_within c hc _ hl _ s A h).bind (m := 0) (fun _ => Method.within_pure _ _))).mono ?_
  unfold highFee Search.calls
  ring_nf
  rfl

theorem highProgram_within {lower upper : ℝ} (a : ℕ) (hl : 0 < lower) (hu : lower ≤ upper)
    (A : ℕ) (h : ∀ r (hr : 0 < r), lower/2 ≤ r → ∀ bits,
      bits.length = bitBudget (x.valid hr) (searchRisk p lower upper a) →
      (x.trialProgram c hc (searchRisk p lower upper a) hr bits).Within (fun _ => 1) A) :
    (x.highProgram c hc a hl hu).Within scalarFee (highFee m J K p T A lower upper) :=
  x.fixedProgram_within c hc (searchRisk p lower upper a) hl hu A h

theorem fixedProgram_draw {lower upper : ℝ} (a : ℕ) (hl : 0 < lower) (hu : lower ≤ upper) :
    (x.fixedProgram c hc a hl hu).Within drawFee (Search.calls p lower upper) := by
  unfold fixedProgram Search.calls
  rw [Nat.add_comm]
  exact (x.startM_draw c hc _ hl hu).bind (fun s =>
    (x.loopM_draw c hc _ hl _ s).bind (m := 0) (fun _ => Method.within_pure _ _))

theorem highProgram_draw {lower upper : ℝ} (a : ℕ) (hl : 0 < lower) (hu : lower ≤ upper) :
    (x.highProgram c hc a hl hu).Within drawFee (Search.calls p lower upper) :=
  x.fixedProgram_draw c hc (searchRisk p lower upper a) hl hu

/-- Uniform aggregate allowance for instances with the indicated local
risk exponent. The scale envelope is independent of all tape replies,
and the sole dependence on the number of trial calls is explicit. -/
theorem fixedProgram_work (risk : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ,
      ∀ {n m J K : ℕ} {N : Network n m} {P : Partition m J K}
        {F : BaseFamily P} {p : ℕ} {L ε : ℝ}
        (x : PowerInput N F p L ε) (c : Services.BaseCosts F) (T : ℕ)
        (hc : ∀ u, c.Priced u T) {lower upper : ℝ}
        (hl : 0 < lower) (hu : lower ≤ upper),
        (x.fixedProgram c hc risk hl hu).Within scalarFee
          (highFee m J K p T (x.searchAllowance C d T lower) lower upper) ∧
        (x.fixedProgram c hc risk hl hu).Within drawFee (Search.calls p lower upper) := by
  obtain ⟨C,hC,d,hall⟩ := trialProgram_guarantee risk
  refine ⟨C,hC,d,?_⟩
  intro n m J K N P F p L ε x c T hc lower upper hl hu
  refine ⟨x.fixedProgram_within c hc risk hl hu _ ?_,x.fixedProgram_draw c hc risk hl hu⟩
  intro r hr hlo bits hb
  exact ((hall x c T hc hr).2 bits hb).1.mono (x.trial_allowance_le hC.le d T hl hr hlo)

theorem highProgram_work (risk : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ,
      ∀ {n m J K : ℕ} {N : Network n m} {P : Partition m J K}
        {F : BaseFamily P} {p : ℕ} {L ε : ℝ}
        (x : PowerInput N F p L ε) (c : Services.BaseCosts F) (T : ℕ)
        (hc : ∀ u, c.Priced u T) {lower upper : ℝ} (a : ℕ)
        (hl : 0 < lower) (hu : lower ≤ upper)
        (_ : searchRisk p lower upper a = risk),
        (x.highProgram c hc a hl hu).Within scalarFee
          (highFee m J K p T (x.searchAllowance C d T lower) lower upper) ∧
        (x.highProgram c hc a hl hu).Within drawFee (Search.calls p lower upper) := by
  obtain ⟨C,hC,d,hall⟩ := fixedProgram_work risk
  refine ⟨C,hC,d,?_⟩
  intro n m J K N P F p L ε x c T hc lower upper a hl hu hrisk
  unfold highProgram
  rw [hrisk]
  exact hall x c T hc hl hu

end Formalgo.Algorithms.BlockConvexFlow.PowerInput
