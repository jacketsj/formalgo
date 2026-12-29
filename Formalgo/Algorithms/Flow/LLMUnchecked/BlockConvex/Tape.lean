import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.Law
import BlockFlow.Ipm.Nonlinear.Tape.Installed.Public

set_option linter.all false

/-! # A deterministic solver with an explicit random tape

The caller can supply the bits. The first component gives the result
and the second gives the number of bits read. This is a bound on
randomness for the local hierarchy and numerical retries.
-/
namespace Formalgo.Algorithms.BlockConvexFlow

open BlockFlow Ipm.Nonlinear Engine Engine.Independent

variable {I : BlockInstance} {f₀ : Fin I.m → ℝ} {L ε δ : ℝ}

noncomputable def fairBits (n : ℕ) : PMF (List Bool) :=
  Gen.tapePMF (Law.uniform Bool) n

theorem fairBits_length {n : ℕ} {bits : List Bool} (h : bits ∈ (fairBits n).support) :
    bits.length = n := Gen.tapePMF_length _ _ h

noncomputable def bitBudget (h : Valid I f₀ L ε δ) (a : ℕ) : ℕ :=
  if hm : 1 ≤ I.m then Tape.Installed.installedBudget a (h.problem hm) else 0

noncomputable def runWithBits (h : Valid I f₀ L ε δ) (a : ℕ) (bits : List Bool) :
    Option (Ipm.Driver.ExitResult I) × ℕ :=
  if hm : 1 ≤ I.m then
    let r := Tape.Installed.installedTape a (h.problem hm) (bits.map Bool.toNat) 0
    (r.1.map (I.restore f₀), r.2)
  else (some ⟨f₀, 0⟩, 0)

theorem runWithBits_count (h : Valid I f₀ L ε δ) (a : ℕ) (bits : List Bool) :
    (runWithBits h a bits).2 ≤ bitBudget h a := by
  unfold runWithBits bitBudget
  split
  next hm =>
    simpa only [zero_add] using
      (Tape.Installed.installedTape_count a (h.problem hm) (bits.map Bool.toNat) 0).2
  next => exact le_rfl

theorem runWithBits_certified (h : Valid I f₀ L ε δ) (a : ℕ) (bits : List Bool)
    {o} (ho : (runWithBits h a bits).1 = some o) :
    I.Certified ε δ o.flow o.price := by
  unfold runWithBits at ho
  split at ho
  next hm =>
    obtain ⟨out,hout,rfl⟩ := Option.map_eq_some_iff.mp ho
    exact BlockInstance.restore_certified h.start
      (Tape.Installed.installedTape_certified a (h.problem hm) _ _ hout)
  next hm =>
    cases Option.some.inj ho
    exact BlockInstance.empty_certified h.start hm h.relative.1 h.additive

/-- Sampling the requested bits implements precisely the output law
used by the application theorems. Additional fair bits do not change it. -/
theorem runWithBits_law (h : Valid I f₀ L ε δ) (a n : ℕ) (hn : bitBudget h a ≤ n) :
    (fairBits n).map (fun bits => (runWithBits h a bits).1) = solve h a := by
  by_cases hm : 1 ≤ I.m
  · rw [bitBudget, dif_pos hm] at hn
    rw [solve, dif_pos hm, ← Tape.Installed.installedTape_boolLaw a (h.problem hm) n hn,
      PMF.map_comp]
    simp only [runWithBits, dif_pos hm, fairBits, Function.comp_def,
      show Tape.boolWord = Bool.toNat from funext Tape.boolWord_eq]
  · simp only [runWithBits, solve, dif_neg hm]
    exact PMF.map_const _ _

theorem runWithBits_failure (h : Valid I f₀ L ε δ) (a n : ℕ) (hn : bitBudget h a ≤ n) :
    (fairBits n).toOuterMeasure {bits | (runWithBits h a bits).1 = none} ≤
      ENNReal.ofReal (1 / max 2 (I.R f₀ L ε δ) ^ a) := by
  have hp := solve_none h a
  rw [← runWithBits_law h a n hn, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply] at hp
  exact hp

/-- Every answer has a certificate, including on the exceptional
tapes. The failure bound holds for independent fair input bits. -/
theorem blockConvexFlowWithBits (h : Valid I f₀ L ε δ) (a : ℕ) :
    let n := bitBudget h a
    let run := runWithBits h a
    (fairBits n).toOuterMeasure {bits | (run bits).1 = none} ≤
        ENNReal.ofReal (1 / max 2 (I.R f₀ L ε δ) ^ a) ∧
    ∀ bits : List Bool, bits.length = n →
      (run bits).2 ≤ n ∧
      ∀ o, (run bits).1 = some o →
        I.StrictlyFeasible o.flow ∧
        I.objective o.flow ≤ (1 + ε) * I.lowerBound o.flow o.price + δ ∧
        I.lowerBound o.flow o.price ≤ I.OPT ∧
        I.objective o.flow ≤ (1 + ε) * I.OPT + δ := by
  refine ⟨runWithBits_failure h a _ le_rfl, fun bits _ =>
    ⟨runWithBits_count h a bits, fun o ho => ?_⟩⟩
  have hc := runWithBits_certified h a bits ho
  have hd := Ipm.Certificate.dual_le_OPT I o.price ⟨_, h.start.feasible⟩
  exact ⟨hc.1, hc.2, (BlockInstance.lowerBound_le_dual h.smooth hc.1 o.price).trans hd,
    (hc.sound h.smooth h.relative.1.le).2.2⟩

end Formalgo.Algorithms.BlockConvexFlow
