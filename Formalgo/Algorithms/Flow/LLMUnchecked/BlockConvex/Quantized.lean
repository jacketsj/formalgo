import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.Tape
import BlockFlow.Ipm.Nonlinear.Tape.Installed.Transfer
import BlockFlow.Ipm.Nonlinear.Native.Hierarchy.QuantizedSource

set_option linter.all false

/-! # The public solver using integer split capacities

The hierarchy sees rounded capacities. The numerical problem and
the final certificate still refer to the original data. The two
hierarchies may choose different cuts. -/
namespace Formalgo.Algorithms.BlockConvexFlow

open BlockFlow Ipm.Nonlinear Tape.Installed Native.Hierarchy

variable {I : BlockInstance} {f₀ : Fin I.m → ℝ} {L ε δ : ℝ}

noncomputable def quantizedRun (h : Valid I f₀ L ε δ) (a : ℕ) (bits : List Bool) :
    Option (Ipm.Driver.ExitResult I) × ℕ :=
  if hm : 1 ≤ I.m then
    let r := solveTape (approximationSource (h.problem hm) a) (bits.map Bool.toNat) 0
    (r.1.map (I.restore f₀), r.2)
  else (some ⟨f₀, 0⟩, 0)

private theorem funded {J : BlockInstance} (d : Problem J) (a : ℕ) :
    totalBudget (approximationSource d a) ≤ installedBudget a d := by
  rw [installedBudget_eq]
  exact le_rfl

/-- The original bit budget suffices. Safety holds even on short tapes. -/
theorem quantizedGuarantee (h : Valid I f₀ L ε δ) (a : ℕ) :
    let n := bitBudget h a
    let run := quantizedRun h a
    (fairBits n).toOuterMeasure {bits | (run bits).1 = none} ≤
        ENNReal.ofReal (1 / max 2 (I.R f₀ L ε δ) ^ a) ∧
    ∀ bits : List Bool,
      (run bits).2 ≤ n ∧
      ∀ o, (run bits).1 = some o →
        I.StrictlyFeasible o.flow ∧
        I.objective o.flow ≤ (1 + ε) * I.lowerBound o.flow o.price + δ ∧
        I.lowerBound o.flow o.price ≤ I.OPT ∧
        I.objective o.flow ≤ (1 + ε) * I.OPT + δ := by
  have sound (o : Ipm.Driver.ExitResult I) (hc : I.Certified ε δ o.flow o.price) :=
    And.intro hc.1 (And.intro hc.2
      (And.intro ((BlockInstance.lowerBound_le_dual h.smooth hc.1 o.price).trans
        (Ipm.Certificate.dual_le_OPT I o.price ⟨_,h.start.feasible⟩))
        (hc.sound h.smooth h.relative.1.le).2.2))
  by_cases hm : 1 ≤ I.m
  · simp only [bitBudget,quantizedRun,dif_pos hm,Option.map_eq_none_iff]
    obtain ⟨hp,hw⟩ := transfer (approximationSource (h.problem hm) a) (funded _ a)
    rw [fairBits]
    refine ⟨hp,fun bits => ⟨(hw bits).1,?_⟩⟩
    intro o ho
    obtain ⟨out,hout,rfl⟩ := Option.map_eq_some_iff.mp ho
    exact sound _ (BlockInstance.restore_certified h.start ((hw bits).2 out hout))
  · rw [bitBudget, dif_neg hm]
    constructor
    · simp [quantizedRun,hm]
    intro bits
    rw [quantizedRun, dif_neg hm]
    refine ⟨le_rfl, fun o ho => ?_⟩
    cases Option.some.inj ho
    exact sound ⟨f₀,0⟩ (BlockInstance.empty_certified h.start hm h.relative.1 h.additive)

end Formalgo.Algorithms.BlockConvexFlow
