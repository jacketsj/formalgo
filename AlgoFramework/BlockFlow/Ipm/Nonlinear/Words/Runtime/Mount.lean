import BlockFlow.Ipm.Nonlinear.Words.Runtime.Driver
import BlockFlow.Ipm.Nonlinear.Words.Runtime.LocalBlock

/-! # A common grid for response, correction and final evaluation
The grid is fixed from the call plan independently of the implemented
response. Only the local answer and the F estimates come from the
application. All other trial records use the generic sparse handler.
-/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Ipm.Saddle
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Cap.Stored BlockFlow.Ipm.Nonlinear.Cache.Live

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap k : ℕ}
    (c : Call d q overlap) (hk : BlockWidth I k)

noncomputable def reference := ofCall c k hk (callResponse c) (exact_callApprox c k)

noncomputable def denominator := 2^max (bits c hk) (Correction.bits (reference c hk))

theorem enough : 2^bits c hk ≤ denominator c hk :=
  Nat.pow_le_pow_right (by decide) (le_max_left _ _)

theorem sample : 2^(reference c hk).sampleBits ≤ denominator c hk :=
  Setup.sample_grid ((Nat.pow_le_pow_right (by decide)
    (le_max_right (storedBits c k) (Setup.bits (reference c hk)))).trans (enough c hk))

theorem residual : 2^(reference c hk).primalResidualBits ≤ denominator c hk :=
  (Nat.pow_le_pow_right (by decide)
    (((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_max_right (storedBits c k) (Setup.bits (reference c hk))))).trans (enough c hk)

variable (response : Response c.saddle)
    (slot : LocalBlock.Slots c.saddle) (f : LocalBlock.Oracle) (g : FinalCheck.Provider)

noncomputable def mount (h : GroupedImplementation c k (storedTolerance c k) response) :
    Local c hk where
  n := denominator c hk
  enough := enough c hk
  response := response
  grouped := h
  block := LocalBlock.handler (PriceTable.ofGrid (reference c hk) (denominator c hk))
    (denominator c hk) (LocalBlock.rows c.saddle (denominator c hk) slot) f
  evaluate := g

theorem mount_ready
    (h : GroupedImplementation c k (storedTolerance c k) response)
    (hf : ∀ z i, ∀ a, c.saddle.blk a=i →
      value (denominator c hk) (Storage.read (f z i.val) (slot i a)) =
        storedResponse c (denominator c hk) response
          (observe c.saddle (denominator c hk) z).1
          (observe c.saddle (denominator c hk) z).2 i a)
    (hg : let l := mount c hk response slot f g h
          FinalCheck.FAccurate l.precision l.n l.layout g) :
    (mount c hk response slot f g h).Ready := by
  let l := mount c hk response slot f g h
  have hs : 2^l.trial.sampleBits ≤ l.n := sample c hk
  have hc : 2^Correction.bits l.trial ≤ l.n :=
    Nat.pow_le_pow_right (by decide) (le_max_right (bits c hk) (Correction.bits (reference c hk)))
  refine ⟨?_,hg⟩
  exact LocalBlock.ready l.trial hs hc (Setup.config hs) (PriceTable.ofGrid_rep l.trial l.n)
    (slot := slot) (f := f) (fun z _ _ => hf z)

end BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup
