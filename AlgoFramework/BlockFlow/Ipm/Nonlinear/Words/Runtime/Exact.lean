import BlockFlow.Ipm.Nonlinear.Cache.Live.ExactLocal
import BlockFlow.Block.Law

/-! # General stored trials with exact derivative access
This is the mathematical oracle model. The response service uses
the original derivative restricted to one fiber. The final estimate
uses one evaluation of F and rounds each component toward zero.
-/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.Exact
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Rbcd.Budget BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Cache.Live BlockFlow.Ipm.Nonlinear.Cap.Stored
open CallSetup

variable {S : SaddleSystem} {D K : ℕ}

noncomputable def evaluate (S : SaddleSystem) (n : ℕ) : FinalCheck.Provider :=
  fun z => List.ofFn fun a => truncateReal n (S.F (observe S n z).1 a)

theorem accurate (t : Trial S D K) {n : ℕ} (hs : 2^t.sampleBits ≤ n)
    (hp : 2^t.primalResidualBits ≤ n) (a : Layout) :
    FinalCheck.FAccurate (t.grid n hs) n a (evaluate S n) := by
  intro z _ _
  refine ⟨List.length_ofFn,?_⟩
  intro c
  have hn : 0<n := Nat.one_le_two_pow.trans hs
  have hM : 1 ≤ (t.grid n hs).M := by
    have h := (t.grid n hs).cover
    unfold cutoff at h
    linarith [t.initial.one_le]
  have hδ : 1/(n:ℝ)≤5*(t.grid n hs).M*(1/(n:ℝ)) := by
    simpa using mul_le_mul_of_nonneg_right (by linarith : 1 ≤ 5*(t.grid n hs).M)
      (by positivity : 0≤1/(n:ℝ))
  simp only [evaluate,Storage.read,Coordinates.read]
  rw [List.getElem?_eq_getElem (by simp),List.getElem_ofFn,Option.getD_some]
  exact (truncateReal_bound hn _).2.le.trans (hδ.trans (primal_residual_budget_grid t hs hp))

variable {I : BlockInstance} {d : Problem I} {q L : ℝ} {overlap k : ℕ}
    (c : Call d q overlap) (hk : BlockWidth I k) (hc : I.SmoothCosts L)

noncomputable def installed (hc : I.SmoothCosts L) : CallSetup.Local c hk :=
  mount c hk (exactLocal c k) (slots c.saddle)
    (answer c.saddle (denominator c hk) (exactLocal c k))
    (evaluate c.saddle (denominator c hk)) (exactLocal_grouped c hc k hk)

theorem ready : (installed c hk hc).Ready := by
  let l := installed c hk hc
  refine mount_ready c hk _ _ _ _ (exactLocal_grouped c hc k hk) (answer_read c _ _) ?_
  exact accurate l.trial (sample c hk) (residual c hk) l.layout

noncomputable def family (d : Problem I) (hc : I.SmoothCosts L) (a : ℕ) :
    CallSetup.Family d a (Block.width I) where
  provide c := installed c (Block.width _) hc
  ready c := ready c (Block.width _) hc

end BlockFlow.Ipm.Nonlinear.Words.Runtime.Exact
