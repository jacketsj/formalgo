import BlockFlow.Impl.Finite.AttemptSpec

/-!
# Quantitative success for the actual finite acceptance bit

Outside the stopped or large-gap event the residual slack is enough
to make all integer comparisons pass. No residual oracle is invoked.
-/

namespace BlockFlow.Impl.Finite.AttemptSpec

open BlockFlow BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Rbcd.ScalarData
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Driver BlockFlow.Rbcd.SaddleSystem
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Algo Finset Engine.Independent Engine.Stochastic

variable {S : SaddleSystem} {D : ℕ} [NeZero D] (c : AttemptSpec S D)
variable {rs : Fin S.N → ℝ} {vs : Fin S.p → ℝ} {ε ζ : ℝ}

/-- The mathematical process is used only to transfer its tail bound. -/
noncomputable def reference (hn : 0 < c.n) :=
  finiteProcess c.a c.d c.R c.k c.g c.n D c.U c.s c.Bmin c.Bmax hn

-- Sketch: On a regular path the gap bound implies both the stronger
-- residual tolerance and the required half-margin on all denominators.
theorem accepts_of_gap (h : c.Funded rs vs ε ζ) (hn : 0 < c.n) (xs : Tape D)
    (hr : (c.reference hn).stop ((c.reference hn).run xs (zeroState S)) = false)
    (hl : let z := decoded c.n ((c.reference hn).run xs (zeroState S))
          S.lyap rs vs z.1 z.2 ≤ ζ) : c.accepts xs = true := by
  let st := (c.reference hn).run xs (zeroState S)
  have hreg : (∑ i, |(decoded c.n st).1 i|) + ∑ j, |(decoded c.n st).2 j| < cutoff c.U :=
    not_le.mp (of_decide_eq_false hr)
  obtain ⟨hp, hm⟩ := grid_passes_with_slack c.a h.solution h.initial h.row h.one
    h.budget.target h.bounds h.budget.gap.le h.budget.gap_le hreg hl
  obtain ⟨ht, _, hc⟩ := attempt_rep c.a h.rep c.R c.k c.g hn
    (zero_lt_one.trans_le h.positive) (Nat.cast_nonneg c.s)
    c.Bmin c.Bmax c.θ c.η c.τ xs
  rw [accepts, input, hc]
  exact residualCheck_complete c.a h.rep (prepared_rep c.a h.rep c.n).1 ht
    (c.residual h.toSized) c.R c.k c.g c.s c.Bmin c.Bmax hreg hp hm

-- Sketch: Rejection implies the union event already bounded by
-- the stopped-process estimate. Only the final comparison uses a cast.
theorem failure (h : c.Funded rs vs ε ζ) :
    (Law.uniform (Fin D × Fin D)).probability c.K (fun xs => c.accepts xs = false) ≤
      1 / 4 := by
  classical
  obtain ⟨resp, hresp⟩ := h.responses
  have hn := (c.residual h.toSized).grid_pos
  let P := c.reference hn
  let bad (xs : Tape D) := P.stop (P.run xs (zeroState S)) = true ∨
    ζ ≤ S.lyap rs vs (decoded c.n (P.run xs (zeroState S))).1
      (decoded c.n (P.run xs (zeroState S))).2
  have ht := finite_trial_tail c.a h.rep h.scale h.solution h.initial h.upper h.sparse
    h.row h.support h.step h.small h.bounds h.lower h.ceiling h.error h.grid h.limit
    hn h.budget resp hresp
  change ((Law.uniform (Fin D × Fin D)).probability c.K bad : ℝ) ≤ 1 / 4 at ht
  have inc (xs : Tape D) (_ : xs.length = c.K) (hf : c.accepts xs = false) : bad xs := by
    by_contra hb
    have hr : P.stop (P.run xs (zeroState S)) = false :=
      Bool.eq_false_of_not_eq_true fun ht => hb (.inl ht)
    have hg := c.accepts_of_gap h hn xs hr (lt_of_not_ge fun hz => hb (.inr hz)).le
    exact Bool.false_ne_true (hf.symm.trans hg)
  refine ((Law.uniform (Fin D × Fin D)).probability_mono c.K inc).trans ?_
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact ht

end BlockFlow.Impl.Finite.AttemptSpec
