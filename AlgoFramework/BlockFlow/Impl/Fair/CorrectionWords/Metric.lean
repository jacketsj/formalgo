import BlockFlow.Impl.Fair.CorrectionWords.Time

/-! # The correction input fits the common word bound -/

namespace BlockFlow.Impl.Fair.CorrectionWords.Loop
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open Formalgo Formalgo.Lib.IR CMGPrep.EndpointCells
open BlockFlow.Impl.Finite.RationalService (width_fits)

variable {n m L D d w l r j : ℕ} {p : Data n m L} {a : Point n m}

theorem metric (h : Room p a D d w l j) (v : Valid p l r)
    (hL : L ≤ 2^p.W) (hv : p.rows.vertexSize ≤ 2^p.W) (he : p.rows.edgeSize ≤ 2^p.W)
    (hj : j ≤ 2^p.W) :
    inputMetric (p.start a j) ≤ 2^(p.W+6) := by
  have hs := v.space
  obtain ⟨hd,hw⟩ := h.room
  have hg := BalanceWords.endpoint_width v.grid v.edges
    (w := p.B) (W := p.W) (by unfold Trace.errBits; omega)
  have hl : 2^l ≤ 2^p.W := Nat.pow_le_pow_right (by decide) (by omega)
  have hn := v.vertices.trans hl
  have hm := v.edges.trans hl
  have hi (i : Fin n) := WordMetric.nat (i.isLt.le.trans hn)
  have hr {q : ℚ} (hq : GridValue D w q) : WordMetric.Fits (2^p.W) (encode q) :=
    WordMetric.ratio (width_fits ((hq.width h.grid).mono (by omega : d+w+1 ≤ p.W))) le_rfl
  have hq := WordMetric.ratio (width_fits (v.eta.mono (by omega : p.B ≤ p.W))) le_rfl
  have hb : p.D ≤ 2^p.W := v.grid.2.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hc : WordMetric.Fits (2^p.W) p.config :=
    WordMetric.prod hq (WordMetric.prod (WordMetric.nat (v.rounds.trans hl))
      (WordMetric.prod (WordMetric.nat le_rfl)
        (WordMetric.prod (WordMetric.nat (Nat.pow_le_pow_right (by decide) hg))
          (WordMetric.nat hb))))
  have one : 1 ≤ 2^p.W := Nat.pow_pos (by decide)
  have hp : WordMetric.Fits (2^p.W) (p.start a j) := by
    refine WordMetric.prod (WordMetric.prod ?_ ?_)
      (WordMetric.prod (WordMetric.nat hj) (WordMetric.nat (Nat.zero_le _)))
    · exact WordMetric.prod (WordMetric.prod
        (WordMetric.prod (DynamicRoute.mask_fits (Data.mask n) hn one)
          (WordMetric.ofFn hm (fun i => WordMetric.prod (hi (p.G.tail i)) (hi (p.G.head i)))))
        (DynamicRoute.tables_fit p.G p.rows (Data.mask n) hn hm hL hv he))
        (WordMetric.ofFn hn (fun i => hr (h.demand i)))
    · exact WordMetric.prod (WordMetric.ofFn hm (fun i => hr (h.scaled.cap i)))
        (WordMetric.prod hc (WordMetric.prod (hr h.scaled.factor)
          (WordMetric.ofFn hm (fun i => hr (h.total i)))))
  apply WordMetric.metric_le
  · exact fun i hi' => (hp i hi').trans (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [input_length,length,pow_add]
    omega

end BlockFlow.Impl.Fair.CorrectionWords.Loop
