import BlockFlow.Impl.Fair.IterationTime

/-! # Input word bound on the outer residual machine -/

namespace BlockFlow.Impl.Fair.IterationWords
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen StepWords
open Formalgo Formalgo.Lib.IR CMGPrep.EndpointCells
open BlockFlow.Impl.Finite.RationalService (width_fits)

variable {n m L D d w l r j : ℕ} {p : Data n m L} {a : IterationData ℚ n m}

theorem metric (h : Room p a D d w l j) (v : Valid p l r)
    (hL : L ≤ 2^p.W) (hv : p.rows.vertexSize ≤ 2^p.W) (he : p.rows.edgeSize ≤ 2^p.W)
    (ha : a.count ≤ 2^p.W) (hj : j ≤ 2^p.W) :
    inputMetric (input p a j) ≤ 2^(p.W+6) := by
  have hs := v.solver
  simp only [RoutingWords.wordBits,Trace.responseBits] at hs
  have ht : p.B+1+Trace.errBits l p.B+1 ≤ p.W := by omega
  have hg := BalanceWords.endpoint_width
    (v.grid.mul (show GridSize 1 2 by constructor <;> decide)) v.edges ht
  unfold Trace.errBits at ht
  have hl : 2^l ≤ 2^p.W := Nat.pow_le_pow_right (by decide) (by omega)
  have hn := v.vertices.trans hl
  have hm := v.edges.trans hl
  have hd := h.denominator
  have hx := h.magnitude
  have hi (i : Fin n) := WordMetric.nat (i.isLt.le.trans hn)
  have hr {q : ℚ} (hq : GridValue D w q) : WordMetric.Fits (2^p.W) (encode q) :=
    WordMetric.ratio (width_fits ((hq.width h.grid).mono (by omega : d+w+1 ≤ p.W))) le_rfl
  have hq {q : ℚ} (hq : RatWidth p.B q) : WordMetric.Fits (2^p.W) (encode q) :=
    WordMetric.ratio (width_fits (hq.mono (by omega : p.B ≤ p.W))) le_rfl
  have hb : p.D*2 ≤ 2^p.W :=
    (v.grid.mul (show GridSize 1 2 by constructor <;> decide)).2.trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hc : WordMetric.Fits (2^p.W) p.config :=
    WordMetric.prod (hq v.eta) (WordMetric.prod (WordMetric.nat (v.rounds.trans hl))
      (WordMetric.prod (WordMetric.nat (Nat.pow_le_pow_right (by decide) hg))
        (WordMetric.prod (WordMetric.nat hb) (WordMetric.prod (hi p.s) (hi p.t)))))
  have one : 1 ≤ 2^p.W := Nat.pow_pos (by decide)
  have hp : WordMetric.Fits (2^p.W) (input p a j) := by
    refine WordMetric.prod (WordMetric.prod ?_ ?_)
      (WordMetric.prod (WordMetric.nat hj) (WordMetric.nat (Nat.zero_le _)))
    · exact WordMetric.prod (WordMetric.nat le_rfl) (WordMetric.prod (hq v.theta)
        (WordMetric.prod (WordMetric.prod (DynamicRoute.mask_fits a.cut hn one)
          (WordMetric.ofFn hm (fun i => WordMetric.prod (hi (p.graph.tail i)) (hi (p.graph.head i)))))
          (WordMetric.prod (WordMetric.ofFn hm (fun i => hr (h.capacity i)))
            (WordMetric.ofFn hm (fun i => hr (h.state.1 i))))))
    · exact WordMetric.prod
        (WordMetric.prod hc (DynamicRoute.tables_fit p.graph p.rows a.cut hn hm hL hv he))
        (WordMetric.prod (hr h.state.2) (WordMetric.nat ha))
  apply WordMetric.metric_le
  · exact fun i hi' => (hp i hi').trans (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [input_length,length,pow_add]
    omega

end BlockFlow.Impl.Fair.IterationWords
