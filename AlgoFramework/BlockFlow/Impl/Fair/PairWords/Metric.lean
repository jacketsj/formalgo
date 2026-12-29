import BlockFlow.Impl.Fair.PairWords.PackedExact

/-! # Bound the entire pair input, including all control fields -/

namespace BlockFlow.Impl.Fair.PairWords.Packed
open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Gen.BinaryRounding

variable {n m L w l r v : ℕ} {p : Data n m L}

open Formalgo Formalgo.Lib.IR MachineKit.Control

theorem length (p : Data n m L) :
    (words (input p)).length = Front.inputLength p.outer + 1 := by
  rw [← Front.sourceWords_length p.graph p.outer p.ε p.q p.N]
  have hn (i : ℕ) : (words i).length = 1 := rfl
  simp only [input,ForestWords.pair_length,hn]
  omega

variable (h : Valid p l w l r v)
include h

theorem total_le :
    total work (input p) ≤ budget p l v + (Front.inputLength p.outer + 1) + 1 := by
  rw [total,length]
  exact Nat.add_le_add_right (Nat.add_le_add_right (work_le h) _) _

theorem metric (hL : L ≤ 2^p.W) (hv : p.rows.vertexSize ≤ 2^p.W)
    (he : p.rows.edgeSize ≤ 2^p.W) :
    inputMetric (input p) ≤ 2^(p.W+6) := by
  have hf := Front.source_metric_le p.graph p.outer p.ε p.q p.N h.ε h.q h.count
    h.params h.init h.outer hL hv he
  let x := Front.sourceInput p.graph p.outer p.ε p.q p.N
  have fx : WordMetric.Fits (2^(p.W+6)) x :=
    fun i hi => (WordMetric.fits_metric x i hi).trans hf
  have hs : 4*p.B+6 ≤ p.W := h.outer.space
  have hb := h.params
  have hl : 2^l ≤ 2^(p.W+6) := Nat.pow_le_pow_right (by decide) (by omega)
  apply WordMetric.metric_le
  · obtain ⟨hg,hx⟩ := (WordMetric.prod_iff _ _ _).mp fx
    obtain ⟨ht,hx⟩ := (WordMetric.prod_iff _ _ _).mp hx
    obtain ⟨hc,hx⟩ := (WordMetric.prod_iff _ _ _).mp hx
    have hp := ((WordMetric.prod_iff _ _ _).mp hx).1
    exact WordMetric.prod hg (WordMetric.prod ht (WordMetric.prod hc (WordMetric.prod hp
      (WordMetric.prod (WordMetric.nat (h.grid.2.trans hl))
        (WordMetric.prod (WordMetric.nat (Nat.pow_le_pow_right (by decide) (by omega)))
        (WordMetric.prod (WordMetric.nat (Nat.pow_le_pow_right (by decide) (by omega)))
        (WordMetric.prod (WordMetric.nat (h.outer.rounds.trans hl))
          (WordMetric.nat (h.rounds.trans hl)))))))))
  · have hm : m ≤ 2^p.W := h.outer.edges.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have one : 1 ≤ 2^p.W := Nat.pow_pos (by decide)
    change (words _).length ≤ _
    rw [length,Front.inputLength,pow_add]
    change 5*m+4*L+p.rows.vertexSize+p.rows.edgeSize+23+1 ≤ _
    omega

end BlockFlow.Impl.Fair.PairWords.Packed
