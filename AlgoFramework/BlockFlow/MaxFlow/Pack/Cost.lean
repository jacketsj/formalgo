import BlockFlow.MaxFlow.Pack.Word
import BlockFlow.MaxFlow.Check.Result

/-!
# Normalization time and physical word width

The maximum vertex label enters logarithmically. The arrays are all
sized by the edge count. No input field for an isolated vertex is
required unless it is one of the two terminals.
-/

namespace BlockFlow.MaxFlow.Pack

open Check Engine Engine.Library Formalgo Formalgo.Lib.IR MachineKit.Control

-- Sketch: The three leading scalars and edge-list header use four
-- words. Each edge is a triple of scalars.
theorem graph_length (g : Graph) : (words g).length = 3 * count g + 4 := by
  change ([g.1] ++ ([g.2.1] ++ ([g.2.2.1] ++
    ([g.2.2.2.length] ++ g.2.2.2.flatMap (fun e => [e.1] ++ ([e.2.1] ++ [e.2.2])))))).length = _
  simp [count, List.length_flatMap, Nat.mul_comm]

-- Sketch: Add encoding, radix passes, dictionary scan and rewriting.
theorem total_eq (g : Graph) :
    total work g = (g.1.log2 + 1) * (10 * count g + 28) + 20 * count g + 43 := by
  rw [total, graph_length, work, Compression.work, Radix.work, Radix.bits, len, bound]
  ring

variable (P : Input)

/-- Packed problem logarithm together with the original vertex width. -/
def labelBits := max (P.n.log2 + 1) P.inputBits

-- Sketch: All labels fit the original width. Every capacity is at
-- most the corresponding normalized capacity, and that graph's public
-- metric envelope already covers the edge table and its encoding.
theorem graph_metric : inputMetric (graph P) ≤ 2 ^ labelBits P := by
  have hn : P.n ≤ 2 ^ labelBits P :=
    Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hl : limit P.normalized ≤ 2 ^ labelBits P :=
    (normalized_limit P).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have he : 3 * P.m + 4 ≤ limit P.normalized := by
    unfold limit
    change 3 * P.m + 4 ≤ 4 * P.m + _ + _ + _
    omega
  have hc : P.normalized.capMax ≤ 2 ^ labelBits P := by
    apply le_trans _ hl
    unfold limit
    rw [Nat.add_mul, one_mul]
    omega
  apply WordMetric.metric_le
  · refine WordMetric.prod (WordMetric.nat hn) (WordMetric.prod
      (WordMetric.nat (P.s.isLt.le.trans hn))
      (WordMetric.prod (WordMetric.nat (P.t.isLt.le.trans hn)) ?_))
    apply WordMetric.list
    · rw [List.length_ofFn]
      omega
    · intro e hm
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
      have hcap : P.cap i ≤ P.normalized.cap i := le_max_right 1 _
      exact WordMetric.prod (WordMetric.nat ((P.G.tail i).isLt.le.trans hn))
        (WordMetric.prod (WordMetric.nat ((P.G.head i).isLt.le.trans hn))
          (WordMetric.nat (hcap.trans ((P.normalized.cap_le_capMax i).trans hc))))
  · change (words (graph P)).length ≤ _
    rw [graph_length, count_graph]
    exact he.trans hl

/-- One normalization program with its actual encoding cost and
a word bound covering even isolated labels outside the packed graph. -/
-- Sketch: Specialize the compiler's uniform constants to the complete
-- time formula and apply the input metric theorem to the word selector.
theorem word_normalization :
    ∃ (C : ℕ) (PC : Type) (_ : Fintype PC) (scale : ℕ)
        (a : TDAlgorithm Instruction PC Graph Output),
      Solves a (tdWordRAM MachineKit.Portable.wordArithmetic) ⟨Valid⟩ ∧
      (∀ g : Graph, HaltsWithin a (tdWordRAM MachineKit.Portable.wordArithmetic) g
        (C * ((g.1.log2 + 1) * (10 * count g + 28) + 20 * count g + 43))) ∧
      ∀ Q : Input, a.wordSize (graph Q) ≤ a.width + scale * (labelBits Q + 1) := by
  obtain ⟨C, PC, inst, width, prog, scale, hs, ht⟩ := compiled
  let a : TDAlgorithm Instruction PC Graph Output :=
    ⟨width, prog, fun x => scale * TDMachine.logInputSize x⟩
  refine ⟨C, PC, inst, scale, a, hs, ?_,
    fun Q => WordMetric.wordSize_le a (fun _ => le_rfl) _ (graph_metric Q)⟩
  intro g
  rw [← total_eq]
  exact ht g

end BlockFlow.MaxFlow.Pack
