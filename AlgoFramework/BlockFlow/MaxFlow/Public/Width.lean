import BlockFlow.MaxFlow.Public.Work
import BlockFlow.MaxFlow.Public.Interpret
import BlockFlow.MaxFlow.Bridge.WideDensity

/-! # Physical width on ordinary inputs

A standard input stores just the graph and a binary list.
For any near-linear tape budget the TD selector therefore uses
logarithmic words, regardless of the program run on that input.
-/
namespace BlockFlow.MaxFlow.Public
open Formalgo Formalgo.Lib.IR Formalgo.Algorithms.MaxFlow Engine

private theorem envelope (C d m v : ℕ) (hm : m+1 ≤ 2^v) :
    (m+1)*(C*(v+1)^d) ≤ 2^((C+d+1)*(v+1)) := by
  calc
    _ ≤ 2^v * (2^C * (2^(v+1))^d) :=
      Nat.mul_le_mul hm (Nat.mul_le_mul Nat.lt_two_pow_self.le
        (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
    _ = 2^(v+(C+(v+1)*d)) := by rw [← pow_mul,← pow_add,← pow_add]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      simp only [Nat.add_mul,Nat.one_mul]
      rw [Nat.mul_comm d (v+1),Nat.mul_add C,Nat.mul_one]
      simp only [Nat.add_mul,Nat.one_mul]
      omega

-- Sketch: The graph portion and bit count fit an exponential of
-- the public input scale. Double it twice to include both headers.
theorem metric {r : Network → ℕ} {C d : ℕ} (hr : ∀ G, r G ≤ G.time C d) (x : Trial r) :
    inputMetric x ≤ 2^((C+d+3)*x.graph.bits) := by
  let P := instanceOf x.graph
  let v := Pack.labelBits P
  let u := (C+d+1)*(v+1)
  let xs := List.ofFn x.bits
  have he : P.m+1 ≤ 2^v := (Input.Resource.edges_pow P).trans
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have ht : xs.length ≤ 2^u := by
    rw [show xs.length = r x.graph from List.length_ofFn]
    exact (hr x.graph).trans (envelope C d _ v he)
  have hv : v ≤ u := by unfold u; rw [Nat.add_mul]; omega
  have hg := (Pack.graph_metric P).trans (Nat.pow_le_pow_right (by decide) hv)
  have hlen := length_le_inputMetric (Check.graph P)
  change (MachineKit.Control.words (Check.graph P)).length ≤ _ at hlen
  rw [Pack.graph_length,Pack.count_graph] at hlen
  have ha : 2^u+2^u+1 ≤ 2^((C+d+3)*(v+1)) := by
    have h : u+2 ≤ (C+d+3)*(v+1) := by
      unfold u
      rw [Nat.add_mul (C+d) 3,Nat.add_mul (C+d) 1]
      omega
    apply le_trans _ (Nat.pow_le_pow_right (by decide) h)
    rw [pow_add]
    have : 0 < 2^u := by positivity
    omega
  change inputMetric (raw P xs) ≤ 2^((C+d+3)*(v+1))
  apply WordMetric.metric_le
  · apply WordMetric.prod
    · exact fun w hw => ((WordMetric.fits_metric _ w hw).trans hg).trans (by omega)
    · apply WordMetric.list (by rw [List.length_map]; omega)
      intro k hk
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hk
      exact WordMetric.nat (by omega)
  · change (MachineKit.Control.words (raw P xs)).length ≤ _
    rw [raw_length]
    omega

theorem width {r : Network → ℕ} {C d : ℕ} (hr : ∀ G, r G ≤ G.time C d)
    {pc : Type} [Fintype pc] (m : TDAlgorithm Check.Instruction pc (Trial r) Output)
    {scale : ℕ} (hbits : ∀ z, m.wordBits z ≤ scale * TDMachine.logInputSize z) :
    ∃ B : ℕ, ∀ x, m.wordSize x ≤ B*x.graph.bits := by
  refine ⟨m.width+scale*(C+d+3+1),fun x => ?_⟩
  exact (WordMetric.wordSize_le m hbits _ (metric hr x)).trans
    (WordFlow.selector_scale _ _ _ (Pack.labelBits (instanceOf x.graph)))

end BlockFlow.MaxFlow.Public
