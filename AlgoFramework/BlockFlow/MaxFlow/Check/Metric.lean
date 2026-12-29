import BlockFlow.MaxFlow.Check.Cost
import BlockFlow.MaxFlow.NormalizedWork
import Engine.WordMetric

/-!
# Physical word size for the integral certificate checker

On inputs with bounded numeric fields the encoded words and request
length fit a polynomial in n, m and maximum capacity. On the packed
instance the same input logarithm as for search suffices. Arbitrary
untrusted words are charged in the machine's actual input metric.
-/

namespace BlockFlow.MaxFlow.Check

open Engine Formalgo Formalgo.Lib.IR

variable (P : Input)

/-- Public numerical envelope for well-formed candidates. -/
def limit : ℕ := 4 * P.m + P.n + 7 + (P.m + 1) * (P.capMax + 1)

/-- A simple range condition that does not require conservation or
optimality. Every canonical encoding of an optimal pair satisfies it. -/
def Bounded (y : Candidate) : Prop :=
  Sized P y ∧ y.1 ≤ P.m * P.capMax ∧ (∀ f ∈ y.2.1, f ≤ P.capMax) ∧
    ∀ i ∈ y.2.2, i ≤ 1

-- Sketch: Flow value is bounded by total capacity, and each edge
-- carries at most its own capacity. Marks are zero or one.
theorem bounded_encode {o : P.MaxFlowResult} (h : P.MaxFlowSolved o) :
    Bounded P (encode P o) := by
  refine ⟨sized_encode P o, ?_, ?_, ?_⟩
  · have hu := P.value_le_capSum h.1.1
    rw [h.2.1] at hu
    exact le_trans (show o.value ≤ P.capSum by exact_mod_cast hu) P.capSum_le_mul_capMax
  · intro f hf
    obtain ⟨e, rfl⟩ := List.mem_ofFn.mp hf
    exact (h.1.1.1 e).trans (P.cap_le_capMax e)
  · intro i hi
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hi
    split <;> decide

-- Sketch: Check the graph fields, each candidate table and the
-- encoding length independently. List headers count as words.
theorem metric_le {y : Candidate} (h : Bounded P y) :
    inputMetric (graph P, y) ≤ limit P := by
  have hm : P.m ≤ limit P := by unfold limit; omega
  have hn : P.n ≤ limit P := by unfold limit; omega
  have hcap : P.capMax ≤ limit P := by
    unfold limit
    rw [Nat.add_mul, one_mul]
    omega
  have hval : P.m * P.capMax ≤ limit P := by
    unfold limit
    rw [Nat.add_mul, Nat.mul_add]
    omega
  have h1 : 1 ≤ limit P := by unfold limit; omega
  apply WordMetric.metric_le
  · refine WordMetric.prod ?_ ?_
    · refine WordMetric.prod (WordMetric.nat hn) (WordMetric.prod
        (WordMetric.nat (P.s.isLt.le.trans hn)) (WordMetric.prod
        (WordMetric.nat (P.t.isLt.le.trans hn)) ?_))
      apply WordMetric.list
      · simpa using hm
      · intro e he
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
        exact WordMetric.prod (WordMetric.nat ((P.G.tail i).isLt.le.trans hn))
          (WordMetric.prod (WordMetric.nat ((P.G.head i).isLt.le.trans hn))
            (WordMetric.nat ((P.cap_le_capMax i).trans hcap)))
    · exact WordMetric.prod (WordMetric.nat (h.2.1.trans hval))
        (WordMetric.prod (WordMetric.list (h.1.1.trans_le hm) fun f hf =>
            WordMetric.nat ((h.2.2.1 f hf).trans hcap))
          (WordMetric.list (h.1.2.trans_le hn) fun i hi =>
            WordMetric.nat ((h.2.2.2 i hi).trans h1)))
  · change (MachineKit.Control.words (graph P, y)).length ≤ _
    rw [words_length]
    simp only [graph, List.length_ofFn, h.1.1, h.1.2, limit]
    omega

-- Sketch: The public polynomial envelope is bounded by the same
-- powers of two used to size threshold search.
theorem normalized_limit : limit P.normalized ≤ 2 ^ P.inputBits := by
  have hc : P.normalized.capMax + 1 ≤ P.capMax + 3 := by
    have := P.normalized_capMax
    omega
  have hn := P.normalized_size
  have hm : P.normalized.m = P.m := rfl
  have hpow := Nat.le_self_pow (by decide : 3 ≠ 0) (3 * P.m + 4)
  calc
    _ ≤ 16 * (3 * P.m + 4) * (P.capMax + 3) := by
      unfold limit
      rw [hm]
      nlinarith [Nat.mul_le_mul_left (P.m + 1) hc, Nat.zero_le (P.m * P.capMax)]
    _ ≤ 16 * (3 * P.m + 4) ^ 3 * (P.capMax + 3) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
    _ ≤ _ := by
      rw [Input.inputBits, pow_add, pow_add, Nat.mul_comm 3 (Nat.clog _ _), pow_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 16
        (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) 3))
        (Nat.le_pow_clog (by decide) _)

-- Sketch: Apply the TD word-size selector to the checked input metric.
theorem normalized_wordSize {y : Candidate} (h : Bounded P.normalized y)
    {Instruction : Nat → Type*} {PC : Type*} [Fintype PC]
    (a : TDAlgorithm Instruction PC Request Nat)
    {scale : Nat} (hbits : ∀ z, a.wordBits z ≤ scale * TDMachine.logInputSize z) :
    a.wordSize (graph P.normalized, y) ≤ a.width + scale * (P.inputBits + 1) :=
  WordMetric.wordSize_le a hbits _ ((metric_le _ h).trans (normalized_limit P))

end BlockFlow.MaxFlow.Check
