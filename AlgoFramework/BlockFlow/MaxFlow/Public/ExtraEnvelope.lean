import BlockFlow.MaxFlow.Public.SizeEnvelope

/-! # A public tape envelope independent of the normalized graph

A padded external bit tape may be as long as any fixed polynomial
times the original edge span. Its logarithm still fits a polynomial
in the original label-bit scale. -/
namespace BlockFlow.MaxFlow.Public.Extra

open Engine Formalgo Formalgo.Lib.IR WordFlow Size

-- Sketch: The old tape count has a linear envelope on the original
-- label scale. Select its monomial allowance before the graph.
theorem tape_monomial (a : ℕ) : ∃ A b : ℕ, ∀ P : Input,
    tapeLength P a ≤ (P.m+1)*(A*(Pack.labelBits P+1)^b) := by
  obtain ⟨A,b,h⟩ := (liftLinear (tape_linear a)).bound
  refine ⟨A,b,fun P => (h P).trans ?_⟩
  rw [Nat.mul_comm A (P.m+1),Nat.mul_assoc]

-- Sketch: A public monomial times the edge span is a linear
-- resource with precisely the selected allowance.
theorem tape_linear (A b : ℕ) :
    Linear (fun P : Input => (P.m+1)*(A*(Pack.labelBits P+1)^b)) :=
  ⟨_,monomial_small A b,fun _ => le_rfl⟩

-- Sketch: Bound the edge span by a power of two of the original
-- label scale. The linear resource's allowance contributes only
-- its logarithm to the input width (a looser bound by the
-- allowance itself suffices here).
theorem linear_log2 {N : Input → ℕ} (hn : Linear N) :
    Small (fun P => (N P).log2) := by
  obtain ⟨g,hg,hN⟩ := hn
  refine ((PolynomialIn.identity Pack.labelBits).add hg).mono fun P => ?_
  have hm : P.m+1 ≤ 2^Pack.labelBits P :=
    (Input.Resource.edges_pow P).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have hpow : N P≤2^(Pack.labelBits P+g P) := by
    rw [pow_add]
    exact (hN P).trans (Nat.mul_le_mul hm Nat.lt_two_pow_self.le)
  have hlog := Nat.log_mono_right (b := 2) hpow
  rwa [← Nat.log2_eq_log_two,← Nat.log2_eq_log_two,Nat.log2_two_pow] at hlog

-- Sketch: The original input value envelope covers the maximum of
-- label size, fixed settings, reserve exponent and the logarithm of
-- the padded tape length. Its linear allowance independently
-- covers the full number of tape bits.
theorem input_envelope (a : ℕ) {W N : Input → ℕ} (hw : Small W) (hn : Linear N) :
    ∃ C d : ℕ, ∀ (P : Input) (xs : List (Fin 2)), xs.length=N P →
      let u := C*(Pack.labelBits P+1)^d
      inputMetric (WordFlow.input P a (2^W P) xs)+2≤2^u ∧
      N P≤(P.m+1)*u ∧ W P≤u := by
  have hlog := linear_log2 hn
  have hs : Small (fun P => WordFlow.bits P a (W P) (N P)+2) := by
    refine (((((PolynomialIn.identity Pack.labelBits).add (constant (a+240))).add hw).add hlog).add
      (constant 6)).mono fun P => ?_
    unfold WordFlow.bits
    omega
  obtain ⟨g,hg,ht⟩ := hn
  obtain ⟨C,d,hc⟩ := ((hs.add hw).add hg).bound
  refine ⟨C,d,fun P xs hlen => ?_⟩
  let u := C*(Pack.labelBits P+1)^d
  have h := hc P
  have hp : WordFlow.bits P a (W P) xs.length+2≤u := by
    rw [hlen]
    exact le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) h)
  have hwidth : W P≤u := by omega
  have hsmall : g P≤u := by omega
  refine ⟨?_,(ht P).trans (Nat.mul_le_mul_left _ hsmall),hwidth⟩
  calc
    inputMetric (WordFlow.input P a (2^W P) xs)+2≤
        2^WordFlow.bits P a (W P) xs.length+2 := Nat.add_le_add_right (metric_bound P a xs (W P)) _
    _ ≤ 2^(WordFlow.bits P a (W P) xs.length+2) := by
      rw [pow_add]
      have hpos : 1≤2^WordFlow.bits P a (W P) xs.length := Nat.pow_pos (by decide)
      omega
    _ ≤ 2^u := Nat.pow_le_pow_right (by decide) hp

end BlockFlow.MaxFlow.Public.Extra
