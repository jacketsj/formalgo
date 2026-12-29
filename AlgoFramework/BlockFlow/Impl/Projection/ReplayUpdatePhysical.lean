import BlockFlow.Impl.Projection.ReplayUpdateWidth
import Engine.RationalReplayUpdateWord
import BlockFlow.Impl.Finite.RationalServiceBound

/-! # Word RAM guarantee for the actual rounded matching update

The same physical program is used at every replay step. Input
serialization has two rational words arrays and five fields per
matching record. Its input metric and running time are therefore
controlled by the public coordinate, edge, and rational widths.
-/

namespace BlockFlow.Impl.Projection.ReplayWords

open Engine Engine.RationalWords Formalgo Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Gen BlockFlow.Spec BlockFlow.Approx

variable {n : Nat}

private theorem code_length_list {X : Type} [Code X Nat] (xs : List X) (k : Nat)
    (h : ∀ z : X, (words z).length = k) :
    (words xs).length = 1+k*xs.length := by
  change (xs.length :: xs.flatMap (Code.encode (Value := Nat))).length = _
  simp only [List.length_cons,List.length_flatMap,h,List.map_const',List.sum_replicate,nsmul_eq_mul,Nat.cast_id]
  ring

-- Sketch: Four scalar headers, three list headers, two arrays
-- of three-field rationals, and five fields per matching edge.
theorem updateSource_length (w F : Nat) (d p : Fin n → ℚ) (es : List (Edge ℚ n)) :
    (words (updateSource w F d p es)).length = 7+6*n+5*es.length := by
  change ([2^w,F,n,es.length] ++
    (words (List.ofFn (encode ∘ d)) ++
      (words (List.ofFn (encode ∘ p)) ++ words (es.map edgeWords)))).length = _
  rw [List.length_append,List.length_append,List.length_append,
    code_length_list _ 3 (fun _ : Words => rfl),
    code_length_list _ 3 (fun _ : Words => rfl),
    code_length_list _ 5 (fun _ : ReplayDelta.Edge => rfl)]
  simp
  ring

private theorem fits_width {a : ℚ} {b : Nat} (h : RatWidth b a) :
    WordMetric.Fits (2^b) (encode a) := by
  have hf := Finite.RationalService.width_fits h
  obtain ⟨h₁,h₂⟩ := FixedGrid.part_le_magnitude (encode a).1
  exact WordMetric.prod (WordMetric.prod (WordMetric.nat (h₁.trans hf.num))
    (WordMetric.nat (h₂.trans hf.num))) (WordMetric.nat hf.den)

-- Sketch: The natural headers and every encoded field fit the
-- same cap. The explicit input length adds at most five bits.
theorem updateSource_metric {w F b : Nat} (d p : Fin n → ℚ) (es : List (Edge ℚ n))
    (hw : w ≤ b) (hF : F ≤ 2^b) (hn : n ≤ 2^b) (hm : es.length ≤ 2^b)
    (hd : ∀ i, RatWidth b (d i)) (hp : ∀ i, RatWidth b (p i))
    (he : ∀ e ∈ es, RatWidth b e.amount) :
    inputMetric (updateSource w F d p es) ≤ 2^(b+5) := by
  have hh : WordMetric.Fits (2^b) (updateSource w F d p es) := by
    have hvec (a : Fin n → ℚ) (ha : ∀ i, RatWidth b (a i)) :
        WordMetric.Fits (2^b) (List.ofFn (encode ∘ a)) := by
      apply WordMetric.list (by simpa using hn)
      intro z hz
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
      exact fits_width (ha i)
    have hedges : WordMetric.Fits (2^b) (es.map edgeWords) := by
      apply WordMetric.list (by simpa using hm)
      intro z hz
      obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hz
      exact WordMetric.prod (WordMetric.nat (e.tail.isLt.le.trans hn))
        (WordMetric.prod (WordMetric.nat (e.head.isLt.le.trans hn)) (fits_width (he e hem)))
    exact WordMetric.prod (WordMetric.nat (Nat.pow_le_pow_right (by decide) hw))
      (WordMetric.prod (WordMetric.nat hF) (WordMetric.prod (WordMetric.nat hn)
        (WordMetric.prod (WordMetric.nat hm) (WordMetric.prod (hvec d hd)
          (WordMetric.prod (hvec p hp) hedges)))))
  have hpow : 2^b ≤ 2^(b+5) := Nat.pow_le_pow_right (by decide) (by omega)
  apply WordMetric.metric_le (fun e he => (hh e he).trans hpow)
  rw [show (Code.encode (Value := Nat) (updateSource w F d p es)).length =
      7+6*n+5*es.length from updateSource_length w F d p es,pow_add]
  have := Nat.pow_pos (by decide : 0 < 2) (n := b)
  omega

-- Sketch: The actual stage fee is linear in the vertex and
-- matching record counts and in the logarithm of the packed
-- input. Reading the input adds its exact linear code length.
theorem updateSource_total {w F b : Nat} (d p : Fin n → ℚ) (es : List (Edge ℚ n))
    (hm : inputMetric (updateSource w F d p es) ≤ 2^b) :
    total ReplayUpdate.work (updateSource w F d p es) ≤
      (es.length+2*n+1)*(ReplayUpdate.fee (b+1)+8) := by
  have hl := WordMetric.log_le hm
  rw [← Nat.log2_eq_log_two] at hl
  rw [total,updateSource_length]
  change (es.length+n+(List.ofFn (encode ∘ p)).length+1)*
    ReplayUpdate.fee ((inputMetric (updateSource w F d p es)).log2+1)+
      (7+6*n+5*es.length)+1 ≤ _
  rw [List.length_ofFn]
  have hf : ReplayUpdate.fee ((inputMetric (updateSource w F d p es)).log2+1) ≤
      ReplayUpdate.fee (b+1) := by unfold ReplayUpdate.fee; omega
  have hmul := Nat.mul_le_mul_left (es.length+n+n+1) hf
  have heq : es.length+n+n+1 = es.length+2*n+1 := by omega
  rw [heq] at hmul ⊢
  rw [Nat.mul_add]
  omega

abbrev Program (PC : Type) [Fintype PC] :=
  TDAlgorithm Finite.RationalService.Instruction PC ReplayUpdate.Input ReplayUpdate.Output

-- Sketch: Choose the compiled program once. Its canonical
-- output agrees with the original method on the common-grid
-- inputs, and the exact code metric controls both word size
-- and time through the uniform record allowance.
theorem update_word_service :
    ∃ (C : Nat) (PC : Type) (_ : Fintype PC) (prog : Program PC),
      ∀ {n D E F L M R Z b : Nat} (d p : Fin n → ℚ) (es : List (Edge ℚ n)),
        (∀ i, GridBound D L (d i)) → (∀ i, GridBound F Z (p i)) →
        (∀ e ∈ es, GridBound E M e.amount) → es.length ≤ R →
        0 < D → 0 < E → 0 < F → 1 ≤ Z →
        inputMetric (updateSource (guardWidth D E F L M R Z) F d p es) ≤ 2^b →
        ∃ out t, evalRat (normalizedUpdateM (fun a => pure (gridFloorRat F a)) d p es) = some out ∧
          Outputs prog (tdWordRAM MachineKit.Portable.wordArithmetic)
            (updateSource (guardWidth D E F L M R Z) F d p es) (1,List.ofFn (encode ∘ out)) ∧
          prog.wordSize (updateSource (guardWidth D E F L M R Z) F d p es) ≤
            prog.width+prog.scale*(b+1) ∧
          HaltsWithin prog (tdWordRAM MachineKit.Portable.wordArithmetic)
            (updateSource (guardWidth D E F L M R Z) F d p es) t ∧
          t ≤ C*((es.length+2*n+1)*(ReplayUpdate.fee (b+1)+8)) := by
  obtain ⟨C,PC,inst,prog,hs,ht⟩ := ReplayUpdate.compiled
  refine ⟨C,PC,inst,prog,?_⟩
  intro n D E F L M R Z b d p es hd hp he hlen hD hE hF hZ hm
  obtain ⟨out,ho,hout⟩ := guarded_update_exact d p es hd hp he hlen hD hE hF hZ
  let x := updateSource (guardWidth D E F L M R Z) F d p es
  obtain ⟨r,hr,heq⟩ := hs x
  change r = ReplayUpdate.output x at heq
  rw [heq,hout] at hr
  exact ⟨out,C*total ReplayUpdate.work x,ho,hr,WordMetric.wordSize_le prog _ hm,
    ht x,Nat.mul_le_mul_left _ (updateSource_total d p es hm)⟩

end BlockFlow.Impl.Projection.ReplayWords
