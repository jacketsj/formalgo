import BlockFlow.Impl.Fair.SweepExact

/-!
# Compiled whole sweep over potentials and vertex errors

Use the same cap for the stable order and both encoded tables.
The grid lift costs a linear number of quotient rounds in its bit
width, independently of cancellations or the location of a hit.
-/

namespace BlockFlow.Impl.Fair.SweepWords

open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open Formalgo Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Impl.Finite.RationalService (Instruction width_fits)

variable {n w D : ℕ} (p err : Fin n → ℚ)

theorem code_length (w D : ℕ) :
    (Code.encode (Value := Nat) (input p err w D)).length = n * 6 + 4 := by
  change (Code.encode (Value := Nat) (RationalOrder.input p w) ++
    (Code.encode (Value := Nat) (errors err D).1 ++ [D])).length = _
  rw [List.length_append,RationalOrder.code_length,List.length_append,
    WordMetric.listLength _ (k := 3) (fun _ => rfl)]
  simp only [errors,List.length_ofFn,List.length_cons,List.length_nil]
  omega

theorem metric (hn : n ≤ 2 ^ w) (hp : ∀ i, RatWidth w (p i))
    (he : ∀ i, RatWidth w (err i)) (hd : D ≤ 2 ^ w) :
    inputMetric (input p err w D) ≤ 2 ^ (w + 4) := by
  have hb : 2 ^ w ≤ 2 ^ (w + 4) := Nat.pow_le_pow_right (by decide) (by omega)
  apply WordMetric.metric_le
  · apply WordMetric.prod
    · exact WordMetric.prod (WordMetric.ofFn (hn.trans hb)
        (fun i => WordMetric.ratio (width_fits (hp i)) hb)) (WordMetric.nat hb)
    · exact WordMetric.prod (WordMetric.ofFn (hn.trans hb)
        (fun i => WordMetric.ratio (width_fits (he i)) hb)) (WordMetric.nat (hd.trans hb))
  · rw [code_length,pow_add]
    have := Nat.pow_pos (by decide : 0 < 2) (n := w)
    omega

-- Sketch: Account for both input columns and the full fixed-length
-- scan even if the first group already has a negative sum.
theorem total_le (hd : D ≤ 2 ^ w) :
    total Sweep.work (input p err w D) ≤ 88 * (n + 1) * (w + 1) := by
  have ht := RationalOrder.total_le p w
  change Rank.Sort.work (RationalOrder.input p w) +
    (Code.encode (Value := Nat) (RationalOrder.input p w)).length + 1 ≤ _ at ht
  rw [RationalOrder.code_length] at ht
  have hl : D.log2 ≤ w := by
    by_cases hz : D = 0
    · subst D; exact Nat.zero_le _
    · have hh := (Nat.le_log2 (pow_ne_zero w (by decide : (2:ℕ) ≠ 0))).mpr
        ((Nat.log2_self_le hz).trans hd)
      simpa only [Nat.log2_two_pow] using hh
  change Sweep.work (input p err w D) +
    (Code.encode (Value := Nat) (input p err w D)).length + 1 ≤ _
  rw [code_length]
  simp only [Sweep.work,GridLift.work,input,errors,List.length_ofFn]
  rw [show (RationalOrder.input p w).1.length = n by simp [RationalOrder.input]]
  nlinarith

-- Sketch: Decode the halt state via the rational prefix proof.
-- Both input columns and the error grid share a single bit cap.
theorem word_sweep :
    ∃ (C : ℕ) (PC : Type) (_ : Fintype PC)
        (a : TDAlgorithm Instruction PC Sweep.Input PrefixScan.State),
      ∀ {n w d D W : ℕ} (p err : Fin n → ℚ),
        n ≤ 2 ^ W → (∀ i, RatWidth W (p i)) → Trace.Cells D w err → GridSize d D →
        d + w + 1 ≤ W →
        let x := input p err W D
        (∃ y s, evalRat (sweepM p err 0) = some y ∧ decode y s ∧
          Outputs a (tdWordRAM MachineKit.Portable.wordArithmetic) x s) ∧
        (∃ k ≤ C * (n + 1) * (W + 1),
          HaltsWithin a (tdWordRAM MachineKit.Portable.wordArithmetic) x k) ∧
        a.wordSize x ≤ a.width + a.scale * (W + 4 + 1) := by
  obtain ⟨C,PC,i,a,h,t⟩ := Sweep.compiled
  refine ⟨C * 88,PC,i,a,?_⟩
  intro n w d D W f e hn hp he hd hw
  have hD : D ≤ 2 ^ W := hd.2.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hu : ∀ i, RatWidth W (e i) := fun i => ((he i).width hd).mono hw
  obtain ⟨y,hs,hy⟩ := exact_output f e hp hd.1 (fun i => (he i).grid)
  obtain ⟨z,ho,hz⟩ := h (input f e W D)
  change z = Sweep.output _ at hz
  rw [hz] at ho
  refine ⟨⟨y,_,hs,hy,ho⟩,⟨_,?_,t _⟩,WordMetric.wordSize_le a _ (metric f e hn hp hu hD)⟩
  simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left C (total_le f e hD)

end BlockFlow.Impl.Fair.SweepWords
