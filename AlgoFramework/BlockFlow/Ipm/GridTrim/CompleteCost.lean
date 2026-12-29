import BlockFlow.Ipm.GridTrim.Complete

/-! The full trim and multiplier application adds one group index per
edge to the input code and a linear edge traversal to the work budget.
The original dyadic metric still bounds the word size. -/

namespace BlockFlow.Ipm.GridTrim

open Engine Engine.FixedGridTrim BlockFlow.Impl BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver Formalgo Formalgo.Lib.IR MachineKit.Control

variable {I : BlockInstance} {C : Nat}

private theorem natListWords (xs : List Nat) : (words xs).length = xs.length + 1 := by
  change ([xs.length] ++ xs.flatMap (fun x => [x])).length = xs.length + 1
  simp

/-- The new input column has one group index per edge, plus its length. -/
theorem complete_words {x : IpmIn Nat I.n I.m I.J C I.K} (h : Members I x.members) (S nb : Nat) :
    (words (completeInput x S nb)).length = 4 * I.m + 2 * I.J + 7 := by
  change (words (countedInput x S nb) ++ words (List.ofFn (fun e => (x.group e).val))).length = _
  rw [List.length_append, counted_words, batch_words h, natListWords, List.length_ofFn]
  omega

/-- The complete machine's work includes the prefix scan, bisection
pass, application pass and the extra input column. -/
theorem complete_total {x : IpmIn Nat I.n I.m I.J C I.K} (h : Members I x.members) (S nb : Nat) :
    total Complete.work (completeInput x S nb) =
      total Batch.packedWork (countedInput x S nb) + 4 * I.m + 8 := by
  unfold total Complete.work
  rw [complete_words h, counted_words, batch_words h]
  change Batch.packedWork (countedInput x S nb) +
    3 * (List.ofFn (fun e => (x.coeff e,x.flow e))).length + 7 +
    (4 * I.m + 2 * I.J + 7) + 1 = _
  simp only [List.length_ofFn]
  omega

/-- The complete active-state trim still has a logarithmic coefficient
in its linear edge-count work bound. -/
theorem active_complete_total {x : IpmIn Nat I.n I.m I.J C I.K} (h : Members I x.members)
    {R : ℝ} (hR : 2 ≤ R) (hm : 1 ≤ I.m) :
    total Complete.work (completeInput x (gridScale R) (depth R)) ≤ 1316 * I.m * scaleBits R := by
  rw [complete_total h]
  have hbits : 1 ≤ scaleBits R := scaleBits_pos hR
  have hp : 4 * I.m + 8 ≤ 12 * I.m := by omega
  have hp' : 4 * I.m + 8 ≤ 12 * I.m * scaleBits R := hp.trans (by
    simpa using Nat.mul_le_mul_left (12 * I.m) hbits)
  calc
    _ = total Batch.packedWork (countedInput x (gridScale R) (depth R)) + (4 * I.m + 8) := by omega
    _ ≤ 1304 * I.m * scaleBits R + 12 * I.m * scaleBits R :=
      Nat.add_le_add (active_counted_total h hR hm) hp'
    _ = _ := by ring

/-- The extra group column and longer header fit the same dyadic metric
cap as the other input words. -/
theorem active_complete_metric_le {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R)
    {p : Phase} {r : Nat} {s : IpmState I}
    (hs : ActiveInv (chosenSchedule I f0 L R) (costGrad I.totalCost) ε p r s)
    {x : IpmIn Nat I.n I.m I.J C I.K} (hr : Rounded I s.X x (gridScale R)) :
    inputMetric (completeInput x (gridScale R) (depth R)) ≤ metricCap R := by
  let B := dyadicScale R
  let cap := metricCap R
  have hB := h.mono (le_dyadicScale R)
  have hBpos : 0 < B := by linarith [hB.two_le]
  have hbase := Batch.packedInput_metric_le (countedInput x (gridScale R) (depth R))
  rw [pack_countedInput] at hbase
  have hbase' := hbase.trans (active_metric_le hf0 hcurv hm h hs hr)
  have hJ : I.J ≤ I.m := by simpa using Fintype.card_le_of_surjective I.group I.group_nonempty
  have hsmall {a : Nat} (ha : a ≤ I.m) : a ≤ cap := by
    have hreal : (a : ℝ) ≤ B := (show (a : ℝ) ≤ I.m by exact_mod_cast ha).trans hB.edges_le
    have hpow : B ≤ B ^ 64 := by
      simpa using pow_le_pow_right₀ (show 1 ≤ B by linarith [hB.two_le])
        (show 1 ≤ (64:Nat) by decide)
    have hp := hreal.trans hpow
    rw [← metricCap_cast R] at hp
    exact_mod_cast hp
  apply WordMetric.metric_le
  · unfold completeInput
    apply WordMetric.prod
    · intro w hw
      exact (le_inputMetric _ hw).trans hbase'
    · apply WordMetric.list (by simpa using hsmall (le_refl I.m))
      intro w hw
      obtain ⟨e, rfl⟩ := List.mem_ofFn.mp hw
      exact WordMetric.nat (hsmall ((x.group e).isLt.le.trans hJ))
  · change (words (completeInput x (gridScale R) (depth R))).length ≤ cap
    rw [complete_words hr.members]
    have hwidth : ((4 * I.m + 2 * I.J + 7 : Nat) : ℝ) ≤ 10 * B := by
      push_cast
      have hJ' : (I.J : ℝ) ≤ I.m := by exact_mod_cast hJ
      linarith [hB.edges_le, hB.two_le]
    have h10 : 10 ≤ B ^ 4 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hB.two_le 4
      norm_num at hh
      linarith
    have hcap : 10 * B ≤ B ^ 64 := calc
      _ ≤ B ^ 4 * B := mul_le_mul_of_nonneg_right h10 hBpos.le
      _ = B ^ 5 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith [hB.two_le]) (by decide)
    have hp := hwidth.trans hcap
    rw [← metricCap_cast R] at hp
    exact_mod_cast hp

/-- The composed trim and update machine also selects O(log R) bits. -/
theorem active_complete_wordSize_le {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R)
    {p : Phase} {r : Nat} {s : IpmState I}
    (hs : ActiveInv (chosenSchedule I f0 L R) (costGrad I.totalCost) ε p r s)
    {x : IpmIn Nat I.n I.m I.J C I.K} (hr : Rounded I s.X x (gridScale R))
    {Instruction : Nat → Type*} {PC : Type*} [Fintype PC]
    (a : TDAlgorithm Instruction PC Complete.Input Complete.Output)
    {scale : Nat} (hbits : ∀ z, a.wordBits z ≤ scale * TDMachine.logInputSize z) :
    a.wordSize (completeInput x (gridScale R) (depth R)) ≤
      a.width + scale * (64 * scaleBits R + 1) :=
  WordMetric.wordSize_le a hbits _ (active_complete_metric_le hf0 hcurv hm h hs hr)

end BlockFlow.Ipm.GridTrim
