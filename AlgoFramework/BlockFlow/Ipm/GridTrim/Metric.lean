import BlockFlow.Ipm.GridTrim.BatchCost
import Engine.WordMetric

/-! The actual rounded batch uses O(log R) bits per TD word. The proof
bounds the physical input metric, including list headers, structural
indices, scale, depth and every rounded numeric field. Polynomial
intermediate growth is already part of the checked word certificate. -/

namespace BlockFlow.Ipm.GridTrim

open Engine Engine.GridBracket BlockFlow.Impl BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver Formalgo Formalgo.Lib.IR

variable {I : BlockInstance} {C : Nat}

/-- A natural word cap that dominates every batch input coordinate. -/
noncomputable def metricCap (R : ℝ) : Nat := 2 ^ (64 * scaleBits R)

theorem metricCap_cast (R : ℝ) : (metricCap R : ℝ) = dyadicScale R ^ 64 := by
  rw [metricCap, Nat.cast_pow, Nat.cast_ofNat, ← dyadicScale_pow]

private theorem le_power {B : ℝ} (hB : 2 ≤ B) {a b : Nat} (hab : a ≤ b) : B ^ a ≤ B ^ b :=
  pow_le_pow_right₀ (by linarith) hab

private theorem depth_cap {R : ℝ} (hR : 2 ≤ R) : depth R ≤ metricCap R := by
  let B := dyadicScale R
  have hB : 2 ≤ B := hR.trans (le_dyadicScale R)
  have hBpos : 0 < B := by linarith
  have hbits := Nat.log_le_self 2 (2 ^ scaleBits R)
  rw [Nat.log_pow (by decide)] at hbits
  have hbits' : (scaleBits R : ℝ) ≤ B := by
    unfold B dyadicScale
    exact_mod_cast hbits
  have hd : (depth R : ℝ) ≤ 78 * (scaleBits R : ℝ) := by exact_mod_cast depth_le hR
  have h78 : 78 ≤ B ^ 7 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hB 7
    norm_num at h
    linarith
  have hc : (depth R : ℝ) ≤ B ^ 64 := calc
    _ ≤ 78 * (scaleBits R : ℝ) := hd
    _ ≤ 78 * B := mul_le_mul_of_nonneg_left hbits' (by norm_num)
    _ ≤ B ^ 7 * B := mul_le_mul_of_nonneg_right h78 hBpos.le
    _ = B ^ 8 := by ring
    _ ≤ _ := le_power hB (by decide)
  rw [← metricCap_cast R] at hc
  exact_mod_cast hc

/-- Grid numerators for a scalar bounded above by B ^ 10, with upward
representation error at most a grid unit, are bounded by B ^ 63. -/
private theorem numerator_cap {a S : Nat} {v B : ℝ} (hB : 2 ≤ B)
    (hS : 0 < S) (hscale : (S : ℝ) = B ^ 52) (hv : v ≤ B ^ 10)
    (hround : point S a ≤ v + 1 / (S : ℝ)) : (a : ℝ) ≤ B ^ 63 := by
  have hBpos : 0 < B := by linarith
  have hs : (0:ℝ) < S := by exact_mod_cast hS
  have h := (div_le_iff₀ hs).mp (show (a : ℝ)/S ≤ v + 1 / (S : ℝ) from hround)
  have hmul : (v + 1 / (S : ℝ)) * S = v * S + 1 := by field_simp
  rw [hmul,hscale] at h
  calc
    _ ≤ v * B ^ 52 + 1 := h
    _ ≤ B ^ 10 * B ^ 52 + 1 :=
      add_le_add (mul_le_mul_of_nonneg_right hv (pow_nonneg hBpos.le _)) le_rfl
    _ = B ^ 62 + 1 := by ring
    _ ≤ 2 * B ^ 62 := by linarith [one_le_pow₀ (show 1 ≤ B by linarith) (n := 62)]
    _ ≤ B * B ^ 62 := mul_le_mul_of_nonneg_right hB (pow_nonneg hBpos.le _)
    _ = _ := by ring

/-- The physical input code of the batched trim has a polynomial metric
in the public dyadic scale at every rounded active state. -/
theorem active_metric_le {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R)
    {p : Phase} {r : Nat} {s : IpmState I}
    (hs : ActiveInv (chosenSchedule I f0 L R) (costGrad I.totalCost) ε p r s)
    {x : IpmIn Nat I.n I.m I.J C I.K} (hr : Rounded I s.X x (gridScale R)) :
    inputMetric (batchInput x (gridScale R) (depth R)) ≤ metricCap R := by
  let B := dyadicScale R
  let S := gridScale R
  let cap := metricCap R
  have hB := h.mono (le_dyadicScale R)
  have hBpos : 0 < B := by linarith [hB.two_le]
  have hx := active_point_bounds hf0 hcurv hm h hs
  have hJ : I.J ≤ I.m := by simpa using Fintype.card_le_of_surjective I.group I.group_nonempty
  have hsmall {n : Nat} (hn : n ≤ I.m) : n ≤ cap := by
    have hn' : (n : ℝ) ≤ B := (show (n : ℝ) ≤ I.m by exact_mod_cast hn).trans hB.edges_le
    have hpow : B ≤ B ^ 64 := by simpa using le_power hB.two_le (show 1 ≤ (64:Nat) by decide)
    have hh := hn'.trans hpow
    rw [← metricCap_cast R] at hh
    exact_mod_cast hh
  have hmcap := hsmall (le_refl I.m)
  have hJcap := hsmall hJ
  have hnum (a : Nat) (v : ℝ) (hv : v ≤ B ^ 10) (ha : point S a ≤ v + 1 / (S : ℝ)) :
      a ≤ cap := by
    have he := numerator_cap hB.two_le (gridScale_pos R) (gridScale_cast R) hv ha
    have hh := he.trans (le_power hB.two_le (show 63 ≤ (64:Nat) by decide))
    rw [← metricCap_cast R] at hh
    exact_mod_cast hh
  have hc e : x.coeff e ≤ cap := by
    have hv : I.coeff e ≤ B ^ 10 := (hB.coeff_le e).trans (by
      simpa using le_power hB.two_le (show 1 ≤ (10:Nat) by decide))
    exact hnum _ _ hv (by linarith [(abs_le.mp (hr.coeff e)).2])
  have hf e : x.flow e ≤ cap :=
    hnum (x.flow e) (I.flowOf s.X e) (hx (.inl e)).2
      (by linarith [(abs_le.mp (hr.flow e)).2])
  have hz j : x.load j ≤ cap := hnum _ _ (hx (.inr (.inr j))).2 (hr.loadError j)
  have hpayload : (Segments.encode (memberRows x)).2.length = I.m := memberRows_length hr.members
  have hEnds : WordMetric.Fits cap (Segments.encode (memberRows x)).1 := by
    apply WordMetric.list (by simpa [memberRows] using hJcap)
    intro a ha
    apply WordMetric.nat
    apply hsmall
    simpa only [hpayload] using Segments.ends_bounded ha
  have hMembers : WordMetric.Fits cap (Segments.encode (memberRows x)).2 := by
    apply WordMetric.list (by rwa [hpayload])
    intro a ha
    obtain ⟨row, hrow, hmemb⟩ := List.mem_flatten.mp ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hmemb
    exact WordMetric.nat (hsmall e.isLt.le)
  have hS : S ≤ cap := by
    have hc : (S : ℝ) ≤ B ^ 64 := by
      rw [gridScale_cast]
      exact le_power hB.two_le (by decide)
    rw [← metricCap_cast R] at hc
    exact_mod_cast hc
  apply WordMetric.metric_le
  · unfold batchInput
    apply WordMetric.prod (WordMetric.nat hS)
    apply WordMetric.prod (WordMetric.nat (depth_cap h.two_le))
    apply WordMetric.prod
    · apply WordMetric.list (by simpa using hJcap)
      intro a ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      exact WordMetric.nat (hz j)
    · apply WordMetric.prod
      · apply WordMetric.list (by simpa using hmcap)
        intro a ha
        obtain ⟨e, rfl⟩ := List.mem_ofFn.mp ha
        exact WordMetric.prod (WordMetric.nat (hc e)) (WordMetric.nat (hf e))
      · exact WordMetric.prod hEnds hMembers
  · change (MachineKit.Control.words (batchInput x S (depth R))).length ≤ cap
    rw [batch_words hr.members]
    have hwidth : ((3 * I.m + 2 * I.J + 6 : Nat) : ℝ) ≤ 8 * B := by
      push_cast
      have hJ' : (I.J : ℝ) ≤ I.m := by exact_mod_cast hJ
      linarith [hB.edges_le, hB.two_le]
    have h8 : 8 ≤ B ^ 3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hB.two_le 3
      norm_num at h
      exact h
    have hc : 8 * B ≤ B ^ 64 := calc
      _ ≤ B ^ 3 * B := mul_le_mul_of_nonneg_right h8 hBpos.le
      _ = B ^ 4 := by ring
      _ ≤ _ := le_power hB.two_le (by decide)
    have hh := hwidth.trans hc
    rw [← metricCap_cast R] at hh
    exact_mod_cast hh

/-- In particular the actual compiled TD algorithm selects at most
`width + scale * (64 * ceil(log₂ R) + 1)` bits at this input, where width
and scale are its fixed constants. -/
theorem active_wordSize_le {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R)
    {p : Phase} {r : Nat} {s : IpmState I}
    (hs : ActiveInv (chosenSchedule I f0 L R) (costGrad I.totalCost) ε p r s)
    {x : IpmIn Nat I.n I.m I.J C I.K} (hr : Rounded I s.X x (gridScale R))
    {Instruction : Nat → Type*} {PC : Type*} [Fintype PC]
    (a : TDAlgorithm Instruction PC FixedGridTrim.Batch.Input (List Nat))
    {scale : Nat} (hbits : ∀ z, a.wordBits z ≤ scale * TDMachine.logInputSize z) :
    a.wordSize (batchInput x (gridScale R) (depth R)) ≤
      a.width + scale * (64 * scaleBits R + 1) :=
  WordMetric.wordSize_le a hbits _ (active_metric_le hf0 hcurv hm h hs hr)

end BlockFlow.Ipm.GridTrim
