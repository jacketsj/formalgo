import BlockFlow.Ipm.GridTrim.FinerWord
import BlockFlow.Ipm.GridTrim.SharpMetric

/-! The conservative trim input word metric on any common grid bounded
by B^g. The larger numerical scale only affects the numerator lengths;
member packing and the machine's operation count remain unchanged. -/

namespace BlockFlow.Ipm.GridTrim

open Engine Engine.GridBracket BlockFlow.Impl BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver Formalgo Formalgo.Lib.IR

variable {I : BlockInstance} {C : Nat}

private theorem numerator_cap_finer {a S g : Nat} {v B : ℝ} (hB : 2 ≤ B)
    (hS : 0 < S) (hscale : (S : ℝ) ≤ B ^ g) (hv : v ≤ B ^ 10)
    (hround : point S a ≤ v + 1 / (S : ℝ)) : (a : ℝ) ≤ B ^ (g + 11) := by
  have hBpos : 0 < B := by linarith
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have h := (div_le_iff₀ hs).mp (show (a : ℝ) / S ≤ v + 1 / (S : ℝ) from hround)
  have he : (v + 1 / (S : ℝ)) * S = v * S + 1 := by field_simp
  rw [he] at h
  calc
    _ ≤ v * S + 1 := h
    _ ≤ B ^ 10 * S + 1 := add_le_add (mul_le_mul_of_nonneg_right hv hs.le) le_rfl
    _ ≤ B ^ 10 * B ^ g + 1 := add_le_add (mul_le_mul_of_nonneg_left hscale (by positivity)) le_rfl
    _ = B ^ (g + 10) + 1 := by rw [← pow_add]; congr 2; omega
    _ ≤ B ^ (g + 11) := add_le_power_succ hB le_rfl (one_le_pow₀ (by linarith))

/-- Every physical input word and the full code length fit B ^ (g + 12). -/
theorem active_finer_metric_le {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R)
    {p : Phase} {r : Nat} {s : IpmState I}
    (hs : ActiveInv (chosenSchedule I f0 L R) (costGrad I.totalCost) ε p r s)
    {S g : Nat} (hS : 0 < S) (hgrid : S ≤ gridAt R g)
    {x : IpmIn Nat I.n I.m I.J C I.K} (hr : Rounded I s.X x S)
    (hslack : ∀ e, |point S (x.slack e) - I.slackOf s.X e| ≤ 1 / (S : ℝ)) :
    inputMetric (lowerInput x S (depth R)) ≤ gridAt R (g + 12) := by
  let B := dyadicScale R
  let cap := gridAt R (g + 12)
  have hB := h.mono (le_dyadicScale R)
  have hBpos : 0 < B := by linarith [hB.two_le]
  have hx := active_point_bounds hf0 hcurv hm h hs
  have hJ : I.J ≤ I.m := by simpa using Fintype.card_le_of_surjective I.group I.group_nonempty
  have hpow {a b : Nat} (h : a ≤ b) : B ^ a ≤ B ^ b :=
    pow_le_pow_right₀ (by linarith [hB.two_le]) h
  have hsmall {n : Nat} (hn : n ≤ I.m) : n ≤ cap := by
    have hn' : (n : ℝ) ≤ B := (show (n : ℝ) ≤ I.m by exact_mod_cast hn).trans hB.edges_le
    have hh := hn'.trans (by simpa using hpow (show 1 ≤ (g + 12 : Nat) by omega) : B ≤ B ^ (g + 12))
    rw [← gridAt_cast R (g + 12)] at hh
    exact_mod_cast hh
  have hmcap := hsmall (le_refl I.m)
  have hJcap := hsmall hJ
  have hnum (a : Nat) (v : ℝ) (hv : v ≤ B ^ 10) (ha : point S a ≤ v + 1 / (S : ℝ)) :
      a ≤ cap := by
    have hsB : (S : ℝ) ≤ B ^ g := by
      rw [← gridAt_cast R g]
      exact_mod_cast hgrid
    have he := numerator_cap_finer hB.two_le hS hsB hv ha
    have hh := he.trans (hpow (show g + 11 ≤ g + 12 by omega))
    rw [← gridAt_cast R (g + 12)] at hh
    exact_mod_cast hh
  have hc e : x.coeff e ≤ cap := by
    have hv : I.coeff e ≤ B ^ 10 := (hB.coeff_le e).trans
      (by simpa using hpow (show 1 ≤ (10:Nat) by decide))
    exact hnum _ _ hv (by linarith [(abs_le.mp (hr.coeff e)).2])
  have hf e : x.flow e ≤ cap :=
    hnum (x.flow e) (I.flowOf s.X e) (hx (.inl e)).2
      (by linarith [(abs_le.mp (hr.flow e)).2])
  have hs' e : x.slack e ≤ cap :=
    hnum (x.slack e) (I.slackOf s.X e) (hx (.inr (.inl e))).2
      (by linarith [(abs_le.mp (hslack e)).2])
  have hz j : x.load j ≤ cap := hnum _ _ (hx (.inr (.inr j))).2 (hr.loadError j)
  have hcounts : WordMetric.Fits cap (Segments.countEncode (memberRows x)).1 := by
    apply WordMetric.list (by simpa [Segments.countEncode, memberRows] using hJcap)
    intro n hn
    obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hn
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hrow
    apply WordMetric.nat
    apply hsmall
    rw [List.length_map, hr.members.length]
    unfold BlockInstance.groupSize
    simpa using Finset.card_le_univ (s := Finset.univ.filter (fun e : Fin I.m => I.group e = j))
  have hmem : WordMetric.Fits cap (Segments.countEncode (memberRows x)).2 := by
    apply WordMetric.list (by
      change (memberRows x).flatten.length ≤ cap
      rwa [memberRows_length hr.members])
    intro n hn
    obtain ⟨row,hrow,hn⟩ := List.mem_flatten.mp hn
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hrow
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hn
    exact WordMetric.nat (hsmall e.isLt.le)
  have hScap : S ≤ cap := hgrid.trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (show g ≤ g + 12 by omega)))
  have hd : depth R ≤ cap := by
    have hbits := Nat.log_le_self 2 (2 ^ scaleBits R)
    rw [Nat.log_pow (by decide)] at hbits
    have hbits' : (scaleBits R : ℝ) ≤ B := by unfold B dyadicScale; exact_mod_cast hbits
    have hdepth : (depth R : ℝ) ≤ 78 * (scaleBits R : ℝ) := by exact_mod_cast depth_le h.two_le
    have h78 : 78 ≤ B ^ 7 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hB.two_le 7
      norm_num at hh
      linarith
    have hh : (depth R : ℝ) ≤ B ^ (g + 12) := calc
      _ ≤ 78 * B := hdepth.trans (mul_le_mul_of_nonneg_left hbits' (by norm_num))
      _ ≤ B ^ 7 * B := mul_le_mul_of_nonneg_right h78 hBpos.le
      _ = B ^ 8 := by ring
      _ ≤ _ := hpow (by omega)
    rw [← gridAt_cast R (g + 12)] at hh
    exact_mod_cast hh
  have hload : WordMetric.Fits cap (List.ofFn x.load) := by
    apply WordMetric.list (by simpa using hJcap)
    intro a ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    exact WordMetric.nat (hz j)
  have hrows : WordMetric.Fits cap (List.ofFn (fun e => (x.coeff e,x.flow e))) := by
    apply WordMetric.list (by simpa using hmcap)
    intro a ha
    obtain ⟨e,rfl⟩ := List.mem_ofFn.mp ha
    exact WordMetric.prod (WordMetric.nat (hc e)) (WordMetric.nat (hf e))
  have hgroups : WordMetric.Fits cap (List.ofFn (fun e => (x.group e).val)) := by
    apply WordMetric.list (by simpa using hmcap)
    intro a ha
    obtain ⟨e,rfl⟩ := List.mem_ofFn.mp ha
    exact WordMetric.nat (hsmall ((x.group e).isLt.le.trans hJ))
  have hslacks : WordMetric.Fits cap (List.ofFn x.slack) := by
    apply WordMetric.list (by simpa using hmcap)
    intro a ha
    obtain ⟨e,rfl⟩ := List.mem_ofFn.mp ha
    exact WordMetric.nat (hs' e)
  apply WordMetric.metric_le
  · unfold lowerInput completeInput countedInput
    exact WordMetric.prod (WordMetric.prod (WordMetric.prod (WordMetric.nat hScap)
      (WordMetric.prod (WordMetric.nat hd) (WordMetric.prod hload
        (WordMetric.prod hrows (WordMetric.prod hcounts hmem))))) hgroups) hslacks
  · change (MachineKit.Control.words (lowerInput x S (depth R))).length ≤ cap
    rw [lower_words hr.members]
    have hwidth : ((5 * I.m + 2 * I.J + 8 : Nat) : ℝ) ≤ 11 * B := by
      push_cast
      have hJ' : (I.J : ℝ) ≤ I.m := by exact_mod_cast hJ
      linarith [hB.edges_le,hB.two_le]
    have h11 : 11 ≤ B ^ 4 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hB.two_le 4
      norm_num at hh
      linarith
    have hh : 11 * B ≤ B ^ (g + 12) := calc
      _ ≤ B ^ 4 * B := mul_le_mul_of_nonneg_right h11 hBpos.le
      _ = B ^ 5 := by ring
      _ ≤ _ := hpow (by omega)
    have hp := hwidth.trans hh
    rw [← gridAt_cast R (g + 12)] at hp
    exact_mod_cast hp

/-- The sharper-grid TD machine uses a fixed times logarithmic number
of bits, despite the stricter numerical precision. -/
theorem active_finer_wordSize_le {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R)
    {p : Phase} {r : Nat} {s : IpmState I}
    (hs : ActiveInv (chosenSchedule I f0 L R) (costGrad I.totalCost) ε p r s)
    {S g : Nat} (hS : 0 < S) (hgrid : S ≤ gridAt R g)
    {x : IpmIn Nat I.n I.m I.J C I.K} (hr : Rounded I s.X x S)
    (hslack : ∀ e, |point S (x.slack e) - I.slackOf s.X e| ≤ 1 / (S : ℝ))
    {Instruction : Nat → Type*} {PC : Type*} [Fintype PC]
    (a : TDAlgorithm Instruction PC
      FixedGridTrim.LowerComplete.Input FixedGridTrim.LowerComplete.Output) :
    a.wordSize (lowerInput x S (depth R)) ≤
      a.width + a.scale * ((g + 12) * scaleBits R + 1) :=
  WordMetric.wordSize_le a _ (active_finer_metric_le hf0 hcurv hm h hs hS hgrid hr hslack)

end BlockFlow.Ipm.GridTrim
