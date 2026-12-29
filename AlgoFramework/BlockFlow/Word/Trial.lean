import BlockFlow.Word.Eval
import BlockFlow.Word.Trial.Context
import BlockFlow.Word.Trial.Attempt
import BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup
import BlockFlow.Ipm.Nonlinear.Words.Runtime.ExactMountedFunding
import BlockFlow.Ipm.Nonlinear.Words.Runtime.GlobalBlockCost
import BlockFlow.Ipm.Nonlinear.Words.Runtime.ResidentBoundedAnswer
import BlockFlow.Ipm.Nonlinear.Words.Runtime.PriceClock
import BlockFlow.Ipm.Nonlinear.Tape.MachineSlice
import BlockFlow.Ipm.Nonlinear.Oracle.LocalCost
import Engine.FlagRetryAdapter

/-! # The compiled trial for a represented block system (WP4), interface

Sections:

1. the retry law with a residual test that is complete only on the good event;
2. accurate integer sampling magnitudes for `F(0)` in place of `ofGrid`;
3. local slot orders, and the order that matches the block cost family;
4. `CallSetup.ApproxLocal`: a call mounted from any `CallApprox` response;
5. the resident loop with a read-only context;
6. the compiled trial with retries: replay, soundness, law and cost.

Every definition here is additive. No runtime file is edited. -/

set_option autoImplicit false

/-! ## 1. Complete-on-the-good-event acceptance -/

namespace BlockFlow.Ipm.Nonlinear.Cap.Stored
open Engine Engine.Independent Engine.Stochastic BlockFlow.Rbcd SaddleSystem
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Nonlinear.Refine

variable {S : SaddleSystem} {D K : ℕ} [NeZero D] {t : Trial S D K} (q : Precision t)
variable {C : Type} (obs : C → (Fin S.N → ℝ) × (Fin S.p → ℝ)) (update : C → Draw D → C)

/-- `retry_test` whose test only has to accept live states of small potential. -/
theorem Precision.retry_test_small (test : C → Prop) {Inv : C → Prop} {start : C}
    (h : q.Realizes obs update Inv) (hstart : Inv start) (hzero : obs start = (0,0))
    (accept : ∀ z, Inv z → S.Dom (obs z).1 →
      (∑ c, |(obs z).1 c|) + ∑ j, |(obs z).2 j| < cutoff t.U →
      S.lyap t.rs t.vs (obs z).1 (obs z).2 ≤ t.ζ → test z)
    (n : ℕ) :
    Almost (draw (Trial.process obs update t) (q.fee obs) start
      test (2/t.k) K n) (fun o => o ≠ none)
      (ENNReal.ofReal ((1/4 : ℝ)^n)) := by
  have hζU : t.ζ ≤ t.U := t.budget.gap_le.trans
    ((min_le_left _ _).trans t.initial.one_le)
  have ha : 0 ≤ allowance t.ζ K := by unfold allowance; positivity [t.budget.gap]
  have hbudget : (K : ℝ) * (4 * allowance t.ζ K) ≤ t.ζ / 16 := calc
    _ ≤ (K+1 : ℝ) * (4 * allowance t.ζ K) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by unfold allowance; field_simp; ring
  let P := Trial.process obs update t
  have hlive (z : C) (hz : P.stop z = false) :
      (∑ c, |(obs z).1 c|) + ∑ j, |(obs z).2 j| < cutoff t.U := by
    exact not_le.mp (of_decide_eq_false hz)
  refine projected_almost t.initial (mul_nonneg (zero_le_one.trans t.hs)
    (zero_le_one.trans t.hk)) t.budget.gap hζU (by positivity : 0 ≤ 4*allowance t.ζ K)
    t.budget.length hbudget P obs Inv start hstart hzero ?_ ?_ ?_
    test (q.fee obs) (by positivity [t.hk]) ?_ ?_ n
  · intro z
    simp [P,Trial.process]
  · intro z hz hd hs x
    obtain ⟨rounded, hc, hstep⟩ := h z hz hd (hlive z hs)
    change Inv (update z x) ∧ S.Dom (obs (update z x)).1
    refine ⟨(hstep x).1,?_⟩
    rw [(hstep x).2]
    exact BlockFlow.Ipm.Driver.gridStep_dom hd (q.select (obs z).1 (obs z).2)
      (t.approx (obs z).1 (obs z).2) rounded (t.region.domain _ _ hd (hlive z hs)) x
  · intro z hz hd hs
    obtain ⟨rounded,hc,hstep⟩ := h z hz hd (hlive z hs)
    have he (x : Draw D) : obs (P.step z x) =
        q.step (obs z).1 (obs z).2 rounded x := (hstep x).2
    simp_rw [he]
    exact q.drift hd (hlive z hs) rounded hc
  · intro z hs
    exact rounded_charge t.initial t.hs t.hk t.budget q.mag q.cap_lower (hlive z hs)
  · intro z hz hd hs hsmall
    exact accept z hz hd (hlive z hs) hsmall.le

end BlockFlow.Ipm.Nonlinear.Cap.Stored

namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Rbcd BlockFlow.Rbcd.Budget BlockFlow.Rbcd.BlockSolver BlockFlow.Ipm.Driver BlockFlow.Impl.Finite
open BlockFlow.Ipm.Nonlinear.Cap.Stored BlockFlow.Rbcd.SaddleSystem
open Engine.Independent Engine.Stochastic BlockFlow.Gen BlockFlow.Algo

variable {S : SaddleSystem} {D K n : ℕ} {t : Trial S D K}
variable {a : Layout} {q : Precision t} {extra : Mutable → Prop} {f : Handlers}

theorem Correct.retry_test_small [NeZero D] (test : Mutable → Prop) (hf : Correct q n a extra f)
    (ha : Config q n a) {z : Mutable}
    (hz : Retained q n a extra z) (hzero : observe S n z = (0,0))
    (accept : ∀ y, Retained q n a extra y → Live S n a y →
      S.lyap t.rs t.vs (observe S n y).1 (observe S n y).2 ≤ t.ζ → test y)
    (retries : ℕ) :
    Almost (Cap.draw (f.process a S.p S.q D) (a.fee S.p S.q) z
      test (2/t.k) K retries) (fun o => o ≠ none)
      (ENNReal.ofReal ((1/4 : ℝ)^retries)) := by
  let P := Trial.process (observe S n) (f.update a S.p S.q) t
  let Inv := fun y => Retained q n a extra y ∧ S.Dom (observe S n y).1
  have hi : Inv z := ⟨hz,by rw [hzero]; exact S.lo_neg⟩
  have hreal := hf.realizes ha
  have eq := Cap.draw_congr_live (P := P) (Q := f.process a S.p S.q D)
    (fee := q.fee (observe S n)) (fee' := a.fee S.p S.q)
    (Inv := Inv) (fun y hy => by
      simp only [P,Trial.process,Handlers.process,ha.stopped hy.1.1])
    (fun y hy _ x => by
      unfold Precision.fee Layout.fee Cache.blockCharge
      rw [ha.pick hy.1.1]
      cases q.select (observe S n y).1 (observe S n y).2 x <;> simp [Cap.IsBlock])
    (fun _ _ _ _ => rfl) (by
      intro y hy hs x
      have hl : (∑ c, |(observe S n y).1 c|) + ∑ j, |(observe S n y).2 j| < cutoff t.U :=
        not_le.mp (of_decide_eq_false hs)
      obtain ⟨rounded,_,h⟩ := hreal y hy.1 hy.2 hl
      change Inv (f.update a S.p S.q y x)
      refine ⟨(h x).1,?_⟩
      rw [(h x).2]
      exact gridStep_dom hy.2 _ _ rounded (t.region.domain _ _ hy.2 hl) x)
    z hi test (2/t.k) K retries
  rw [← eq]
  apply q.retry_test_small _ _ test hreal hz hzero _ retries
  intro y hy hd hl hly
  exact accept y hy ⟨hd,lt_of_not_ge fun h => (not_le.mpr hl) ((ha.stopped hy.1).mp h)⟩ hly

namespace FinalCheck

/-- Every acceptance on a retained live state certifies the residual test. -/
def SoundCheck (q : Precision t) (n : ℕ) (a : Layout) (extra : Mutable → Prop)
    (residuals : Provider) : Prop :=
  ∀ z, Retained q n a extra z → Live S n a z →
    check a (threshold t n) residuals z = true → Passes S t.η (observe S n z)

/-- Acceptance is only required on live states of small potential. -/
def CompleteCheck (q : Precision t) (n : ℕ) (a : Layout) (extra : Mutable → Prop)
    (residuals : Provider) : Prop :=
  ∀ z, Retained q n a extra z → Live S n a z →
    S.lyap t.rs t.vs (observe S n z).1 (observe S n z).2 ≤ t.ζ →
    check a (threshold t n) residuals z = true

/-- Each primal estimate is accurate, or is large enough to force rejection. -/
def PrimalOutward (q : Precision t) (n : ℕ) (a : Layout) (primal : Provider) : Prop :=
  ∀ z, Retained q n a (CacheRep q n) z → Live S n a z →
    (primal z).length = S.N ∧ ∀ c : Fin S.N,
      |value n (Storage.read (primal z) c.val) -
          S.primalResidual (observe S n z).1 (observe S n z).2 c| ≤ toleranceHalf t ∨
        tolerance t < |value n (Storage.read (primal z) c.val)|

/-- Accurate primal estimates on the good event. -/
def PrimalComplete (q : Precision t) (n : ℕ) (a : Layout) (primal : Provider) : Prop :=
  ∀ z, Retained q n a (CacheRep q n) z → Live S n a z →
    S.lyap t.rs t.vs (observe S n z).1 (observe S n z).2 ≤ t.ζ → ∀ c : Fin S.N,
      |value n (Storage.read (primal z) c.val) -
        S.primalResidual (observe S n z).1 (observe S n z).2 c| ≤ toleranceHalf t

theorem checks_of_primal {primal : Provider} {pt : PriceTable} (ha : Config q n a)
    (hp : pt.Rep t n) (hM : 6 * q.M * (1 / (n : ℝ)) ≤ toleranceHalf t)
    (ho : PrimalOutward q n a primal) (hc : PrimalComplete q n a primal) :
    SoundCheck q n a (CacheRep q n) (withPrices pt n primal) ∧
      CompleteCheck q n a (CacheRep q n) (withPrices pt n primal) := by
  have hn : 0 < n := ha.positive
  have hlive (z : Mutable) (hz : Retained q n a (CacheRep q n) z) (hl : Live S n a z) :
      (∑ c, |(observe S n z).1 c|)+∑ j, |(observe S n z).2 j| < cutoff t.U :=
    lt_of_not_ge fun h => (not_le.mpr hl.2) ((ha.stopped hz.1).mpr h)
  have hlen (z : Mutable) : (pt.residuals n z).length = S.p := by
    simp [PriceTable.residuals,hp.cols]
  have readc (z : Mutable) (hz : (primal z).length = S.N) (c : Fin S.N) :
      Storage.read (withPrices pt n primal z) c.val = Storage.read (primal z) c.val := by
    have hc : c.val<(primal z).length := hz.symm ▸ c.isLt
    simp [withPrices,Engine.Coordinates.read,List.getElem?_append_left hc]
  have readp (z : Mutable) (hz : (primal z).length = S.N) (j : Fin S.p) :
      Storage.read (withPrices pt n primal z) (S.N+j.val)=pt.residual n z j.val := by
    have hj : j.val<pt.2.2.length := hp.cols.symm ▸ j.isLt
    change ((primal z ++ pt.residuals n z)[S.N+j.val]?.getD default)=_
    rw [List.getElem?_append_right (by omega),hz,Nat.add_sub_cancel_left]
    unfold PriceTable.residuals
    rw [List.getElem?_eq_getElem (by simpa using hj),List.getElem_map,List.getElem_range]
    rfl
  have hprice (z : Mutable) (hz : Retained q n a (CacheRep q n) z) (hl : Live S n a z)
      (j : Fin S.p) : |value n (pt.residual n z j.val) -
        S.priceResidual (observe S n z).1 (observe S n z).2 j| ≤ toleranceHalf t :=
    (pt.residual_error hn hp hz.2 (hlive z hz hl) j).trans hM
  have htot (z : Mutable) (hz : (primal z).length = S.N) :
      (withPrices pt n primal z).length = S.N + S.p := by
    simp [withPrices,hz,hlen]
  constructor
  · intro z hz hl hcheck
    obtain ⟨hzlen,hest⟩ := ho z hz hl
    have hstop : ¬a.stop ≤ z.1.2.2 := not_le.mpr hl.2
    unfold check threshold at hcheck
    rw [if_neg hstop,Check.true_iff n hn _ (tolerance_nonneg t)] at hcheck
    have hmem (i : ℕ) (hi : i < S.N + S.p) :
        |value n (Storage.read (withPrices pt n primal z) i)| ≤ tolerance t := by
      have hi' : i < (withPrices pt n primal z).length := by rw [htot z hzlen]; exact hi
      apply hcheck
      rw [show Storage.read (withPrices pt n primal z) i = (withPrices pt n primal z)[i] by
        simp [Engine.Coordinates.read,List.getElem?_eq_getElem hi']]
      exact List.getElem_mem _
    have hsum : tolerance t + toleranceHalf t = t.η := by unfold tolerance; ring
    refine ⟨?_,?_,hl.1⟩
    · intro j
      have hc := hmem (S.N+j.val) (by omega)
      rw [readp z hzlen] at hc
      have he := hprice z hz hl j
      have h := abs_add_le (S.priceResidual (observe S n z).1 (observe S n z).2 j -
        value n (pt.residual n z j.val)) (value n (pt.residual n z j.val))
      rw [sub_add_cancel,abs_sub_comm] at h
      linarith only [h,he,hc,hsum]
    · intro c
      have hc := hmem c.val (by omega)
      rw [readc z hzlen] at hc
      rcases hest c with he | hbig
      · have h := abs_add_le (S.primalResidual (observe S n z).1 (observe S n z).2 c -
          value n (Storage.read (primal z) c.val)) (value n (Storage.read (primal z) c.val))
        rw [sub_add_cancel,abs_sub_comm] at h
        linarith only [h,he,hc,hsum]
      · exact absurd hc (not_le.mpr hbig)
  · intro z hz hl hly
    have hcomp := hc z hz hl hly
    have hzlen := (ho z hz hl).1
    have htight := passes_tight t.solution t.initial t.rows t.hs t.region t.budget hl.1
      (hlive z hz hl) hly
    have hstop : ¬a.stop ≤ z.1.2.2 := not_le.mpr hl.2
    unfold check threshold
    rw [if_neg hstop,Check.true_iff n hn _ (tolerance_nonneg t)]
    have hsum : tolerance t = t.η - slack t.η t.LF t.s + toleranceHalf t := by
      unfold tolerance toleranceHalf; ring
    intro u hu
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hu
    have hread : (withPrices pt n primal z)[i] = Storage.read (withPrices pt n primal z) i := by
      simp [Engine.Coordinates.read,List.getElem?_eq_getElem hi]
    rw [hread]
    rw [htot z hzlen] at hi
    by_cases hic : i < S.N
    · let c : Fin S.N := ⟨i,hic⟩
      have he := hcomp c
      have ht := htight.2.1 c
      rw [show i = c.val from rfl,readc z hzlen]
      have h := abs_add_le (value n (Storage.read (primal z) c.val) -
        S.primalResidual (observe S n z).1 (observe S n z).2 c)
        (S.primalResidual (observe S n z).1 (observe S n z).2 c)
      rw [sub_add_cancel] at h
      linarith only [h,he,ht,hsum]
    · let j : Fin S.p := ⟨i-S.N,by omega⟩
      have hj : S.N+j.val=i := by dsimp [j]; omega
      have he := hprice z hz hl j
      have ht := htight.1 j
      rw [← hj,readp z hzlen]
      have h := abs_add_le (value n (pt.residual n z j.val) -
        S.priceResidual (observe S n z).1 (observe S n z).2 j)
        (S.priceResidual (observe S n z).1 (observe S n z).2 j)
      rw [sub_add_cancel] at h
      linarith only [h,he,ht,hsum]

/-- The old all-live-states contract satisfies both new contracts. -/
theorem outward_of_accurate {primal : Provider} (h : PrimalAccurate q n a primal) :
    PrimalOutward q n a primal ∧ PrimalComplete q n a primal := by
  constructor
  · intro z hz hl
    exact ⟨(h z hz hl).1,fun c => Or.inl ((h z hz hl).2 c)⟩
  · intro z hz hl _ c
    exact (h z hz hl).2 c

end FinalCheck

theorem Correct.sound_checked (hf : Correct q n a extra f) (ha : Config q n a)
    {x : Reset.Input} (hx : Valid q n a extra (Reset.reset x))
    {res : FinalCheck.Provider} (hc : FinalCheck.SoundCheck q n a extra res)
    (gs : List (Fin K → Draw D)) (b : ℕ)
    {y} (hy : f.run a S.p S.q x b (FinalCheck.check a (FinalCheck.threshold t n) res) gs = some y) :
    Passes S t.η (observe S n y.val) := by
  have hv := hf.run_output ha hx _ gs b hy
  have hl : Live S n a y.val := by
    refine ⟨hv.2,?_⟩
    by_contra! hs
    have h := y.property
    simp [FinalCheck.check,hs] at h
  exact hc y.val hv.1 hl y.property

theorem Correct.almost_small [NeZero D] (hf : Correct q n a extra f) (ha : Config q n a)
    {x : Reset.Input} (hx : Retained q n a extra (Reset.reset x))
    (hzero : observe S n (Reset.reset x) = (0,0))
    {res : FinalCheck.Provider} (hc : FinalCheck.CompleteCheck q n a extra res)
    (retries : ℕ) :
    Almost ((tapePMF (Law.uniform (Fin K → Draw D)) (2*retries)).map
      (f.run a S.p S.q x (Cap.limit K (2/t.k))
        (FinalCheck.check a (FinalCheck.threshold t n) res)))
      (fun o => o ≠ none) (ENNReal.ofReal ((1/4 : ℝ)^retries)) := by
  let test := FinalCheck.check a (FinalCheck.threshold t n) res
  have h := hf.retry_test_small (fun y => test y = true) ha hx hzero
    (fun y hy hl hly => hc y hy hl hly) retries
  have he : (f.attempt a S.p S.q x (Cap.limit K (2/t.k)) test : (Fin K → Draw D) → _) =
      Cap.attempt (f.process a S.p S.q D) (a.fee S.p S.q)
        (Reset.reset x) (fun y => test y = true) (2/t.k) K := by
    funext g
    unfold Handlers.attempt Cap.attempt
    rw [Handlers.packedRun_eq]
    congr 1
    funext y
    split <;> simp_all only
  unfold Handlers.run
  change Almost ((tapePMF _ _).map (fun gs =>
    (Process.retry (f.attempt a S.p S.q x (Cap.limit K (2/t.k)) test)).run gs none)) _ _
  rw [he]
  exact h

end BlockFlow.Ipm.Nonlinear.Words.Runtime

/-! ## 2. Accurate sampling magnitudes

`ofGrid` truncates the exact `F(0)`, which a word program does not have. The
matrix and offset magnitudes stay the truncations of the exact rational data;
only the primal magnitude words are free. -/

namespace BlockFlow.Ipm.Nonlinear.Cap.Stored
open Engine Engine.FixedGrid BlockFlow.Rbcd SaddleSystem BlockFlow.Rbcd.Budget

variable {S : SaddleSystem} {D K : ℕ}

/-- Integer lower approximations of `|F 0|` on the grid `1/n`, with an error
small enough for the sampler budget. -/
structure SampleWords (t : Trial S D K) (n : ℕ) where
  primal : Fin S.N → ℕ
  error : ℝ
  lower : ∀ c, (primal c : ℝ) / n ≤ |S.F 0 c|
  close : ∀ c, |S.F 0 c| - (primal c : ℝ) / n ≤ error
  grid_le : 1 / (n : ℝ) ≤ error
  small : error * 2 ^ t.sampleBits ≤ 1

namespace SampleWords

variable {t : Trial S D K} {n : ℕ}

noncomputable def magnitudes (w : SampleWords t n) (hn : 0 < n) : SamplingMagnitudes S :=
  { SamplingMagnitudes.ofGrid S n hn with
    primal := fun c => (w.primal c : ℝ) / n
    primal_nonneg := fun _ => by positivity
    primal_le := w.lower }

/-- The literal truncation of `Setup`. -/
noncomputable def ofGrid (t : Trial S D K) (n : ℕ) (hn : 2 ^ t.sampleBits ≤ n) :
    SampleWords t n where
  primal c := Engine.FixedGrid.magnitude (truncateReal n (S.F 0 c))
  error := 1 / (n : ℝ)
  lower c := by
    have hn0 : 0 < n := Nat.one_le_two_pow.trans hn
    have h := (truncateReal_bound hn0 (S.F 0 c)).1
    rw [truncateReal_abs] at h
    rwa [truncateReal_magnitude]
  close c := by
    have hn0 : 0 < n := Nat.one_le_two_pow.trans hn
    have h := (truncateReal_bound hn0 (|S.F 0 c|)).2
    have h' := abs_sub_abs_le_abs_sub (|S.F 0 c|) (value n (truncateReal n (|S.F 0 c|)))
    rw [abs_sub_comm (value n _)] at h
    rw [truncateReal_abs,abs_abs] at h'
    rw [truncateReal_magnitude]
    exact h'.trans h.le
  grid_le := le_rfl
  small := by
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n from Nat.one_le_two_pow.trans hn)
    rw [div_mul_eq_mul_div,one_mul,div_le_one hn0]
    exact_mod_cast hn

/-- Words from two-sided approximations of `F(0)`: lower by `δ`, clip and
round down to the grid. The primal entries are those of
`SamplingMagnitudes.ofApprox` at error `2 * δ`, rounded down. -/
theorem of_approx (t : Trial S D K) {n : ℕ} (hn : 0 < n) (approx : Fin S.N → ℝ) (δ : ℝ)
    (hδ : 0 ≤ δ) (h : ∀ c, |approx c - S.F 0 c| ≤ δ)
    (hsmall : (2 * δ + 1 / (n : ℝ)) * 2 ^ t.sampleBits ≤ 1) :
    ∃ w : SampleWords t n, w.error = 2 * δ + 1 / (n : ℝ) ∧
      ∀ c, w.primal c = ⌊(n : ℝ) * max 0 (|approx c| - δ)⌋₊ := by
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have key (c : Fin S.N) :
      (⌊(n : ℝ) * max 0 (|approx c| - δ)⌋₊ : ℝ) / n ≤ |S.F 0 c| ∧
      |S.F 0 c| - (⌊(n : ℝ) * max 0 (|approx c| - δ)⌋₊ : ℝ) / n ≤ 2 * δ + 1 / n := by
    have ha := abs_le.mp ((abs_abs_sub_abs_le_abs_sub (approx c) (S.F 0 c)).trans (h c))
    set m := max 0 (|approx c| - δ) with hm
    have hm0 : 0 ≤ m := le_max_left _ _
    have hmF : m ≤ |S.F 0 c| := max_le (abs_nonneg _) (by linarith [ha.2])
    have hFm : |S.F 0 c| - 2 * δ ≤ m := le_trans (by linarith [ha.1]) (le_max_right _ _)
    have h1 := Nat.floor_le (show 0 ≤ (n:ℝ) * m by positivity)
    have h2 := Nat.lt_floor_add_one ((n:ℝ) * m)
    have h3 : (⌊(n : ℝ) * m⌋₊ : ℝ) / n ≤ m := (div_le_iff₀ hnr).mpr (by linarith)
    have h4 : m ≤ (⌊(n : ℝ) * m⌋₊ : ℝ) / n + 1 / n := by
      rw [← add_div,le_div_iff₀ hnr]
      linarith
    exact ⟨h3.trans hmF,by linarith⟩
  exact ⟨⟨fun c => ⌊(n : ℝ) * max 0 (|approx c| - δ)⌋₊, 2 * δ + 1 / n, fun c => (key c).1,
    fun c => (key c).2, by linarith, hsmall⟩, rfl, fun _ => rfl⟩

end SampleWords

/-- `Trial.grid` with the supplied sampling magnitudes. -/
noncomputable def Trial.gridWith (t : Trial S D K) (n : ℕ) (hn : 2 ^ t.sampleBits ≤ n)
    (w : SampleWords t n) : Precision t :=
  { t.grid n hn with
    mag := w.magnitudes (Nat.one_le_two_pow.trans hn)
    e := w.error
    cap_error := (t.grid n hn).cap_error.trans w.grid_le
    accurate := by
      have h := (t.grid n hn).accurate
      exact ⟨fun c j => (h.matrix c j).trans w.grid_le, fun j => (h.offset j).trans w.grid_le,
        w.close⟩
    sample := by
      have hn0 : 0 < n := Nat.one_le_two_pow.trans hn
      have ha : 0 < allowance t.ζ K := by unfold allowance; have := t.budget.gap; positivity
      have he : 0 ≤ w.error := (by positivity : (0:ℝ) ≤ 1 / (n:ℝ)).trans w.grid_le
      set X := (S.p+S.q : ℝ) * (2*(2048*t.U)^2) with hX
      set A := (1024*t.magnitude^4+1) * X with hA
      have hA0 : 0 ≤ A := by
        have : 0 ≤ X := by rw [hX]; positivity
        positivity
      have hb : A / allowance t.ζ K ≤ (2:ℝ) ^ t.sampleBits := BlockFlow.Gen.le_dyadicScale _
      have h1 := (div_le_iff₀ ha).mp hb
      have h2 := mul_le_mul_of_nonneg_left h1 he
      have h3 := mul_le_mul_of_nonneg_right w.small ha.le
      change (1024*t.magnitude^4*w.error + w.error) * X ≤ allowance t.ζ K
      calc
        _ = w.error * A := by rw [hA]; ring
        _ ≤ w.error * ((2:ℝ) ^ t.sampleBits * allowance t.ζ K) := h2
        _ = w.error * (2:ℝ) ^ t.sampleBits * allowance t.ζ K := by ring
        _ ≤ 1 * allowance t.ζ K := h3
        _ = _ := one_mul _ }

theorem Trial.gridWith_ofGrid (t : Trial S D K) (n : ℕ) (hn : 2 ^ t.sampleBits ≤ n) :
    t.gridWith n hn (SampleWords.ofGrid t n hn) = t.grid n hn := by
  have key : ∀ (q : Precision t) (m : SamplingMagnitudes S) (e : ℝ) (h1 : q.B - rate t.U (t.s*t.k) ≤ e)
      (h2 : m.Accurate e) (h3 : (1024*q.M^4*e + e) * ((S.p+S.q : ℝ) * (2*(2048*t.U)^2)) ≤
        allowance t.ζ K), m = q.mag → e = q.e →
      ({ q with mag := m, e := e, cap_error := h1, accurate := h2, sample := h3 } :
        Precision t) = q := by
    intro q m e h1 h2 h3 hm he
    subst hm he
    rfl
  apply key
  · have hn0 : 0 < n := Nat.one_le_two_pow.trans hn
    change _ = SamplingMagnitudes.ofGrid S n hn0
    unfold SampleWords.magnitudes
    have hp : (fun c => ((SampleWords.ofGrid t n hn).primal c : ℝ) / n) =
        (SamplingMagnitudes.ofGrid S n hn0).primal := by
      funext c
      change (Engine.FixedGrid.magnitude (truncateReal n (S.F 0 c)) : ℝ) / n =
        |value n (truncateReal n (S.F 0 c))|
      rw [truncateReal_magnitude,truncateReal_abs]
    simp only [hp]
  · rfl

end BlockFlow.Ipm.Nonlinear.Cap.Stored

namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Rbcd BlockFlow.Rbcd.Budget BlockFlow.Rbcd.BlockSolver BlockFlow.Ipm.Driver BlockFlow.Impl.Finite
open BlockFlow.Ipm.Nonlinear.Cap.Stored BlockFlow.Rbcd.SaddleSystem

variable {S : SaddleSystem} {D K n : ℕ} {t : Trial S D K}

def offsetWords (m : Fin S.N → ℕ) (c : Fin S.N) : Parts := (m c, 0)

noncomputable def Members.tableWith (S : SaddleSystem) (i : Fin S.q) (slot : Fin S.N → ℕ)
    (offset : Fin S.N → Parts) : List Members.Member :=
  (Setup.members S i).map fun c => (c.val, slot c, offset c)

noncomputable def LocalBlock.rowsWith (S : SaddleSystem) (n : ℕ) (slot : LocalBlock.Slots S)
    (offset : Fin S.N → Parts) : List LocalBlock.Data :=
  List.ofFn fun i : Fin S.q =>
    (Members.tableWith S i (slot i) offset, Incident.columns S n i (slot i))

noncomputable def Setup.initialWith (t : Trial S D K) (n : ℕ) (offset : Fin S.N → Parts) :
    Reset.Input :=
  Seed.image S n (Setup.layout t n) (PriceTable.ofGrid t n)
    (Sampler.ColumnMasses.canonicalGrid S n) (Setup.members S) offset

theorem LocalBlock.rowsWith_offset (slot : LocalBlock.Slots S) :
    LocalBlock.rowsWith S n slot (Setup.offset S n) = LocalBlock.rows S n slot := rfl

theorem Setup.initialWith_offset : Setup.initialWith t n (Setup.offset S n) = Setup.initial t n := rfl

theorem offsetWords_ofGrid (hn : 2 ^ t.sampleBits ≤ n) :
    offsetWords (SampleWords.ofGrid t n hn).primal = Setup.offset S n := by
  funext c
  change (Engine.FixedGrid.magnitude (truncateReal n (S.F 0 c)), 0) = truncateReal n |S.F 0 c|
  rw [truncateReal_magnitude]
  unfold truncateReal
  rw [if_pos (abs_nonneg _),abs_abs]

theorem Setup.config_with (hn : 2 ^ t.sampleBits ≤ n) (w : SampleWords t n) :
    Config (t.gridWith n hn w) n (Setup.layout t n) := by
  have hn0 : 0 < n := Nat.one_le_two_pow.trans hn
  refine ⟨hn0,rfl,(Setup.config hn).rate,Sampler.ColumnMasses.canonicalGrid S n,?_⟩
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩ :=
    Sampler.ColumnMasses.canonicalGrid_rep S hn0
  exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩

theorem Setup.initial_valid_with (hn : 2 ^ t.sampleBits ≤ n) (w : SampleWords t n) :
    InitialData (t.gridWith n hn w) n (Setup.layout t n)
      (Setup.initialWith t n (offsetWords w.primal)) := by
  have hn0 : 0 < n := Nat.one_le_two_pow.trans hn
  have hcfg := Setup.config_with hn w
  have h0 := Setup.initial_valid (t := t) hn
  let T := (t.gridWith n hn w).mag.system
  let cols := Sampler.ColumnMasses.canonicalGrid S n
  have ht : Sampler.SamplerTablesRep T n cols (Setup.layout t n).H (Setup.layout t n).tables := by
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩ :=
      Sampler.ColumnMasses.canonicalGrid_rep S hn0
    exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩
  have hp := PriceTable.ofGrid_rep t n
  have hw (j : Fin S.p) : (Seed.weight S n cols j : ℝ)/(n:ℝ)^2 =
      ∑ i, T.mBlock i j*T.bCoef 0 i := Seed.weighted_value hn0 ht j
  have hc (j : Fin S.p) :
      ((Seed.column S n (PriceTable.ofGrid t n) cols j).2.2.2.1 : ℝ)/(n:ℝ)^2 = T.priceRate 0 0 j ∧
      ((Seed.column S n (PriceTable.ofGrid t n) cols j).2.2.2.2 : ℝ)/(n:ℝ)^2 =
        200*T.aCoef 0 j*T.colTotal j := by
    unfold Seed.column
    rw [hp.column j]
    apply columnUpdate_mass T hn0 0 0 j
    · simp [value,raw]
    · change |value n (truncateReal n (S.g j))| = |(|value n (truncateReal n (S.g j))|)|
      rw [abs_abs]
    · exact hw j
    · exact PriceTable.column_total S hn0 j
  refine ⟨rfl,List.length_ofFn,rfl,rfl,h0.power,h0.fit,List.length_ofFn,?_,?_⟩
  · intro l
    have hread := congrFun (Engine.Coordinates.vector_materialize
      (Seed.leaf S n (PriceTable.ofGrid t n) cols (Setup.members S) (offsetWords w.primal))) l
    change ((Storage.read (List.ofFn (Seed.leaf S n (PriceTable.ofGrid t n) cols (Setup.members S)
      (offsetWords w.primal))) l.val : ℕ) : ℝ) / (n:ℝ)^2 = T.leafWeight 0 0 l
    change Storage.read (List.ofFn (Seed.leaf S n (PriceTable.ofGrid t n) cols (Setup.members S)
      (offsetWords w.primal))) l.val = Seed.leaf S n (PriceTable.ofGrid t n) cols (Setup.members S)
      (offsetWords w.primal) l at hread
    rw [hread]
    clear hread
    induction l using Fin.addCases with
    | right j =>
      simp only [Seed.leaf,Fin.addCases_right]
      exact (hc j).2.trans (Cache.leaf_col T 0 0 j).symm
    | left l =>
      induction l using Fin.addCases with
      | left j =>
        simp only [Seed.leaf,Fin.addCases_left]
        exact (hc j).1.trans (Cache.leaf_price T 0 0 j).symm
      | right i =>
        simp only [Seed.leaf,Fin.addCases_left,Fin.addCases_right]
        refine Eq.trans ?_ (Cache.leaf_block T 0 0 i).symm
        exact BlockMass.block_value (S := T) n hn0 i (Setup.members S i)
          (Setup.members_nodup T i) (Setup.mem_members T i)
          (fun _ => (0,0)) (offsetWords w.primal) 0 (by intros; simp [value,raw])
          (fun c _ => by
            change value n (offsetWords w.primal c) = (w.primal c : ℝ) / n
            simp [offsetWords,value,raw])
  · intro j
    have hread := congrFun (Engine.Coordinates.vector_materialize (Seed.weight S n cols)) j
    exact (congrArg (fun k : ℕ => (k:ℝ)/(n:ℝ)^2) hread).trans (hw j)

/-- The sampler grid already fixes the `F(0)` words finely enough for the price
corrections of the block transaction. -/
theorem fine_magnitudes (t : Trial S D K) {n : ℕ} (w : SampleWords t n) (hq : 0 < S.q) :
    51200*(BlockFlow.Ipm.Nonlinear.Refine.priceBound t.U)^3*(S.N:ℝ)*((S.p:ℝ)+1)^2*w.error ≤ t.priceTolerance := by
  have hU : 1 ≤ t.U := t.initial.one_le
  have hU0 : 0 ≤ t.U := zero_le_one.trans hU
  have hζ : 0 < t.ζ := t.budget.gap
  have hζU : t.ζ ≤ t.U := t.budget.gap_le.trans ((min_le_left _ _).trans t.initial.one_le)
  set a := allowance t.ζ K with haU
  have ha : 0 < a := by rw [haU]; unfold allowance; positivity
  have haU' : a ≤ t.U := by
    rw [haU]
    unfold allowance
    refine le_trans (div_le_self hζ.le ?_) hζU
    have : (0:ℝ) ≤ K := Nat.cast_nonneg _
    linarith
  have he : 0 ≤ w.error := (by positivity : (0:ℝ) ≤ 1 / (n:ℝ)).trans w.grid_le
  set X := (S.p+S.q : ℝ) * (2*(2048*t.U)^2) with hX
  set A := (1024*t.magnitude^4+1) * X with hA
  have hA0 : 0 ≤ A := by
    have : 0 ≤ X := by rw [hX]; positivity
    positivity
  have heA : w.error * A ≤ a := by
    have hb : A / a ≤ (2:ℝ) ^ t.sampleBits := BlockFlow.Gen.le_dyadicScale _
    have h1 := (div_le_iff₀ ha).mp hb
    refine (mul_le_mul_of_nonneg_left h1 he).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right w.small ha.le).trans_eq (one_mul _)
  set Y := BlockFlow.Ipm.Nonlinear.Refine.priceBound t.U with hY
  have hYv : Y = 2 + 3654*t.U := by
    rw [hY]
    unfold BlockFlow.Ipm.Nonlinear.Refine.priceBound BlockFlow.Ipm.Nonlinear.Refine.responseBound cutoff
    ring
  have hY0 : 0 ≤ Y := by rw [hYv]; positivity
  set c := 51200*Y^3*(S.N:ℝ)*((S.p:ℝ)+1)^2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hNp : (S.N:ℝ)*((S.p:ℝ)+1) ≤ t.U^2 := by
    have hd := t.initial.dim
    have hp : (0:ℝ) ≤ S.p := Nat.cast_nonneg _
    have hN : (S.N:ℝ) ≤ t.U - S.p := by linarith
    refine (mul_le_mul_of_nonneg_right hN (by positivity)).trans ?_
    rcases Nat.eq_zero_or_pos S.p with h | h
    · rw [h]
      simp only [Nat.cast_zero,sub_zero,zero_add,mul_one]
      nlinarith only [hU]
    · have h1 : (1:ℝ) ≤ S.p := by exact_mod_cast h
      nlinarith only [sq_nonneg (t.U - ((S.p:ℝ)+1)/2), h1, hU,
        mul_nonneg (sub_nonneg.mpr h1) (by positivity : (0:ℝ) ≤ 3*(S.p:ℝ)+1)]
  have hpq : (S.p:ℝ)+1 ≤ S.p+S.q := by
    have : (1:ℝ) ≤ S.q := by exact_mod_cast hq
    linarith
  have hmain : c*(4*(Y+1)) ≤ A := by
    have hM : 260*t.U ≤ t.magnitude := le_max_left _ _
    have hY3 : Y^3 ≤ (3656*t.U)^3 := pow_le_pow_left₀ hY0 (by rw [hYv]; linarith) 3
    have hY1 : Y+1 ≤ 3657*t.U := by rw [hYv]; linarith
    have hNpp : (S.N:ℝ)*((S.p:ℝ)+1)^2 ≤ t.U^2*(S.p+S.q) := by
      rw [sq,← mul_assoc]
      exact mul_le_mul hNp hpq (by positivity) (by positivity)
    have h1 : c*(4*(Y+1)) ≤
        51200*(3656*t.U)^3*(t.U^2*(S.p+S.q))*(4*(3657*t.U)) := by
      have e : c*(4*(Y+1)) = 51200*Y^3*((S.N:ℝ)*((S.p:ℝ)+1)^2)*(4*(Y+1)) := by rw [hc]; ring
      rw [e]
      gcongr
    refine h1.trans ?_
    have h2 : (1024*(260*t.U)^4) * X ≤ A := by
      rw [hA]
      refine mul_le_mul_of_nonneg_right ?_ (by rw [hX]; positivity)
      have := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 260*t.U) hM 4
      linarith
    refine le_trans ?_ h2
    rw [hX]
    have h3 : 0 ≤ t.U^6*((S.p:ℝ)+S.q) := by positivity
    ring_nf
    ring_nf at h3
    nlinarith only [h3]
  have h4 : c*w.error*(4*(Y+1)) ≤ a := by
    have := mul_le_mul_of_nonneg_left hmain he
    calc
      _ = w.error*(c*(4*(Y+1))) := by ring
      _ ≤ w.error*A := this
      _ ≤ a := heA
  have hP : c*w.error ≤ a/(4*(Y+1)) := (le_div_iff₀ (by positivity)).mpr h4
  have ha1 : a/(4*(Y+1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : t.U ≤ Y := by rw [hYv]; linarith
    linarith
  exact le_min (hP.trans ha1) hP

theorem LocalBlock.ready_with (hn : 2 ^ t.sampleBits ≤ n) (w : SampleWords t n)
    (hc : 2 ^ Correction.bits t ≤ n) {a : Layout} (ha : Config (t.gridWith n hn w) n a)
    {pt : PriceTable} (hp : pt.Rep t n) {slot : LocalBlock.Slots S} {f : LocalBlock.Oracle}
    (hf : LocalBlock.Accurate (t.gridWith n hn w) n a slot f) :
    BlockReady (t.gridWith n hn w) n a
      (LocalBlock.handler pt n (LocalBlock.rowsWith S n slot (offsetWords w.primal)) f) := by
  intro z hz hl i
  let q := t.gridWith n hn w
  let ans := f z i.val
  let offset := offsetWords w.primal
  let z' := Members.updated S i (slot i) z ans
  have hn0 : 0 < n := Nat.one_le_two_pow.trans hn
  have live : (∑ c, |(observe S n z).1 c|)+∑ j, |(observe S n z).2 j| < cutoff t.U :=
    lt_of_not_ge (fun h => (not_le.mpr hl.2) ((ha.stopped hz.1).mpr h))
  have resp : (fun c => value n (z' c)) =
      t.approx (observe S n z).1 (observe S n z).2 i := by
    funext c
    by_cases h : S.blk c=i
    · rw [show z' c = _ from Members.updated_on i (slot i) z ans c h]
      exact hf z hz hl i c h
    · rw [show z' c = _ from Members.updated_off i (slot i) z ans c h,
        t.region.off _ _ hl.1 live i c h]
      rfl
  have hr : Storage.read (LocalBlock.rowsWith S n slot offset) i.val =
      (Members.tableWith S i (slot i) offset,Incident.columns S n i (slot i)) := by
    simp [LocalBlock.rowsWith,Storage.read,Coordinates.read,i.isLt]
  have hoff : ∀ c, value n (offset c) = q.mag.system.F 0 c := by
    intro c
    change value n (offset c) = (w.primal c : ℝ) / n
    simp [offset,offsetWords,value,raw]
  have old := Members.current_of hn0 q offset hoff i (slot i) z
  have new := Members.next_of hn0 q offset hoff i (slot i) z ans
  have hw := Members.writes_match S n i (slot i) z ans
  have hw' : Members.writes ans (Members.tableWith S i (slot i) offset) =
      Members.writes ans (Members.table S n i (slot i)) := by
    simp [Members.writes,Members.tableWith,Members.table,List.map_map,Function.comp_def]
  have hclose : ∀ c, abs (abs (q.mag.primal c) - abs (value n (truncateReal n (S.F 0 c))))
      ≤ w.error := by
    intro c
    change abs (abs ((w.primal c : ℝ) / n) - abs (value n (truncateReal n (S.F 0 c)))) ≤ w.error
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (w.primal c : ℝ) / n),truncateReal_abs]
    have h1 := w.lower c
    have h2 := w.close c
    have h3 : (⌊(n:ℝ)*|S.F 0 c|⌋₊ : ℝ) / n ≤ |S.F 0 c| := by
      have h := (truncateReal_bound hn0 (S.F 0 c)).1
      rwa [truncateReal_abs] at h
    have h4 : |S.F 0 c| - (⌊(n:ℝ)*|S.F 0 c|⌋₊ : ℝ) / n ≤ w.error := by
      have h := ((SampleWords.ofGrid t n hn).close c).trans w.grid_le
      change |S.F 0 c| - (Engine.FixedGrid.magnitude (truncateReal n (S.F 0 c)) : ℝ) / n
        ≤ w.error at h
      rwa [truncateReal_magnitude] at h
    rw [abs_le]
    constructor <;> linarith
  have he : 0 ≤ w.error := (by positivity : (0:ℝ) ≤ 1 / (n:ℝ)).trans w.grid_le
  have he' : LocalBlock.handler pt n (LocalBlock.rowsWith S n slot offset) f z i.val =
      (Members.writes ans (Members.table S n i (slot i)),
        blockBatchOutput pt n pt.1 (Members.norm n (Members.current z)
            (Members.tableWith S i (slot i) offset))
          (Members.norm n (Members.nextWord ans) (Members.tableWith S i (slot i) offset))
          (Members.base n (Members.current z) (Members.tableWith S i (slot i) offset))
          (Members.base n (Members.nextWord ans) (Members.tableWith S i (slot i) offset)) z
          ((Incident.support S i).map fun j =>
            Incident.item n z ans (Incident.column S n i (slot i) j))) := by
    unfold LocalBlock.handler LocalBlock.emit
    rw [hr]
    simp only [Incident.items_columns]
    exact Prod.ext hw' rfl
  dsimp only
  rw [he']
  exact blockBatch_ready_of t hn hc (q := q) ⟨rfl,rfl,rfl,rfl⟩ he hclose
    (fine_magnitudes t w (Fin.pos i)) hz.2 hp i z' _ _ _ _ _ _ _ hl.1 live hp.cap
    (Incident.support_nodup S i) (Incident.support_mem S i)
    (fun j _ => Incident.item_grid t hn z i (slot i) ans z'
      (fun c h => congrArg (value n) (Members.updated_on i (slot i) z ans c h).symm) j)
    old.1 new.1 old.2 new.2 resp (Members.updated_off i (slot i) z ans) hw.1 hw.2

theorem handlers_correct_with (t : Trial S D K) {n : ℕ} (hs : 2 ^ t.sampleBits ≤ n)
    (w : SampleWords t n) (hp : 2 ^ t.predictBits ≤ n) {pt : PriceTable} (ht : pt.Rep t n)
    {a : Layout} (ha : Config (t.gridWith n hs w) n a) {block : BlockHandler}
    (hb : BlockReady (t.gridWith n hs w) n a block) :
    Correct (t.gridWith n hs w) n a (CacheRep (t.gridWith n hs w) n) (handlers pt n block) := by
  have hc {z : Mutable} (h : CacheRep (t.gridWith n hs w) n z) : CacheRep (t.grid n hs) n z :=
    ⟨h.dot,h.weight⟩
  refine ⟨?_,?_,?_⟩
  · intro z hz hl j
    have hlive : (∑ c, |(observe S n z).1 c|)+∑ j, |(observe S n z).2 j| < cutoff t.U :=
      lt_of_not_ge (fun h => (not_le.mpr hl.2) ((ha.stopped hz.1).mpr h))
    have h := PriceTable.update_valid t hs hp ht (hc hz.2) hl.1 hlive j
    exact ⟨h.key,h.close,h.price,h.column⟩
  · intro z hz hl i
    obtain ⟨target,h,_,_⟩ := hb z hz hl i
    exact ⟨target,h⟩
  · intro z hz hl l
    induction l using Fin.addCases with
    | left j =>
      simpa only [Handlers.act,Fin.addCases_left,handlers] using
        PriceTable.update_cache (t.gridWith n hs w) pt hz.1.toBuffers hz.2 (a.shape S.p S.q) j
    | right i =>
      obtain ⟨target,h,hcover,hd⟩ := hb z hz hl i
      simpa only [Handlers.act,Fin.addCases_right,handlers] using
        hz.2.block_of_delta hz.1.toBuffers (a.shape S.p S.q) i _ _ target h hcover hd

/-! ## 3. Local slot orders -/

/-- Member slots from any ordering of each fiber. -/
def slotsBy (S : SaddleSystem) (size : Fin S.q → ℕ) (order : ∀ i, Fiber S i ≃ Fin (size i)) :
    LocalBlock.Slots S := fun i a =>
  if h : S.blk a = i then (order i ⟨a, h⟩).val else 0

namespace CallSetup
open BlockFlow.Ipm.Nonlinear.Refine BlockFlow.Ipm.Nonlinear.Cache.Live

theorem slots_eq_slotsBy (S : SaddleSystem) :
    slots S = slotsBy S (fun i => Fintype.card (Fiber S i))
      (fun i => BlockFlow.Ipm.Nonlinear.Oracle.fiberIndex S i) := by
  rfl

/-- The reference answer buffer in an arbitrary member order. -/
noncomputable def answerBy (S : SaddleSystem) (size : Fin S.q → ℕ)
    (order : ∀ i, Fiber S i ≃ Fin (size i)) (n : ℕ) (response : Response S) :
    LocalBlock.Oracle := fun z b =>
  if h : b < S.q then
    let i : Fin S.q := ⟨b, h⟩
    let w := response (observe S n z).1 (observe S n z).2 i
    List.ofFn fun j => truncateReal n (w ((order i).symm j).val)
  else []

theorem answerBy_accurate (S : SaddleSystem) {D K : ℕ} {t : Trial S D K}
    (size : Fin S.q → ℕ) (order : ∀ i, Fiber S i ≃ Fin (size i)) (n : ℕ)
    (response : Response S) (q : Precision t) (a : Layout)
    (h : ∀ r v i c, S.blk c = i →
      value n (truncateReal n (response r v i c)) = t.approx r v i c) :
    LocalBlock.Accurate q n a (slotsBy S size order) (answerBy S size order n response) := by
  intro z _ _ i c hc
  have hv : value n (Storage.read (answerBy S size order n response z i.val)
      (slotsBy S size order i c)) =
        value n (truncateReal n (response (observe S n z).1 (observe S n z).2 i c)) := by
    simp [answerBy,slotsBy,hc,i.isLt,Storage.read,Coordinates.read]
  rw [hv]
  exact h _ _ i c hc

end CallSetup

/-- Answers on empty blocks are never read. -/
theorem LocalBlock.accurate_skip_empty {a : Layout} {q : Precision t}
    {slot : LocalBlock.Slots S} {f : LocalBlock.Oracle}
    (h : LocalBlock.Accurate q n a slot f) :
    LocalBlock.Accurate q n a slot (fun z b =>
      if hb : b < S.q then (if Setup.members S ⟨b, hb⟩ = [] then [] else f z b) else f z b) := by
  intro z hz hl i c hc
  have hne : Setup.members S ⟨i.val,i.isLt⟩ ≠ [] := by
    intro he
    have hm : c ∈ Setup.members S i := (Members.member_mem S i c).mpr hc
    rw [show Setup.members S i = [] from he] at hm
    exact List.not_mem_nil hm
  simp only [dif_pos i.isLt,if_neg hne]
  exact h z hz hl i c hc

end BlockFlow.Ipm.Nonlinear.Words.Runtime

namespace BlockFlow.Word.Trial
open BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Ipm.Saddle BlockFlow.Gen.Curvature
open BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.Refine BlockFlow.Ipm.Nonlinear.Cache.Live
open BlockFlow.Word.Eval SaddleSystem BlockFlow.Rbcd.BlockSolver

/-- The block cost family of an instance, block `B` listing its loads in the
order `index B`. -/
noncomputable def blockFamily (I : BlockInstance) (width : Fin I.K → ℕ)
    (index : ∀ B, {j : Fin I.J // I.block j = B} ≃ Fin (width B)) : Family where
  K := I.K
  width := width
  cost B u := I.cost B (fun j => if h : I.block j = B then u (index B ⟨j, h⟩) else 1)

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ} (c : Call d q overlap)

/-- `order` lists the members of saddle block `i` in the order of the loads of
cost block `B`. -/
def LoadOrder (i : Fin c.saddle.q) (B : Fin I.K) {l : ℕ}
    (index : {j : Fin I.J // I.block j = B} ≃ Fin l) (order : Fiber c.saddle i ≃ Fin l) : Prop :=
  Oracle.blockAt (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le i = .inr (.inr B) ∧
    ∀ j : {j : Fin I.J // I.block j = B},
      Oracle.coordAt (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le (order.symm (index j)).val =
        .inr (.inr j.val)

theorem exists_loadOrder (i : Fin c.saddle.q) (B : Fin I.K) {l : ℕ}
    (index : {j : Fin I.J // I.block j = B} ≃ Fin l)
    (h : Oracle.blockAt (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le i = .inr (.inr B)) :
    ∃ order : Fiber c.saddle i ≃ Fin l, LoadOrder c i B index order := by
  have hmem (j : {j : Fin I.J // I.block j = B}) :
      c.saddle.blk (Ipm.Saddle.coordNum I (Sum.inr (Sum.inr j.1))) = i := by
    change Ipm.Saddle.blockNum I (blkOf I ((Ipm.Saddle.coordNum I).symm
      (Ipm.Saddle.coordNum I (Sum.inr (Sum.inr j.1))))) = i
    rw [Equiv.symm_apply_apply]
    have e : blkOf I (Sum.inr (Sum.inr j.1)) = Sum.inr (Sum.inr B) :=
      congrArg (fun B => Sum.inr (Sum.inr B)) j.2
    rw [e, ← h]
    exact Equiv.apply_symm_apply _ _
  let g : {j : Fin I.J // I.block j = B} → Fiber c.saddle i := fun j =>
    ⟨Ipm.Saddle.coordNum I (Sum.inr (Sum.inr j.1)),hmem j⟩
  have hg : Function.Bijective g := by
    constructor
    · intro j k hjk
      have hv := (Ipm.Saddle.coordNum I).injective (congrArg Subtype.val hjk)
      exact Subtype.ext (Sum.inr.inj (Sum.inr.inj hv))
    · intro a
      have hk : blkOf I ((Ipm.Saddle.coordNum I).symm a.1) = .inr (.inr B) := by
        have hc : Ipm.Saddle.blockNum I (blkOf I ((Ipm.Saddle.coordNum I).symm a.1)) = i := a.2
        rw [← h]
        exact (Equiv.apply_eq_iff_eq (Ipm.Saddle.blockNum I)).mp
          (hc.trans (Equiv.apply_symm_apply _ _).symm)
      rcases he : (Ipm.Saddle.coordNum I).symm a.1 with e | e | j
      · rw [he] at hk; exact absurd hk (by simp [blkOf])
      · rw [he] at hk; exact absurd hk (by simp [blkOf])
      · rw [he] at hk
        have hj : I.block j = B := by simpa [blkOf] using hk
        refine ⟨⟨j,hj⟩,Subtype.ext ?_⟩
        change Ipm.Saddle.coordNum I (Sum.inr (Sum.inr j)) = a.1
        rw [← he,Equiv.apply_symm_apply]
  refine ⟨(Equiv.ofBijective g hg).symm.trans index,h,fun j => ?_⟩
  have e : ((Equiv.ofBijective g hg).symm.trans index).symm (index j) = g j := by
    simp [Equiv.symm_trans_apply]
  rw [e]
  exact Equiv.symm_apply_apply _ _

/-- The local cost in the load order is the cost family's block cost. -/
theorem localC_eq_family (width : Fin I.K → ℕ)
    (index : ∀ B, {j : Fin I.J // I.block j = B} ≃ Fin (width B))
    (i : Fin c.saddle.q) (B : Fin I.K) (order : Fiber c.saddle i ≃ Fin (width B))
    (h : LoadOrder c i B (index B) order) :
    localC c i order = (blockFamily I width index).cost B := by
  obtain ⟨hB,hc⟩ := h
  funext z
  unfold localC Oracle.localCost
  rw [hB]
  change I.cost B _ = I.cost B _
  congr 1
  funext j
  by_cases hj : I.block j = B
  · have hk := hc ⟨j,hj⟩
    have hv : (order.symm (index B ⟨j,hj⟩)).val = Ipm.Saddle.coordNum I (Sum.inr (Sum.inr j)) := by
      change (Ipm.Saddle.coordNum I).symm (order.symm (index B ⟨j,hj⟩)).val =
        .inr (.inr j) at hk
      rw [← hk,Equiv.apply_symm_apply]
    have hm : c.saddle.blk (Ipm.Saddle.coordNum I (Sum.inr (Sum.inr j))) = i :=
      hv ▸ (order.symm (index B ⟨j,hj⟩)).2
    have ho : order ⟨Ipm.Saddle.coordNum I (Sum.inr (Sum.inr j)),hm⟩ = index B ⟨j,hj⟩ := by
      rw [show (⟨Ipm.Saddle.coordNum I (Sum.inr (Sum.inr j)),hm⟩ : Fiber c.saddle i) =
        order.symm (index B ⟨j,hj⟩) from Subtype.ext hv.symm,Equiv.apply_symm_apply]
    rw [dif_pos hj]
    unfold Oracle.extendLoad
    dsimp only
    split
    · rename_i hm'
      exact congrArg z ho
    · rename_i hm'
      exact absurd hm hm'
  · rw [dif_neg hj]
    exact Oracle.extendLoad_outside c.hyp _ i order hB z j hj

end BlockFlow.Word.Trial

/-! ## 4. A call mounted from any `CallApprox` response -/

namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Ipm.Saddle
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Cap.Stored BlockFlow.Ipm.Nonlinear.Cache.Live
open BlockFlow.Ipm.Driver BlockFlow.Impl.Finite BlockFlow.Algo BlockFlow.Gen
open Engine.Independent Engine.Stochastic SaddleSystem BlockFlow.Rbcd.BlockSolver

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap k : ℕ}

/-- `Local` without the grouped-implementation requirement and with free
accurate sampling magnitudes. -/
structure ApproxLocal (c : Call d q overlap) (hk : BlockWidth I k) where
  n : ℕ
  enough : 2 ^ bits c hk ≤ n
  response : Response c.saddle
  approximate : CallApprox c k (storedResponse c n response)
  words : SampleWords (ofCall c k hk (storedResponse c n response) approximate) n
  block : BlockHandler
  evaluate : FinalCheck.Provider

namespace ApproxLocal
variable {c : Call d q overlap} {hk : BlockWidth I k} (l : ApproxLocal c hk)

noncomputable def trial : Trial c.saddle (callPlan c k).D (callPlan c k).K :=
  ofCall c k hk (storedResponse c l.n l.response) l.approximate

theorem grid : 2 ^ Setup.bits l.trial ≤ l.n :=
  (Nat.pow_le_pow_right (by decide : 0 < 2)
    (le_max_right (storedBits c k) (Setup.bits l.trial))).trans l.enough

theorem sample : 2 ^ l.trial.sampleBits ≤ l.n := Setup.sample_grid l.grid

noncomputable def precision : Precision l.trial := l.trial.gridWith l.n l.sample l.words
noncomputable def layout : Layout := Setup.layout l.trial l.n
noncomputable def table : PriceTable := PriceTable.ofGrid l.trial l.n

noncomputable def program : Program :=
  assemble c.saddle.p c.saddle.q l.n l.layout
    (Setup.initialWith l.trial l.n (offsetWords l.words.primal))
    (Cap.limit (callPlan c k).K (2 / l.trial.k)) (FinalCheck.threshold l.trial l.n)
    l.table l.block
    (FinalCheck.fromF (PrimalTable.canonical c.saddle l.n) l.n
      (truncateReal l.n c.saddle.mu) l.evaluate)

/-- The complete residual list of the mounted program. -/
noncomputable def residuals : FinalCheck.Provider :=
  FinalCheck.withPrices l.table l.n
    (FinalCheck.fromF (PrimalTable.canonical c.saddle l.n) l.n
      (truncateReal l.n c.saddle.mu) l.evaluate)

structure Ready : Prop where
  block : BlockReady l.precision l.n l.layout l.block
  sound : FinalCheck.SoundCheck l.precision l.n l.layout (CacheRep l.precision l.n) l.residuals
  complete : FinalCheck.CompleteCheck l.precision l.n l.layout (CacheRep l.precision l.n)
    l.residuals

theorem predict (l : ApproxLocal c hk) : 2 ^ l.trial.predictBits ≤ l.n :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) ((le_max_right _ _).trans (le_max_left _ _))).trans
    l.grid

theorem priceBits (l : ApproxLocal c hk) : 2 ^ l.trial.priceResidualBits ≤ l.n :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) ((le_max_left _ _).trans (le_max_right _ _))).trans
    l.grid

theorem correct (h : l.Ready) :
    Correct l.precision l.n l.layout (CacheRep l.precision l.n)
      (handlers l.table l.n l.block) :=
  handlers_correct_with l.trial l.sample l.words l.predict (PriceTable.ofGrid_rep l.trial l.n)
    (Setup.config_with l.sample l.words) h.block

/-- The `Installed.sound` of the general mount. -/
theorem sound (h : l.Ready) (gs : List (Fin (callPlan c k).K → Draw (callPlan c k).D))
    {y : Mutable} (hy : l.program.execute gs = some y) :
    Passes c.saddle l.trial.η (observe c.saddle l.n y) := by
  have ha : Config l.precision l.n l.layout := Setup.config_with l.sample l.words
  have hx : InitialData l.precision l.n l.layout
      (Setup.initialWith l.trial l.n (offsetWords l.words.primal)) :=
    Setup.initial_valid_with l.sample l.words
  obtain ⟨hr,hz⟩ := hx.reset ha.positive
  unfold Program.execute at hy
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hy
  exact Correct.sound_checked (l.correct h) ha ⟨hr,by rw [hz]; exact c.saddle.lo_neg⟩ h.sound
    gs _ hv

/-- The `Installed.almost` of the general mount. -/
theorem almost (h : l.Ready) (r : ℕ) :
    Almost ((tapePMF (Law.uniform (Fin (callPlan c k).K → Draw (callPlan c k).D))
      (2 * r)).map l.program.execute) (fun o => o ≠ none) (ENNReal.ofReal ((1/4 : ℝ) ^ r)) := by
  have ha : Config l.precision l.n l.layout := Setup.config_with l.sample l.words
  have hx : InitialData l.precision l.n l.layout
      (Setup.initialWith l.trial l.n (offsetWords l.words.primal)) :=
    Setup.initial_valid_with l.sample l.words
  obtain ⟨hr,hz⟩ := hx.reset ha.positive
  have hy := Correct.almost_small (l.correct h) ha hr hz h.complete r
  unfold Almost at hy ⊢
  have hex : (l.program.execute : List (Fin (callPlan c k).K → Draw (callPlan c k).D) → _) =
      fun gs => ((handlers l.table l.n l.block).run l.layout
      c.saddle.p c.saddle.q (Setup.initialWith l.trial l.n (offsetWords l.words.primal))
      (Cap.limit (callPlan c k).K (2 / l.trial.k))
      (FinalCheck.check l.layout (FinalCheck.threshold l.trial l.n) l.residuals) gs).map
        Subtype.val := rfl
  rw [hex]
  rw [PMF.toOuterMeasure_map_apply] at hy ⊢
  simpa only [Set.preimage_setOf_eq,ne_eq,Option.map_eq_none_iff] using hy

noncomputable def decode (h : l.Ready)
    (gs : List (Fin (callPlan c k).K → Draw (callPlan c k).D)) : Option c.Accepted :=
  match e : l.program.execute gs with
  | none => none
  | some y => some ⟨observe c.saddle l.n y, l.sound h gs e⟩

/-- The solver law consumed by `Refine.Solver.draw`. -/
noncomputable def law (h : l.Ready) (r : ℕ) : PMF (Option c.Accepted) :=
  (tapePMF (Law.uniform (Fin (callPlan c k).K → Draw (callPlan c k).D)) (2 * r)).map
    (l.decode h)

theorem law_almost (h : l.Ready) (r : ℕ) :
    Almost (l.law h r) (fun o => o ≠ none) (ENNReal.ofReal ((1/4 : ℝ) ^ r)) := by
  have hn (gs : List (Fin (callPlan c k).K → Draw (callPlan c k).D)) :
      l.decode h gs = none ↔ l.program.execute gs = none := by
    unfold decode
    split <;> simp_all
  have hx := l.almost h r
  unfold law
  unfold Almost at hx ⊢
  rw [PMF.toOuterMeasure_map_apply] at hx ⊢
  simpa only [Set.preimage_setOf_eq,ne_eq,hn] using hx

end ApproxLocal

/-- The old mounted call is a special case. -/
noncomputable def Local.toApprox {c : Call d q overlap} {hk : BlockWidth I k} (l : Local c hk) :
    ApproxLocal c hk :=
  ⟨l.n, l.enough, l.response, l.approximate,
    SampleWords.ofGrid _ l.n (Setup.sample_grid l.grid), l.block, l.evaluate⟩

theorem Local.toApprox_program {c : Call d q overlap} {hk : BlockWidth I k} (l : Local c hk) :
    l.toApprox.program = l.program := by
  change assemble c.saddle.p c.saddle.q l.n _
    (Setup.initialWith l.trial l.n (offsetWords (SampleWords.ofGrid l.trial l.n
      (Setup.sample_grid l.grid)).primal)) _ _ _ _ _ = _
  rw [offsetWords_ofGrid]
  rfl

theorem Local.toApprox_ready {c : Call d q overlap} {hk : BlockWidth I k} (l : Local c hk)
    (h : l.Ready) : l.toApprox.Ready := by
  have hs := Setup.sample_grid l.grid
  have hpr : 2 ^ l.trial.priceResidualBits ≤ l.n :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) ((le_max_left _ _).trans (le_max_right _ _))).trans
      l.grid
  have hpm : 2 ^ l.trial.primalResidualBits ≤ l.n :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) ((le_max_right _ _).trans (le_max_right _ _))).trans
      l.grid
  have he : l.toApprox.precision = l.trial.grid l.n hs := Trial.gridWith_ofGrid _ _ _
  have ha : Config (l.trial.grid l.n hs) l.n l.layout := Setup.config hs
  have hacc := FinalCheck.fromF_accurate_grid l.trial hs hpm ha
    (PrimalTable.canonical_rep c.saddle l.n) rfl h.evaluate
  obtain ⟨ho,hcp⟩ := FinalCheck.outward_of_accurate hacc
  obtain ⟨h1,h2⟩ := FinalCheck.checks_of_primal ha (PriceTable.ofGrid_rep l.trial l.n)
    (price_residual_budget_grid l.trial hs hpr) ho hcp
  refine ⟨?_,?_,?_⟩
  · rw [he]; exact h.block
  · rw [he]; exact h1
  · rw [he]; exact h2

variable (c : Call d q overlap) (hk : BlockWidth I k)

noncomputable def mountApprox (n : ℕ) (enough : 2 ^ bits c hk ≤ n) (response : Response c.saddle)
    (approximate : CallApprox c k (storedResponse c n response))
    (words : SampleWords (ofCall c k hk (storedResponse c n response) approximate) n)
    (slot : LocalBlock.Slots c.saddle) (f : LocalBlock.Oracle) (g : FinalCheck.Provider) :
    ApproxLocal c hk where
  n := n
  enough := enough
  response := response
  approximate := approximate
  words := words
  block := LocalBlock.handler
    (PriceTable.ofGrid (ofCall c k hk (storedResponse c n response) approximate) n) n
    (LocalBlock.rowsWith c.saddle n slot (offsetWords words.primal)) f
  evaluate := g

/-- The old `mount` is `mountApprox` at the common denominator with the
truncated magnitudes. -/
theorem mount_toApprox (response : Response c.saddle) (slot : LocalBlock.Slots c.saddle)
    (f : LocalBlock.Oracle) (g : FinalCheck.Provider)
    (h : GroupedImplementation c k (storedTolerance c k) response) :
    (mount c hk response slot f g h).toApprox =
      mountApprox c hk (denominator c hk) (enough c hk) response
        (mount c hk response slot f g h).approximate
        (SampleWords.ofGrid _ (denominator c hk)
          (Setup.sample_grid (mount c hk response slot f g h).grid)) slot f g := by
  unfold mountApprox
  rw [offsetWords_ofGrid]
  rfl

theorem mountApprox_ready {n : ℕ} {enough : 2 ^ bits c hk ≤ n} {response : Response c.saddle}
    {approximate : CallApprox c k (storedResponse c n response)}
    {words : SampleWords (ofCall c k hk (storedResponse c n response) approximate) n}
    {slot : LocalBlock.Slots c.saddle} {f : LocalBlock.Oracle} {g : FinalCheck.Provider} :
    let l := mountApprox c hk n enough response approximate words slot f g
    2 ^ Correction.bits l.trial ≤ n →
    LocalBlock.Accurate l.precision n l.layout slot f →
    FinalCheck.PrimalOutward l.precision n l.layout
      (FinalCheck.fromF (PrimalTable.canonical c.saddle n) n (truncateReal n c.saddle.mu) g) →
    FinalCheck.PrimalComplete l.precision n l.layout
      (FinalCheck.fromF (PrimalTable.canonical c.saddle n) n (truncateReal n c.saddle.mu) g) →
    l.Ready := by
  intro l hc hf ho hcp
  have ha : Config l.precision l.n l.layout := Setup.config_with l.sample l.words
  obtain ⟨h1,h2⟩ := FinalCheck.checks_of_primal ha (PriceTable.ofGrid_rep l.trial l.n)
    (price_residual_budget_grid l.trial l.sample l.priceBits) ho hcp
  refine ⟨?_,h1,h2⟩
  exact LocalBlock.ready_with l.sample l.words hc ha (PriceTable.ofGrid_rep l.trial l.n) hf

/-- A grid twice the common denominator leaves room for approximate
magnitudes, and keeps every precision requirement of `mountApprox_ready`. -/
theorem double_denominator (response : Response c.saddle)
    (approximate : CallApprox c k (storedResponse c (2 * denominator c hk) response)) :
    let t := ofCall c k hk (storedResponse c (2 * denominator c hk) response) approximate
    2 ^ bits c hk ≤ 2 * denominator c hk ∧ 2 ^ (t.sampleBits + 1) ≤ 2 * denominator c hk ∧
      2 ^ Correction.bits t ≤ 2 * denominator c hk ∧
      2 ^ t.predictBits ≤ 2 * denominator c hk ∧
      2 ^ t.priceResidualBits ≤ 2 * denominator c hk := by
  intro t
  have hd : 2 * denominator c hk =
      2 ^ (max (bits c hk) (Correction.bits (reference c hk)) + 1) := by
    unfold denominator
    rw [pow_succ,Nat.mul_comm]
  have hs : t.sampleBits = (reference c hk).sampleBits := rfl
  have hp : t.predictBits = (reference c hk).predictBits := rfl
  have hr : t.priceResidualBits = (reference c hk).priceResidualBits := rfl
  have hcb : Correction.bits t = Correction.bits (reference c hk) := rfl
  have hle {x : ℕ} (hx : x ≤ max (bits c hk) (Correction.bits (reference c hk)) + 1) :
      2 ^ x ≤ 2 * denominator c hk := hd ▸ Nat.pow_le_pow_right (by decide) hx
  have hb : Setup.bits (reference c hk) ≤ bits c hk := le_max_right _ _
  unfold Setup.bits at hb
  refine ⟨hle (by omega),hle (by omega),hle (by omega),hle (by omega),hle (by omega)⟩

/-- The exact derivative oracle meets the two residual contracts, so they are
satisfiable. -/
theorem exact_primal_contracts {D K n : ℕ} {S : SaddleSystem} (t : Trial S D K)
    (hs : 2 ^ t.sampleBits ≤ n) (hp : 2 ^ t.primalResidualBits ≤ n) (w : SampleWords t n)
    (a : Layout) (ha : Config (t.gridWith n hs w) n a) :
    let primal := FinalCheck.fromF (PrimalTable.canonical S n) n (truncateReal n S.mu)
      (Exact.evaluate S n)
    FinalCheck.PrimalOutward (t.gridWith n hs w) n a primal ∧
      FinalCheck.PrimalComplete (t.gridWith n hs w) n a primal := by
  intro primal
  have hn : 0 < n := Nat.one_le_two_pow.trans hs
  have hF : FinalCheck.FAccurate (t.gridWith n hs w) n a (Exact.evaluate S n) := by
    intro z _ _
    refine ⟨List.length_ofFn,fun c => ?_⟩
    have hM : 1 ≤ (t.grid n hs).M := by
      have h := (t.grid n hs).cover
      unfold cutoff at h
      linarith [t.initial.one_le]
    have hδ : 1/(n:ℝ)≤5*(t.grid n hs).M*(1/(n:ℝ)) := by
      simpa using mul_le_mul_of_nonneg_right (by linarith : 1 ≤ 5*(t.grid n hs).M)
        (by positivity : 0≤1/(n:ℝ))
    simp only [Exact.evaluate,Storage.read,Coordinates.read]
    rw [List.getElem?_eq_getElem (by simp),List.getElem_ofFn,Option.getD_some]
    exact (truncateReal_bound hn _).2.le.trans (hδ.trans (primal_residual_budget_grid t hs hp))
  exact FinalCheck.outward_of_accurate (FinalCheck.fromF_accurate ha
    (PrimalTable.canonical_rep S n) rfl (primal_residual_budget_grid t hs hp) hF)

end BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup

/-! ## 5. The resident loop with a read-only context

The context is held beside the resident state and is never copied per draw:
the callback receives it together with the addressable selection and returns
both unchanged. -/

namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.TickWords.Context
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open MachineKit.Control Formalgo Formalgo.Lib.IR MachineKit.Portable

set_option synthInstance.maxSize 16384

abbrev Provider (Ctx : Type) := Ctx × Selected → List Parts

variable {Ctx : Type} [MachineKit.Control.Layout Ctx] [Formalgo.Code Ctx ℕ]

/-- The context-free callback seen by the existing loop, with the public
response cap. -/
def fix (f : Provider Ctx) (ctx : Ctx) : Answer.Provider :=
  Resident.BoundedAnswer.output (fun s => f (ctx, s))

def output (f : Provider Ctx) (x : Ctx × Resident.State) : Ctx × Resident.State :=
  (x.1, Resident.Loop.output (fix f x.1) x.2)

/-- Work of one active tick when a callback call costs `fee`. -/
def tickWork (f : Provider Ctx) (fee : Ctx × Selected → ℕ) (ctx : Ctx) (x : Resident.State) : ℕ :=
  let s := select (Resident.request x)
  CappedSelect.work (Resident.request x).1 +
    (1 + (if Answer.activeBlock s then fee (ctx, s) + 3 * (f (ctx, s)).length + 5 else 1) +
      dispatchWork (s, Answer.answer (fix f ctx) s) + 1) + 2

def meter (f : Provider Ctx) (fee : Ctx × Selected → ℕ) (x : Ctx × Resident.State) : ℕ :=
  Countdown.metered Resident.remaining Resident.status (Resident.activeStep (fix f x.1))
    (tickWork f fee x.1) x.2

variable [Loader Ctx] [MachineKit.Control.Layout.MetricBound Ctx] {f : Provider Ctx}

noncomputable def loopRegion (answer : VerifiedRegion (fun x : Ctx × Selected => (x, f x))) :
    VerifiedRegion (output f) := by
  exact (BlockFlow.Word.Trial.ContextLoop.loopRegion answer).congr (fun _ => rfl)

theorem loopRegion_cost (answer : VerifiedRegion (fun x : Ctx × Selected => (x, f x))) :
    ∃ C : ℕ, ∀ x, (loopRegion answer).plan.cost x ≤ C * meter f answer.plan.cost x + C := by
  refine ⟨21, fun x => ?_⟩
  change BlockFlow.Word.Trial.ContextLoop.meter
    (BlockFlow.Word.Trial.ContextLoop.tickRegion answer).plan.cost f x ≤ _
  exact (BlockFlow.Word.Trial.ContextLoop.meter_le answer x).trans (Nat.le_add_right _ _)

/-- The state after a full run is the existing source loop with the fixed
context. -/
theorem output_context (x : Ctx × Resident.State) : (output f x).1 = x.1 := rfl

/-- A block with no members, tested in constant time. -/
def emptyBlock (s : Selected) : Prop :=
  Segments.size (GlobalBlockTable.members s.2.1) (s.1.1.1 - s.1.2.1.1.1) = 0

instance (s : Selected) : Decidable (emptyBlock s) := by unfold emptyBlock; infer_instance

def skipEmpty (f : Provider Ctx) : Provider Ctx := fun x => if emptyBlock x.2 then [] else f x

noncomputable def skipRegion (answer : VerifiedRegion (fun x : Ctx × Selected => (x, f x))) :
    VerifiedRegion (fun x : Ctx × Selected => (x, skipEmpty f x)) := by
  exact (BlockFlow.Word.Trial.ContextLoop.skipRegion answer).congr (fun _ => rfl)

theorem skipRegion_cost (answer : VerifiedRegion (fun x : Ctx × Selected => (x, f x))) :
    ∃ C : ℕ, ∀ x, (skipRegion answer).plan.cost x ≤
      if emptyBlock x.2 then C else answer.plan.cost x + C := by
  refine ⟨20, fun x => ?_⟩
  exact BlockFlow.Word.Trial.ContextLoop.skipRegion_cost answer x

end BlockFlow.Ipm.Nonlinear.Words.Runtime.TickWords.Context

/-! ## 6. The compiled trial -/

namespace BlockFlow.Word.Trial
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open MachineKit.Control Formalgo Formalgo.Lib.IR MachineKit.Portable
open BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Rbcd.Budget BlockFlow.Ipm.Driver
open BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.Refine BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Ipm.Nonlinear.Cache.Live BlockFlow.Ipm.Saddle BlockFlow.Rbcd.BlockSolver
open BlockFlow.Ipm.Nonlinear.Words.Runtime
open BlockFlow.Ipm.Nonlinear.Words.Runtime.TickWords
open BlockFlow.Algo BlockFlow.Gen Engine.Independent Engine.Stochastic SaddleSystem

set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096

/-- Context, immutable selector and block tables, reset image, block fuel,
check threshold, primal rows, draws per attempt and bits per draw word. -/
abbrev Head (Ctx : Type) :=
  Ctx × Resident.Fixed × Reset.Input × ℕ × ℕ × PrimalTable × ℕ × ℕ

namespace Head
variable {Ctx : Type} (h : Head Ctx)

def ctx : Ctx := h.1
def fixed : Resident.Fixed := h.2.1
def initial : Reset.Input := h.2.2.1
def fuel : ℕ := h.2.2.2.1
def threshold : ℕ := h.2.2.2.2.1
def rows : PrimalTable := h.2.2.2.2.2.1
def draws : ℕ := h.2.2.2.2.2.2.1
def bits : ℕ := h.2.2.2.2.2.2.2
/-- The draw alphabet, already a selector parameter. -/
def alphabet : ℕ := h.fixed.1.2.2.1.2.1
def priceTable : PriceTable := h.fixed.2.2.1
def grid : ℕ := h.fixed.2.2.2
def width : ℕ := h.draws * 2 * h.bits

end Head

/-- Pack the loaded words into draw pairs. -/
def drawWords (K b D : ℕ) (row : List ℕ) : List Resident.DrawWord :=
  let w := BitWords.build (K * 2, b, D, row)
  (List.range K).map fun i => (w.getD (2 * i) 0, w.getD (2 * i + 1) 0)

variable {Ctx : Type} [MachineKit.Control.Layout Ctx] [Formalgo.Code Ctx ℕ]

/-- The final resident state of one attempt. -/
def attemptState (f : Context.Provider Ctx) (x : Head Ctx × List ℕ) : Resident.State :=
  (Context.output f (x.1.ctx, Resident.init
    (x.1.fixed, x.1.fuel, Reset.reset x.1.initial,
      drawWords x.1.draws x.1.bits x.1.alphabet x.2))).2

/-- Residuals from the F estimates, the sparse primal rows and the cache. -/
def attemptResiduals (F : Ctx × Mutable → List Parts) (h : Head Ctx) : FinalCheck.Provider :=
  FinalCheck.withPrices h.priceTable h.grid
    (FinalCheck.fromF h.rows h.grid h.priceTable.2.1 (fun z => F (h.ctx, z)))

/-- One attempt: load the draws, run the resident loop and check. The flag is
one exactly when the run did not reject and the residual check accepts. -/
def attempt (f : Context.Provider Ctx) (F : Ctx × Mutable → List Parts)
    (x : Head Ctx × List ℕ) : Mutable × ℕ :=
  let y := attemptState f x
  let z := y.2.2.1
  (z, if Resident.status y ≠ 2 ∧
    FinalCheck.check (BlockFlow.Ipm.Nonlinear.Words.Runtime.Layout.ofEnv x.1.fixed.1) x.1.threshold (attemptResiduals F x.1) z = true
    then 1 else 0)

section Regions
variable [Loader Ctx] [MachineKit.Control.Layout.MetricBound Ctx]
variable {f : Context.Provider Ctx} {F : Ctx × Mutable → List Parts}

noncomputable def attemptRegion
    (answer : VerifiedRegion (fun x : Ctx × Selected => (x, f x)))
    (evaluate : VerifiedRegion (fun x : Ctx × Mutable => (x, F x))) :
    VerifiedRegion (attempt f F) := by
  refine (BlockFlow.Word.Trial.AttemptWords.region answer evaluate).congr
    (fun (x : Head Ctx × List ℕ) => ?_)
  unfold BlockFlow.Word.Trial.AttemptWords.result attempt
  dsimp only
  have hy : BlockFlow.Word.Trial.AttemptWords.loopState f x = attemptState f x := rfl
  rw [hy]
  refine Prod.ext rfl ?_
  change BlockFlow.Word.Trial.AttemptWords.verdict _ = _
  unfold BlockFlow.Word.Trial.AttemptWords.verdict
  have hc : FinalCheck.check (BlockFlow.Ipm.Nonlinear.Words.Runtime.Layout.ofEnv x.1.fixed.1)
      x.1.threshold (attemptResiduals F x.1) (attemptState f x).2.2.1 = true ↔
      ¬x.1.fixed.1.2.2.2 ≤ (attemptState f x).2.2.1.1.2.2 ∧
        BlockFlow.Word.Trial.AttemptWords.checkList (x.1.threshold,
          BlockFlow.Word.Trial.AttemptWords.residualList F x.1 (attemptState f x).2.2.1) = 1 := by
    have hr : attemptResiduals F x.1 (attemptState f x).2.2.1 =
        BlockFlow.Word.Trial.AttemptWords.residualList F x.1 (attemptState f x).2.2.1 := rfl
    have ha : (BlockFlow.Ipm.Nonlinear.Words.Runtime.Layout.ofEnv x.1.fixed.1).stop =
        x.1.fixed.1.2.2.2 := rfl
    unfold FinalCheck.check Check.check BlockFlow.Word.Trial.AttemptWords.checkList
    rw [ha,hr]
    split <;> simp_all
  exact if_congr (and_congr_right fun _ => hc.symm) rfl rfl

noncomputable def headCopy (copyCtx : VerifiedRegion (fun x : Ctx => (x, x))) :
    VerifiedRegion (fun p : Head Ctx => (p, p)) := by
  exact BlockFlow.Word.Trial.HeadCopy.withContext copyCtx

theorem headCopy_cost (copyCtx : VerifiedRegion (fun x : Ctx => (x, x))) : ∃ C : ℕ, ∀ h : Head Ctx, (headCopy copyCtx).plan.cost h ≤
    copyCtx.plan.cost h.ctx + C * inputMetric h.2 + C := by
  obtain ⟨C,hC⟩ := BlockFlow.Word.Trial.HeadCopy.rest_cost
  refine ⟨C+2,fun h => ?_⟩
  have e : (headCopy copyCtx).plan.cost h = copyCtx.plan.cost h.1 +
      BlockFlow.Word.Trial.HeadCopy.rest.plan.cost h.2 + 2 :=
    BlockFlow.Word.Trial.HeadCopy.withContext_cost _ h
  have h' := hC h.2
  have hm : C * inputMetric h.2 ≤ (C+2) * inputMetric h.2 := Nat.mul_le_mul_right _ (by omega)
  rw [e]
  change _ ≤ copyCtx.plan.cost h.1 + (C+2) * inputMetric h.2 + (C+2)
  omega

noncomputable def blankRegion :
    VerifiedRegion (fun x : SlicedRetry.Input (Head Ctx) => (x, (default : Mutable))) := by
  exact BlockFlow.Word.Trial.AttemptWords.blankState

theorem blank_cost : ∃ C : ℕ, ∀ x : SlicedRetry.Input (Head Ctx),
    (blankRegion (Ctx := Ctx)).plan.cost x ≤ C := by
  exact ⟨7,fun x => le_rfl⟩

/-- The compiled trial: `FlagRetry.reservedRegion` over one attempt. The input
is `((head, attempts, width), (cursor, tape))`. -/
noncomputable def trialRegion (copyCtx : VerifiedRegion (fun x : Ctx => (x, x)))
    (answer : VerifiedRegion (fun x : Ctx × Selected => (x, f x)))
    (evaluate : VerifiedRegion (fun x : Ctx × Mutable => (x, F x))) :
    VerifiedRegion (Engine.FlagRetry.reservedOutput (attempt f F)) :=
  Engine.FlagRetry.reservedRegion (headCopy copyCtx) (attemptRegion answer evaluate)
    (blankRegion (Ctx := Ctx)) (blank_cost (Ctx := Ctx)).choose_spec

end Regions

/-! ### The head of a mounted call -/

section Call
variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap k : ℕ}
  {c : Call d q overlap} {hk : BlockWidth I k}

noncomputable def headOf (ctx : Ctx) (l : CallSetup.ApproxLocal c hk)
    (slot : LocalBlock.Slots c.saddle) : Head Ctx :=
  (ctx,
    (l.layout.env c.saddle.p c.saddle.q (callPlan c k).D,
      (GlobalBlockTable.pack
        (LocalBlock.rowsWith c.saddle l.n slot (offsetWords l.words.primal)), l.table, l.n)),
    Setup.initialWith l.trial l.n (offsetWords l.words.primal),
    Cap.limit (callPlan c k).K (2 / l.trial.k), FinalCheck.threshold l.trial l.n,
    PrimalTable.canonical c.saddle l.n, (callPlan c k).K, (callPlan c k).bits)

/-- The selection handed to the callback for block `i` at state `z`. -/
def selectedAt (fixed : Resident.Fixed) (z : Mutable) (i fuel : ℕ) : Selected :=
  (((fixed.1.1.1 + i, fuel), fixed.1, z), fixed.2)

/-- The constant-time test of `Context.skipRegion` detects exactly the empty
saddle blocks of a mounted call, those of `LocalBlock.accurate_skip_empty`. -/
theorem emptyBlock_headOf (ctx : Ctx) (l : CallSetup.ApproxLocal c hk)
    (slot : LocalBlock.Slots c.saddle) (z : Mutable) (i : Fin c.saddle.q) (fuel : ℕ) :
    Context.emptyBlock (selectedAt (headOf ctx l slot).fixed z i.val fuel) ↔
      Setup.members c.saddle i = [] := by
  set rows := LocalBlock.rowsWith c.saddle l.n slot (offsetWords l.words.primal) with hrows
  have hi : i.val < (rows.map Prod.fst).length := by simp [hrows, LocalBlock.rowsWith]
  have hr : (rows.map Prod.fst)[i.val] =
      Members.tableWith c.saddle i (slot i) (offsetWords l.words.primal) := by
    simp [hrows, LocalBlock.rowsWith]
  have h : Segments.size (GlobalBlockTable.members (GlobalBlockTable.pack rows)) i.val =
      (Setup.members c.saddle i).length := by
    change Segments.size (Segments.encode (rows.map Prod.fst)) i.val = _
    rw [Segments.size_encode hi, hr]
    exact List.length_map ..
  have e : Context.emptyBlock (selectedAt (headOf ctx l slot).fixed z i.val fuel) ↔
      Segments.size (GlobalBlockTable.members (GlobalBlockTable.pack rows)) i.val = 0 := by
    unfold Context.emptyBlock
    have hsub : (selectedAt (headOf ctx l slot).fixed z i.val fuel).1.1.1 -
        (selectedAt (headOf ctx l slot).fixed z i.val fuel).1.2.1.1.1 = i.val :=
      Nat.add_sub_cancel_left _ _
    rw [hsub]
    rfl
  rw [e, h]
  exact List.length_eq_zero_iff

/-- The callback's answer depends only on the state and the block index, and
is the local oracle `g`. -/
def Reads (f : Context.Provider Ctx) (h : Head Ctx) (g : LocalBlock.Oracle) : Prop :=
  ∀ z i fuel, f (h.ctx, selectedAt h.fixed z i fuel) = g z i

/-- On the states a run can reach, the answers are canonical words within the
public response bound, so the cap of the resident loop does not alter them. -/
def AnswersBounded (l : CallSetup.ApproxLocal c hk) (g : LocalBlock.Oracle) : Prop :=
  ∀ z, Valid l.precision l.n l.layout (CacheRep l.precision l.n) z →
    z.1.2.2 < l.layout.stop → ∀ i : Fin c.saddle.q,
      (g z i.val).length ≤ k ∧
      ∀ v ∈ g z i.val, Engine.FixedGrid.canonical v ∧ |value l.n v| ≤ priceBound l.trial.U

variable (ctx : Ctx) {n : ℕ} {enough : 2 ^ CallSetup.bits c hk ≤ n}
  {response : Response c.saddle}
  {approximate : CallApprox c k (storedResponse c n response)}
  {words : SampleWords (ofCall c k hk (storedResponse c n response) approximate) n}
  {slot : LocalBlock.Slots c.saddle} {g : LocalBlock.Oracle}
  {f : Context.Provider Ctx} {F : Ctx × Mutable → List Parts}

local notation "L" => CallSetup.mountApprox c hk n enough response approximate words slot g
  (fun z => F (ctx, z))

/-- Draws of one attempt as encoded bits. -/
def rowBits (b K : ℕ) (gs : Fin K → Draw (2 ^ b)) : List ℕ :=
  BitWords.encode ((BitWords.draws K b).symm gs)

private theorem run_halted (g : Resident.State → Resident.State) (k : ℕ) (x : Resident.State)
    (h : Resident.status x ≠ 0) : Countdown.run Resident.status g k x = x := by
  cases k with
  | zero => rfl
  | succ k => simp [Countdown.run, h]

/-- A selected price or block draw runs exactly the source transaction on the
resident tables. -/
private theorem resident_act (hr : (L).Ready) (hreads : Reads f (headOf ctx (L) slot) g)
    (hb : AnswersBounded (L) g) (z : Mutable)
    (hz : Valid (L).precision (L).n (L).layout (CacheRep (L).precision (L).n) z)
    (hlive : z.1.2.2 < (L).layout.stop) (l : Fin (c.saddle.p + c.saddle.q))
    (u : CappedSelect.Input)
    (hret : (CappedSelect.output u).2 = ((L).layout.env c.saddle.p c.saddle.q (callPlan c k).D, z))
    (hj : (CappedSelect.output u).1.1 = l.val) :
    TickWords.state (dispatch ((CappedSelect.output u, (headOf ctx (L) slot).fixed.2),
      Answer.answer (Context.fix f ctx) (CappedSelect.output u, (headOf ctx (L) slot).fixed.2))) =
      (handlers (L).table (L).n (L).block).act (L).layout c.saddle.p c.saddle.q z l := by
  have ha : Config (L).precision (L).n (L).layout := Setup.config_with (L).sample (L).words
  set env := (L).layout.env c.saddle.p c.saddle.q (callPlan c k).D with henv
  set static : TickWords.Static := (headOf ctx (L) slot).fixed.2 with hstatic
  set s : Selected := (CappedSelect.output u, static) with hs
  set ans := Answer.answer (Context.fix f ctx) s with hans
  set z' := TickWords.state (dispatch (s, ans)) with hz'
  have hopt : CappedSelect.options env = c.saddle.p + c.saddle.q := rfl
  have hl := l.isLt
  have hcode : code (s, ans) = l.val := hj
  have henv' : TickWords.env (s, ans) = env := congrArg Prod.fst hret
  have hstate : TickWords.state (s, ans) = z := congrArg Prod.snd hret
  by_cases hlp : l.val < c.saddle.p
  · have hph : priceHit (s, ans) := by
      unfold priceHit
      rw [hcode, henv']
      exact hlp
    rw [hz', dispatch_price _ hph, henv', hstate, hcode]
    have e : l = Fin.castAdd c.saddle.q ⟨l.val, hlp⟩ := rfl
    conv_rhs => rw [e]
    unfold Handlers.act
    rw [Fin.addCases_left]
    rfl
  · have hi : l.val - c.saddle.p < c.saddle.q := by omega
    have hph : ¬priceHit (s, ans) := by
      unfold priceHit
      rw [hcode, henv']
      exact hlp
    have hbh : blockHit (s, ans) := by
      unfold blockHit
      rw [hcode, henv']
      exact hl
    have hidx : blockIndex (s, ans) = l.val - c.saddle.p := by
      unfold blockIndex
      rw [hcode, henv']
      rfl
    have hans' : ans = g z (l.val - c.saddle.p) := by
      have hab : Answer.activeBlock s := (Answer.active_iff s ans).mpr ⟨hph, hbh⟩
      have hsat : s = (((c.saddle.p + (l.val - c.saddle.p),
          (CappedSelect.output u).1.2), env, z), static) := by
        refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) hret) rfl
        change (CappedSelect.output u).1.1 = c.saddle.p + (l.val - c.saddle.p)
        rw [hj]
        omega
      have hf : f (ctx, s) = g z (l.val - c.saddle.p) := by
        rw [hsat]
        exact hreads z (l.val - c.saddle.p) _
      have hbound := (hb z hz hlive ⟨_, hi⟩).2
      rw [hans]
      unfold Answer.answer
      rw [if_pos hab]
      unfold Context.fix
      rw [Resident.BoundedAnswer.output_live (fun s => f (ctx, s)) s (L).trial ha.positive
        (by
          change (CappedSelect.output u).2.1.2.2.2 = _
          rw [hret]
          exact ha.stop)
        (by rw [hf]; exact hbound)]
      exact hf
    have hrows : l.val - c.saddle.p < (LocalBlock.rowsWith c.saddle (L).n slot
        (offsetWords (L).words.primal)).length := by
      simpa [LocalBlock.rowsWith] using hi
    have hd := dispatch_block (CappedSelect.output u) (LocalBlock.rowsWith c.saddle (L).n
      slot (offsetWords (L).words.primal)) (L).table (L).n ans hph hbh (by
        change blockIndex (s, ans) < _
        rw [hidx]
        exact hrows)
    dsimp only at hd
    change z' = _ at hd
    have e : l = Fin.natAdd c.saddle.p ⟨l.val - c.saddle.p, hi⟩ := by
      apply Fin.ext
      change l.val = c.saddle.p + (l.val - c.saddle.p)
      omega
    conv_rhs => rw [e]
    unfold Handlers.act
    rw [Fin.addCases_right, hd]
    change BlockFlow.Ipm.Nonlinear.Words.Update.apply ((TickWords.env (s, ans)).1, blockIndex (s, ans), _, _,
      TickWords.state (s, ans)) = _
    rw [henv', hstate]
    simp only [show blockIndex ((CappedSelect.output u,
      GlobalBlockTable.pack (LocalBlock.rowsWith c.saddle (L).n slot
        (offsetWords (L).words.primal)), (L).table, (L).n), ans) =
        l.val - c.saddle.p from hidx]
    have hread : Storage.read (LocalBlock.rowsWith c.saddle (L).n slot
        (offsetWords (L).words.primal)) (l.val - c.saddle.p) =
        (LocalBlock.rowsWith c.saddle (L).n slot
          (offsetWords (L).words.primal))[l.val - c.saddle.p]'hrows := by
      simp [Storage.read, Coordinates.read, List.getElem?_eq_getElem hrows]
    have hblock : (handlers (L).table (L).n (L).block).block z (l.val - c.saddle.p) =
        LocalBlock.emit (L).table (L).n
          ((LocalBlock.rowsWith c.saddle (L).n slot
            (offsetWords (L).words.primal))[l.val - c.saddle.p]'hrows) z
          (g z (l.val - c.saddle.p)) := by
      exact congrArg (fun r => LocalBlock.emit (L).table (L).n r z
        (g z (l.val - c.saddle.p))) hread
    have hst : TickWords.state ((CappedSelect.output u,
        GlobalBlockTable.pack (LocalBlock.rowsWith c.saddle (L).n slot
          (offsetWords (L).words.primal)), (L).table, (L).n), ans) = z := hstate
    rw [hst]
    have key : ∀ (j : ℕ) (e : List Parts), j = l.val - c.saddle.p →
        e = g z (l.val - c.saddle.p) →
        BlockFlow.Ipm.Nonlinear.Words.Update.apply (env.1, j,
          (LocalBlock.emit (L).table (L).n ((LocalBlock.rowsWith c.saddle (L).n slot
            (offsetWords (L).words.primal))[l.val - c.saddle.p]'hrows) z e).1,
          (LocalBlock.emit (L).table (L).n ((LocalBlock.rowsWith c.saddle (L).n slot
            (offsetWords (L).words.primal))[l.val - c.saddle.p]'hrows) z e).2, z) =
        BlockFlow.Ipm.Nonlinear.Words.Update.apply
          ((L).layout.shape c.saddle.p c.saddle.q, l.val - c.saddle.p,
            ((handlers (L).table (L).n (L).block).block z (l.val - c.saddle.p)).1,
            ((handlers (L).table (L).n (L).block).block z (l.val - c.saddle.p)).2, z) := by
      intro j e hj he
      subst hj he
      rw [hblock]
      rfl
    exact key _ _ hidx hans'

/-- The resident countdown over the loaded draws is the source capped run. -/
theorem resident_run (hr : (L).Ready) (hreads : Reads f (headOf ctx (L) slot) g)
    (hb : AnswersBounded (L) g)
    (tape : List Resident.DrawWord) (xs : List (Draw (callPlan c k).D)) (i b : ℕ) (z : Mutable)
    (hlen : tape.length = i + xs.length)
    (htape : tape.drop i = xs.map (fun x => (x.1.val, x.2.val)))
    (hz : Valid (L).precision (L).n (L).layout (CacheRep (L).precision (L).n) z) :
    let y := Countdown.run Resident.status
      (Resident.activeStep (Context.fix f ctx)) xs.length
      ((headOf ctx (L) slot).fixed, (i, b, 0, tape.length), z, tape)
    (if Resident.status y = 2 then none else some y.2.2.1) =
      (handlers (L).table (L).n (L).block).packedRun c.saddle.p c.saddle.q xs (L).layout z b := by
  induction xs generalizing i b z with
  | nil => rfl
  | cons x xs ih =>
    intro y
    have ha : Config (L).precision (L).n (L).layout :=
      Setup.config_with (L).sample (L).words
    have hcorr := (L).correct hr
    set env := (L).layout.env c.saddle.p c.saddle.q (callPlan c k).D with henv
    set static : TickWords.Static := (headOf ctx (L) slot).fixed.2 with hstatic
    have hfixed : (headOf ctx (L) slot).fixed = (env, static) := rfl
    have hlen' : tape.length = (i + 1) + xs.length := by
      rw [hlen, List.length_cons]; omega
    have hdraw : Storage.read tape i = (x.1.val, x.2.val) := by
      have h := congrArg (fun l => l[0]?) htape
      simp only [List.getElem?_drop, Nat.add_zero, List.map_cons, List.getElem?_cons_zero] at h
      simp [Storage.read, Coordinates.read, h]
    have htape' : tape.drop (i + 1) = xs.map (fun x => (x.1.val, x.2.val)) := by
      rw [← List.drop_drop, htape]
      rfl
    set u := (L).layout.packed c.saddle.p c.saddle.q z b x with hu
    set s : Selected := (CappedSelect.output u, static) with hs
    have hsel : select (Resident.request ((env, static), (i, b, 0, tape.length), z, tape)) = s := by
      change (CappedSelect.output (env, b, z, Storage.read tape i), static) = s
      rw [hdraw]
      rfl
    have hret : (CappedSelect.output u).2 = (env, z) :=
      (L).layout.packed_retained c.saddle.p c.saddle.q z b x
    set ans := Answer.answer (Context.fix f ctx) s with hans
    set z' := TickWords.state (dispatch (s, ans)) with hz'
    have hstep : Resident.activeStep (Context.fix f ctx)
        ((env, static), (i, b, 0, tape.length), z, tape) =
        ((env, static), (i + 1, (CappedSelect.output u).1.2, Resident.terminal s, tape.length),
          z', tape) := by
      have hd := dispatch_retained (s, ans)
      unfold Resident.activeStep Resident.finish Answer.tick Answer.complete
      rw [hsel, ← hans, hd, ← hz']
      have ht : Resident.terminal (((CappedSelect.output u).1, env, z'), static) =
          Resident.terminal s := by
        unfold Resident.terminal
        rw [hs]
        dsimp only
        rw [hret]
      have hw : (withState (s, ans) z').1 = (((CappedSelect.output u).1, env, z'), static) := by
        change (((CappedSelect.output u).1, (CappedSelect.output u).2.1, z'), static) = _
        rw [hret]
      rw [hw, ht]
      rfl
    have hy : y = Countdown.run Resident.status (Resident.activeStep (Context.fix f ctx))
        xs.length ((env, static), (i + 1, (CappedSelect.output u).1.2, Resident.terminal s,
          tape.length), z', tape) := by
      change Countdown.run Resident.status (Resident.activeStep (Context.fix f ctx))
        (xs.length + 1) ((env, static), (i, b, 0, tape.length), z, tape) = _
      rw [Countdown.run, if_pos (show Resident.status
        ((env, static), (i, b, 0, tape.length), z, tape) = 0 from rfl), hstep]
    have hres := (L).layout.packed_result c.saddle.p c.saddle.q z b x
    rw [← hu] at hres
    have hopt : CappedSelect.options env = c.saddle.p + c.saddle.q := rfl
    -- a selected code outside the options leaves the state unchanged
    have hidle (hc : c.saddle.p + c.saddle.q ≤ (CappedSelect.output u).1.1) : z' = z := by
      have h := dispatch_idle (s, ans) (by
        change CappedSelect.options (CappedSelect.output u).2.1 ≤ (CappedSelect.output u).1.1
        rw [hret]
        exact hc)
      rw [hz', h]
      change (CappedSelect.output u).2.2 = z
      rw [hret]
    have hterm (j : ℕ) (hj : (CappedSelect.output u).1.1 = j) : Resident.terminal s =
        if j = c.saddle.p + c.saddle.q + 1 then 1 else
          if j = c.saddle.p + c.saddle.q + 2 then 2 else 0 := by
      unfold Resident.terminal
      change (if (CappedSelect.output u).1.1 = CappedSelect.stopCode (CappedSelect.output u).2.1
        then 1 else if (CappedSelect.output u).1.1 =
          CappedSelect.rejectCode (CappedSelect.output u).2.1 then 2 else 0) = _
      rw [hret, hj]
      rfl
    have hfee : (L).layout = Layout.ofEnv env := (Layout.ofEnv_env _ _ _ _).symm
    have hrun : (handlers (L).table (L).n (L).block).packedRun c.saddle.p c.saddle.q (x :: xs)
        (L).layout z b =
        (if (CappedSelect.output u).1.1 = c.saddle.p + c.saddle.q + 1 then some z else
          if (CappedSelect.output u).1.1 = c.saddle.p + c.saddle.q + 2 then none else
          if hj : (CappedSelect.output u).1.1 < c.saddle.p + c.saddle.q then
            (handlers (L).table (L).n (L).block).packedRun c.saddle.p c.saddle.q xs (L).layout
              ((handlers (L).table (L).n (L).block).act (L).layout c.saddle.p c.saddle.q z
                ⟨_, hj⟩) (CappedSelect.output u).1.2
          else (handlers (L).table (L).n (L).block).packedRun c.saddle.p c.saddle.q xs
            (L).layout z (CappedSelect.output u).1.2) := by
      conv_lhs => unfold Handlers.packedRun
      dsimp only
      rw [← hu, hret]
      simp only [← hfee]
    rw [hrun, hy]
    by_cases hstop : (L).layout.stop ≤ z.1.2.2
    · rw [if_pos hstop] at hres
      have hj : (CappedSelect.output u).1.1 = c.saddle.p + c.saddle.q + 1 := by rw [hres]
      have hzz := hidle (by omega)
      have ht := hterm _ hj
      rw [if_pos rfl] at ht
      rw [run_halted _ _ _ (by change Resident.terminal s ≠ 0; omega)]
      rw [if_pos hj]
      change (if Resident.terminal s = 2 then none else some z') = some z
      rw [if_neg (by omega), hzz]
    rw [if_neg hstop] at hres
    cases hp : (L).layout.pick c.saddle.p c.saddle.q z x with
    | none =>
      rw [hp] at hres
      have hj : (CappedSelect.output u).1.1 = c.saddle.p + c.saddle.q := by rw [hres]
      have hzz := hidle (by omega)
      have ht := hterm _ hj
      rw [if_neg (by omega), if_neg (by omega)] at ht
      have n1 : (CappedSelect.output u).1.1 ≠ c.saddle.p + c.saddle.q + 1 := by omega
      have n2 : (CappedSelect.output u).1.1 ≠ c.saddle.p + c.saddle.q + 2 := by omega
      have n3 : ¬(CappedSelect.output u).1.1 < c.saddle.p + c.saddle.q := by omega
      rw [if_neg n1, if_neg n2, dif_neg n3, ht, hzz]
      exact ih (i + 1) _ z hlen' htape' hz
    | some l =>
      rw [hp] at hres
      dsimp only at hres
      by_cases hf : (L).layout.fee c.saddle.p c.saddle.q z x ≤ b
      swap
      · rw [if_neg hf] at hres
        have hj : (CappedSelect.output u).1.1 = c.saddle.p + c.saddle.q + 2 := by rw [hres]
        have ht := hterm _ hj
        rw [if_neg (by omega), if_pos rfl] at ht
        rw [run_halted _ _ _ (by change Resident.terminal s ≠ 0; omega)]
        have n1 : (CappedSelect.output u).1.1 ≠ c.saddle.p + c.saddle.q + 1 := by omega
        rw [if_neg n1, if_pos hj]
        change (if Resident.terminal s = 2 then none else some z') = none
        rw [if_pos ht]
      rw [if_pos hf] at hres
      have hj : (CappedSelect.output u).1.1 = l.val := by rw [hres]
      have hl := l.isLt
      have hlive : z.1.2.2 < (L).layout.stop := lt_of_not_ge hstop
      have ht := hterm _ hj
      rw [if_neg (by omega), if_neg (by omega)] at ht
      have hact : z' = (handlers (L).table (L).n (L).block).act (L).layout c.saddle.p c.saddle.q
          z l := resident_act (ctx := ctx) (hr := hr) (hreads := hreads) (hb := hb) z hz hlive l u hret hj
      have n1 : (CappedSelect.output u).1.1 ≠ c.saddle.p + c.saddle.q + 1 := by omega
      have n2 : (CappedSelect.output u).1.1 ≠ c.saddle.p + c.saddle.q + 2 := by omega
      have n3 : (CappedSelect.output u).1.1 < c.saddle.p + c.saddle.q := by omega
      rw [if_neg n1, if_neg n2, dif_pos n3]
      have hfin : (⟨(CappedSelect.output u).1.1, n3⟩ : Fin (c.saddle.p + c.saddle.q)) = l :=
        Fin.ext hj
      rw [hfin, ht, ← hact]
      refine ih (i + 1) _ z' hlen' htape' ?_
      rw [hact]
      exact hcorr.keep_valid ha hz hlive l

private theorem pairs_packDraws (l : List (ℕ × ℕ)) :
    (List.range l.length).map (fun i =>
      ((packDraws l).getD (2 * i) 0, (packDraws l).getD (2 * i + 1) 0)) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hp : packDraws (x :: xs) = x.1 :: x.2 :: packDraws xs := rfl
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, hp]
    refine congrArg₂ List.cons rfl ?_
    conv_rhs => rw [← ih]
    refine List.map_congr_left (fun i _ => ?_)
    have e1 : 2 * (i + 1) = 2 * i + 1 + 1 := by omega
    have e2 : 2 * (i + 1) + 1 = 2 * i + 1 + 1 + 1 := by omega
    simp only [Function.comp_apply, Nat.succ_eq_add_one, e1, e2, List.getD_cons_succ]

/-- The loaded draw words of an encoded row. -/
theorem drawWords_rowBits (b K : ℕ) (gs : Fin K → Draw (2 ^ b)) :
    drawWords K b (2 ^ b) (rowBits b K gs) =
      (List.ofFn gs).map (fun x => (x.1.val, x.2.val)) := by
  have h : BitWords.build (K * 2, b, 2 ^ b, rowBits b K gs) =
      packDraws ((List.ofFn gs).map (fun x => (x.1.val, x.2.val))) := by
    unfold rowBits
    rw [BitWords.build_draws, Equiv.apply_symm_apply]
  have hl : ((List.ofFn gs).map (fun x => (x.1.val, x.2.val))).length = K := by simp
  unfold drawWords
  dsimp only
  rw [h]
  conv_lhs => arg 2; rw [← hl]
  exact pairs_packDraws _

/-- The compiled attempt replays the source attempt of the mounted program. -/
theorem attempt_eq (hr : (L).Ready) (hreads : Reads f (headOf ctx (L) slot) g)
    (hb : AnswersBounded (L) g)
    (gs : Fin (callPlan c k).K → Draw (callPlan c k).D) :
    Engine.FlagRetry.observeFlag (attempt f F (headOf ctx (L) slot,
        rowBits (callPlan c k).bits (callPlan c k).K gs)) =
      ((handlers (L).program.table (L).n (L).block).attempt (L).layout c.saddle.p c.saddle.q
        (L).program.initial (L).program.fuel (L).program.test gs).map Subtype.val := by
  have ha : Config (L).precision (L).n (L).layout := Setup.config_with (L).sample (L).words
  have hx : InitialData (L).precision (L).n (L).layout
      (Setup.initialWith (L).trial (L).n (offsetWords (L).words.primal)) :=
    Setup.initial_valid_with (L).sample (L).words
  obtain ⟨hret, hzero⟩ := hx.reset ha.positive
  have hv : Valid (L).precision (L).n (L).layout (CacheRep (L).precision (L).n)
      (Reset.reset (headOf ctx (L) slot).initial) :=
    ⟨hret, by
      change c.saddle.Dom (observe c.saddle (L).n (Reset.reset
        (Setup.initialWith (L).trial (L).n (offsetWords (L).words.primal)))).1
      rw [hzero]
      exact c.saddle.lo_neg⟩
  have hdraw : drawWords (headOf ctx (L) slot).draws (headOf ctx (L) slot).bits
      (headOf ctx (L) slot).alphabet (rowBits (callPlan c k).bits (callPlan c k).K gs) =
      (List.ofFn gs).map (fun x => (x.1.val, x.2.val)) :=
    drawWords_rowBits (callPlan c k).bits (callPlan c k).K gs
  set tape := (List.ofFn gs).map (fun x : Draw (callPlan c k).D => (x.1.val, x.2.val)) with htape
  have htl : tape.length = (List.ofFn gs).length := by rw [htape, List.length_map]
  have hrun := resident_run (ctx := ctx) (hr := hr) (hreads := hreads) (hb := hb) tape
    (List.ofFn gs) 0 (headOf ctx (L) slot).fuel (Reset.reset (headOf ctx (L) slot).initial)
    (by omega) (by rw [List.drop_zero]) hv
  dsimp only at hrun
  have hstate : attemptState f (headOf ctx (L) slot,
      rowBits (callPlan c k).bits (callPlan c k).K gs) =
      Countdown.run Resident.status (Resident.activeStep (Context.fix f ctx))
        (List.ofFn gs).length
        ((headOf ctx (L) slot).fixed, (0, (headOf ctx (L) slot).fuel, 0, tape.length),
          Reset.reset (headOf ctx (L) slot).initial, tape) := by
    unfold attemptState
    dsimp only
    rw [hdraw]
    rw [← htl]
    rfl
  set y := Countdown.run Resident.status (Resident.activeStep (Context.fix f ctx))
    (List.ofFn gs).length
    ((headOf ctx (L) slot).fixed, (0, (headOf ctx (L) slot).fuel, 0, tape.length),
      Reset.reset (headOf ctx (L) slot).initial, tape) with hy
  have hsource : (handlers (L).program.table (L).n (L).block).attempt (L).layout c.saddle.p
      c.saddle.q (L).program.initial (L).program.fuel (L).program.test gs =
      ((handlers (L).table (L).n (L).block).packedRun c.saddle.p c.saddle.q (List.ofFn gs)
        (L).layout (Reset.reset (headOf ctx (L) slot).initial) (headOf ctx (L) slot).fuel).bind
          (fun w => if h : (L).program.test w = true then some ⟨w, h⟩ else none) := rfl
  rw [hsource, ← hrun]
  have htest : FinalCheck.check (BlockFlow.Ipm.Nonlinear.Words.Runtime.Layout.ofEnv
      (headOf ctx (L) slot).fixed.1) (headOf ctx (L) slot).threshold
      (attemptResiduals F (headOf ctx (L) slot)) y.2.2.1 = (L).program.test y.2.2.1 := rfl
  have hatt : attempt f F (headOf ctx (L) slot,
      rowBits (callPlan c k).bits (callPlan c k).K gs) =
      (y.2.2.1, if Resident.status y ≠ 2 ∧ (L).program.test y.2.2.1 = true then 1 else 0) := by
    simp only [attempt, hstate]
    rw [← htest]
  rw [hatt]
  unfold Engine.FlagRetry.observeFlag
  dsimp only
  by_cases h2 : Resident.status y = 2
  · simp [h2]
  · by_cases ht : (L).program.test y.2.2.1 = true
    · simp [h2, ht]
    · simp [h2, ht]

variable [Loader Ctx] [MachineKit.Control.Layout.MetricBound Ctx]
variable (copyCtx : VerifiedRegion (fun x : Ctx => (x, x)))
variable (answer : VerifiedRegion (fun x : Ctx × Selected => (x, f x)))
variable (evaluate : VerifiedRegion (fun x : Ctx × Mutable => (x, F x)))

private theorem retry_reindex {α β B C : Type} (u : α → Option B) (v : β → Option C)
    (e : α → β) (m : C → B) (h : ∀ y, u y = (v (e y)).map m) (ys : List α) :
    (Process.retry u).run ys none = ((Process.retry v).run (ys.map e) none).map m := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [List.map_cons, Process.retry_run_cons, Process.retry_run_cons, h y, ih]
    cases v (e y) <;> rfl

private theorem tapePMF_ofFn (Ω : Type) [Fintype Ω] [Nonempty Ω] (t : ℕ) :
    (PMF.uniformOfFintype (Fin t → Ω)).map List.ofFn = tapePMF (Law.uniform Ω) t := by
  classical
  induction t with
  | zero =>
    have h : (List.ofFn : (Fin 0 → Ω) → List Ω) = Function.const _ [] :=
      funext fun _ => rfl
    rw [h, PMF.map_const]
    rfl
  | succ t ih =>
    have hs : PMF.uniformOfFintype (Fin (t + 1) → Ω) = (PMF.uniformOfFintype Ω).bind
        (fun x => (PMF.uniformOfFintype (Fin t → Ω)).map (Fin.cons x)) := by
      ext g
      rw [PMF.bind_apply, tsum_eq_single (g 0)]
      · rw [PMF.map_apply, tsum_eq_single (Fin.tail g)]
        · rw [if_pos (Fin.cons_self_tail g).symm, PMF.uniformOfFintype_apply,
            PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply,
            Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
            pow_succ', Nat.cast_mul, ENNReal.mul_inv (by simp) (by simp)]
        · intro h hh
          rw [if_neg]
          intro e
          apply hh
          rw [e, Fin.tail_cons]
      · intro x hx
        rw [PMF.map_apply, ENNReal.tsum_eq_zero.mpr, mul_zero]
        intro h
        rw [if_neg]
        intro e
        apply hx
        rw [e, Fin.cons_zero]
    rw [hs, PMF.map_bind, tapePMF, uniform_lawPMF]
    refine congrArg _ (funext fun x => ?_)
    rw [PMF.map_comp, ← ih, PMF.map_comp]
    exact congrArg (fun g => PMF.map g _) (funext fun h => by
      simp [Function.comp_apply, List.ofFn_cons])

/-- Draws of the reserved rows, read from the bits. -/
def rowDraws (b K t : ℕ) (bits : Fin (t * (K * 2 * b)) → Fin 2) :
    List (Fin K → Draw (2 ^ b)) :=
  List.ofFn fun j => BitWords.draws K b (BitWords.group _ t (K * 2 * b) bits j)

private theorem rowDraws_law (b K t : ℕ) :
    (PMF.uniformOfFintype (Fin (t * (K * 2 * b)) → Fin 2)).map (rowDraws b K t) =
      tapePMF (Law.uniform (Fin K → Draw (2 ^ b))) t := by
  let e : (Fin (t * (K * 2 * b)) → Fin 2) ≃ (Fin t → Fin K → Draw (2 ^ b)) :=
    (BitWords.group _ t (K * 2 * b)).trans
      (Equiv.arrowCongr (Equiv.refl (Fin t)) (BitWords.draws K b))
  have h : rowDraws b K t = List.ofFn ∘ e := rfl
  rw [h, ← PMF.map_comp, BlockFlow.Ipm.Nonlinear.Tape.uniform_equiv e, tapePMF_ofFn]

/-- The reserved retry returns what the mounted program returns on the same rows. -/
private theorem trial_output (hr : (L).Ready) (hreads : Reads f (headOf ctx (L) slot) g)
    (hb : AnswersBounded (L) g) (r : ℕ) (pre post : List ℕ)
    (bits : Fin ((2 * r) * ((callPlan c k).K * 2 * (callPlan c k).bits)) → Fin 2) :
    let x : Engine.FlagRetry.Reserved (Head Ctx) :=
      ((headOf ctx (L) slot, 2 * r, (callPlan c k).K * 2 * (callPlan c k).bits),
        (pre.length, pre ++ BitWords.encode bits ++ post))
    Engine.FlagRetry.observeFlag (Engine.FlagRetry.reservedOutput (attempt f F) x).1 =
      (L).program.execute (rowDraws (callPlan c k).bits (callPlan c k).K (2 * r) bits) := by
  intro x
  let h := headOf ctx (L) slot
  let w := (callPlan c k).K * 2 * (callPlan c k).bits
  set gatt : Head Ctx × List ℕ → Mutable × Bool :=
    fun y => ((attempt f F y).1, decide ((attempt f F y).2 = 1)) with hg
  have hf : ∀ y, attempt f F y = Engine.FlagRetry.encode (gatt y) := by
    intro y
    have h01 : (attempt f F y).2 = 0 ∨ (attempt f F y).2 = 1 := by
      unfold attempt
      dsimp only
      split <;> simp
    rw [hg]
    unfold Engine.FlagRetry.encode
    rcases h01 with e | e <;> exact Prod.ext rfl (by simp [e])
  have hseg : Engine.FlagRetry.segment (pre ++ BitWords.encode bits ++ post) pre.length
      (2 * r * w) = BitWords.encode bits := by
    have hl : (BitWords.encode bits).length = 2 * r * w := by simp [BitWords.encode, w]
    apply List.ext_getElem
    · simp [Engine.FlagRetry.segment, hl]
    · intro j hj _
      have h : j < 2 * r * w := by simpa [Engine.FlagRetry.segment] using hj
      simp only [Engine.FlagRetry.segment, List.getElem_map, List.getElem_range,
        List.append_assoc]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        Nat.add_sub_cancel, List.getElem?_append_left (by omega),
        List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hc : Engine.FlagRetry.cutInput x = Engine.SlicedRetry.data h (2 * r) w bits := by
    change (h, 2 * r, w, Engine.FlagRetry.segment (pre ++ BitWords.encode bits ++ post)
      pre.length (2 * r * w)) = _
    rw [hseg]
    rfl
  change Engine.FlagRetry.observeFlag (Engine.FlagRetry.run (attempt f F)
    (Engine.FlagRetry.cutInput x)) = _
  rw [hc, Engine.FlagRetry.observe_run_bits (attempt f F) gatt hf h (2 * r) w bits]
  have hex : (L).program.execute (rowDraws (callPlan c k).bits (callPlan c k).K (2 * r) bits) =
      ((Process.retry ((handlers (L).program.table (L).n (L).block).attempt (L).layout
        c.saddle.p c.saddle.q (L).program.initial (L).program.fuel (L).program.test)).run
          (rowDraws (callPlan c k).bits (callPlan c k).K (2 * r) bits) none).map
            Subtype.val := rfl
  rw [hex]
  have hmap : rowDraws (callPlan c k).bits (callPlan c k).K (2 * r) bits =
      (List.ofFn (BitWords.group _ (2 * r) w bits)).map
        (BitWords.draws (callPlan c k).K (callPlan c k).bits) := by
    rw [List.map_ofFn]
    rfl
  rw [hmap]
  refine retry_reindex _ _ _ _ (fun row => ?_) _
  have hrow : rowBits (callPlan c k).bits (callPlan c k).K
      (BitWords.draws (callPlan c k).K (callPlan c k).bits row) = BitWords.encode row := by
    unfold rowBits
    rw [Equiv.symm_apply_apply]
  have he := attempt_eq (ctx := ctx) (hr := hr) (hreads := hreads) (hb := hb)
    (BitWords.draws (callPlan c k).K (callPlan c k).bits row)
  rw [hrow] at he
  rw [Engine.SlicedRetry.attempt, ← he, ← Engine.FlagRetry.observeFlag_encode, ← hf]

/-- Replay of all retries from a reserved block of the caller's tape. The
cursor advances by the whole reservation whatever the outcome. -/
theorem trial_meets (hr : (L).Ready) (hreads : Reads f (headOf ctx (L) slot) g)
    (hb : AnswersBounded (L) g) (r : ℕ) (pre post : List ℕ)
    (bits : Fin ((2 * r) * ((callPlan c k).K * 2 * (callPlan c k).bits)) → Fin 2) :
    let tape := pre ++ BitWords.encode bits ++ post
    let x : Engine.FlagRetry.Reserved (Head Ctx) :=
      ((headOf ctx (L) slot, 2 * r, (callPlan c k).K * 2 * (callPlan c k).bits),
        (pre.length, tape))
    (trialRegion copyCtx answer evaluate).plan.kernel.Meets x
      (fun y => Engine.FlagRetry.observeFlag y.1 =
          (L).program.execute (List.ofFn fun j =>
            BitWords.draws (callPlan c k).K (callPlan c k).bits
              (BitWords.group _ (2 * r) ((callPlan c k).K * 2 * (callPlan c k).bits) bits j)) ∧
        y.2 = (pre.length + (2 * r) * ((callPlan c k).K * 2 * (callPlan c k).bits), tape))
      ((trialRegion copyCtx answer evaluate).plan.cost x) := by
  intro tape x
  refine ((trialRegion copyCtx answer evaluate).plan.correct x).weaken ?_ le_rfl
  rintro y rfl
  exact ⟨trial_output (ctx := ctx) (hr := hr) (hreads := hreads) (hb := hb) r pre post bits, rfl⟩

/-- Soundness: every accepted output of the compiled trial passes the residual
test at the call's target. -/
theorem trial_sound (hr : (L).Ready) (hreads : Reads f (headOf ctx (L) slot) g)
    (hb : AnswersBounded (L) g) (r : ℕ) (pre post : List ℕ)
    (bits : Fin ((2 * r) * ((callPlan c k).K * 2 * (callPlan c k).bits)) → Fin 2) :
    let x : Engine.FlagRetry.Reserved (Head Ctx) :=
      ((headOf ctx (L) slot, 2 * r, (callPlan c k).K * 2 * (callPlan c k).bits),
        (pre.length, pre ++ BitWords.encode bits ++ post))
    ∀ z, Engine.FlagRetry.observeFlag
        (Engine.FlagRetry.reservedOutput (attempt f F) x).1 = some z →
      Passes c.saddle (L).trial.η (observe c.saddle n z) := by
  intro x z hz
  rw [trial_output (ctx := ctx) (hr := hr) (hreads := hreads) (hb := hb) r pre post bits] at hz
  exact (L).sound hr _ hz

/-- The law on uniform tape bits is the law of the mounted program. -/
theorem trial_law (hr : (L).Ready) (hreads : Reads f (headOf ctx (L) slot) g)
    (hb : AnswersBounded (L) g) (r : ℕ) (pre post : List ℕ) :
    Almost ((PMF.uniformOfFintype
        (Fin ((2 * r) * ((callPlan c k).K * 2 * (callPlan c k).bits)) → Fin 2)).map
      (fun bits => Engine.FlagRetry.observeFlag
        (Engine.FlagRetry.reservedOutput (attempt f F)
          ((headOf ctx (L) slot, 2 * r, (callPlan c k).K * 2 * (callPlan c k).bits),
            (pre.length, pre ++ BitWords.encode bits ++ post))).1))
      (fun o => o ≠ none) (ENNReal.ofReal ((1/4 : ℝ) ^ r)) := by
  have h := (L).almost hr r
  have hm : (PMF.uniformOfFintype
      (Fin ((2 * r) * ((callPlan c k).K * 2 * (callPlan c k).bits)) → Fin 2)).map
      (fun bits => Engine.FlagRetry.observeFlag
        (Engine.FlagRetry.reservedOutput (attempt f F)
          ((headOf ctx (L) slot, 2 * r, (callPlan c k).K * 2 * (callPlan c k).bits),
            (pre.length, pre ++ BitWords.encode bits ++ post))).1) =
      (tapePMF (Law.uniform (Fin (callPlan c k).K → Draw (callPlan c k).D)) (2 * r)).map
        (L).program.execute := by
    change _ = (tapePMF (Law.uniform (Fin (callPlan c k).K →
      Draw (2 ^ (callPlan c k).bits))) (2 * r)).map (L).program.execute
    rw [← rowDraws_law, PMF.map_comp]
    exact congrArg (fun g => PMF.map g _) (funext fun bits =>
      trial_output (ctx := ctx) (hr := hr) (hreads := hreads) (hb := hb) r pre post bits)
  rw [hm]
  exact h

/-! ### Cost -/

/-- The source work bound of one attempt: reset and draw loading, one selector
and price fee per draw, block fuel times the callback and transaction fee, and
one final residual scan. -/
noncomputable def attemptBill (l : CallSetup.ApproxLocal c hk) (fixed : Resident.Fixed)
    (A R : ℕ) (M : ℝ) : ℕ :=
  Reset.work l.program.initial + (callPlan c k).K * (2 * (callPlan c k).bits + 1) +
  (callPlan c k).K *
    (TickWords.Resident.Loop.selectorFee fixed +
      priceFee l.precision l.table l.layout + 1) +
  l.program.fuel *
    (A + TransactionWords.fee l.trial l.n k l.layout + 3 * (k + 3 * l.trial.Lc) + 1) +
  (R + CombinedWords.sparseFee c.saddle (c.saddle.N * (2 * overlap + 1))
    (ResidualWords.LiveCost.levelBits l.precision)
    (PrimalWords.LiveCost.rawBits l.precision l.n M)
    (ResidualWords.LiveCost.rawBits l.precision l.n)) +
  c.saddle.N + c.saddle.p + 1

/-- All-path work of the compiled trial. -/
theorem trial_cost (r : ℕ) (pre post : List ℕ)
    (bits : Fin ((2 * r) * ((callPlan c k).K * 2 * (callPlan c k).bits)) → Fin 2)
    (bill : ℕ)
    (h : ∀ gs : Fin (callPlan c k).K → Draw (callPlan c k).D,
      (attemptRegion answer evaluate).plan.cost (headOf ctx (L) slot,
        rowBits (callPlan c k).bits (callPlan c k).K gs) ≤ bill) :
    (trialRegion copyCtx answer evaluate).plan.cost
        ((headOf ctx (L) slot, 2 * r, (callPlan c k).K * 2 * (callPlan c k).bits),
          (pre.length, pre ++ BitWords.encode bits ++ post)) ≤
      (2 * r) * ((headCopy copyCtx).plan.cost (headOf ctx (L) slot) +
          (3 * ((callPlan c k).K * 2 * (callPlan c k).bits) + 12 + bill)) +
        3 * ((2 * r) * ((callPlan c k).K * 2 * (callPlan c k).bits)) + 16 := by
  refine Engine.FlagRetry.reservedRegion_cost_le _ _ _ _ _ (fun i => ?_)
  let x : Engine.FlagRetry.Reserved (Head Ctx) :=
    ((headOf ctx (L) slot, 2 * r, (callPlan c k).K * 2 * (callPlan c k).bits),
      (pre.length, pre ++ BitWords.encode bits ++ post))
  let w := (callPlan c k).K * 2 * (callPlan c k).bits
  change 3 * w + 12 + (attemptRegion answer evaluate).plan.cost
    (Engine.SlicedRetry.argument (Engine.FlagRetry.cutInput x) i) ≤ 3 * w + 12 + bill
  have hlt (j : ℕ) : (Engine.FlagRetry.cutInput x).2.2.2.getD j 0 < 2 := by
    change (Engine.FlagRetry.segment (pre ++ BitWords.encode bits ++ post) pre.length
      (2 * r * w)).getD j 0 < 2
    have hl : (BitWords.encode bits).length = 2 * r * w := List.length_ofFn
    by_cases hj : j < 2 * r * w
    · have hj' : j < (Engine.FlagRetry.segment (pre ++ BitWords.encode bits ++ post) pre.length
          (2 * r * w)).length := by
          rw [Engine.FlagRetry.segment, List.length_map, List.length_range]; exact hj
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
      simp only [Engine.FlagRetry.segment, List.getElem_map, List.getElem_range, List.append_assoc]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        Nat.add_sub_cancel, List.getElem?_append_left (by omega),
        List.getElem?_eq_getElem (by omega), Option.getD_some]
      simp only [BitWords.encode, List.getElem_ofFn]
      exact Fin.isLt _
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
        simp [Engine.FlagRetry.segment]; omega)]
      decide
  have hrow : ∃ row : Fin w → Fin 2, Engine.SlicedRetry.slice (Engine.FlagRetry.cutInput x) i =
      BitWords.encode row := by
    have hlen : (Engine.SlicedRetry.slice (Engine.FlagRetry.cutInput x) i).length = w := by
      simp [Engine.SlicedRetry.slice]
      rfl
    have hall : ∀ v ∈ Engine.SlicedRetry.slice (Engine.FlagRetry.cutInput x) i, v < 2 := by
      intro v hv
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
      exact hlt _
    refine ⟨fun j => ⟨(Engine.SlicedRetry.slice (Engine.FlagRetry.cutInput x) i)[j.val]'(by
      omega), hall _ (List.getElem_mem _)⟩, ?_⟩
    apply List.ext_getElem
    · simp [BitWords.encode, hlen]
    · intro j h1 h2
      simp [BitWords.encode]
  obtain ⟨row, hrow⟩ := hrow
  have ha : Engine.SlicedRetry.argument (Engine.FlagRetry.cutInput x) i =
      (headOf ctx (L) slot, rowBits (callPlan c k).bits (callPlan c k).K
        (BitWords.draws _ _ row)) := by
    unfold Engine.SlicedRetry.argument rowBits
    rw [Equiv.symm_apply_apply, hrow]
    rfl
  rw [ha]
  exact Nat.add_le_add_left (h _) _

end Call

/-- One transaction on the resident tables with free primal words costs no more
than the source allowance. -/
private theorem block_work {S : SaddleSystem} {D K n k : ℕ} {t : Trial S D K}
    (hs : 2 ^ t.sampleBits ≤ n) (w : SampleWords t n) (a : BlockFlow.Ipm.Nonlinear.Words.Runtime.Layout)
    (slot : LocalBlock.Slots S) (z : Mutable) (ans : List Parts) (i : Fin S.q)
    (hdim : (Setup.members S i).length ≤ k)
    (hvol : ((Incident.columns S n i (slot i)).map fun c => c.2.2.length).sum ≤ t.Lc)
    (hl : (∑ u, |(observe S n z).1 u|) + ∑ j, |(observe S n z).2 j| < cutoff t.U)
    (hw : ∀ c, |value n (Members.updated S i (slot i) z ans c)| ≤
      BlockFlow.Ipm.Nonlinear.Refine.priceBound t.U) :
    GlobalBlockTable.Transaction.work
      ((GlobalBlockTable.pack (LocalBlock.rowsWith S n slot (offsetWords w.primal)), i.val),
        PriceTable.ofGrid t n, n, a.shape S.p S.q, z, ans) ≤
      TransactionWords.fee t n k a + 3 * (k + 3 * t.Lc) + 27 := by
  have hn : 0 < n := Nat.one_le_two_pow.trans hs
  set ms := Members.tableWith S i (slot i) (offsetWords w.primal) with hms
  set cols := Incident.columns S n i (slot i) with hcols
  have hml : ms.length = (Setup.members S i).length := List.length_map ..
  have hi : i.val < (LocalBlock.rowsWith S n slot (offsetWords w.primal)).length := by
    simp [LocalBlock.rowsWith]
  have he : (LocalBlock.rowsWith S n slot (offsetWords w.primal))[i.val] = (ms, cols) := by
    simp [LocalBlock.rowsWith, hms, hcols]
  have hc : cols.length ≤ t.Lc := Incident.columns_count t n i (slot i)
  have hbase : Members.base n (Members.current z) ms ≤
      Members.base n (Members.current z) (Members.table S n i (slot i)) := by
    unfold Members.base
    rw [BlockMass.mass_sum, BlockMass.mass_sum, hms]
    unfold Members.tableWith Members.table
    simp only [List.map_map, Function.comp_def]
    apply List.sum_le_sum
    intro c _
    have hle : w.primal c ≤ Engine.FixedGrid.magnitude (truncateReal n (S.F 0 c)) := by
      rw [truncateReal_magnitude]
      apply Nat.le_floor
      have hnr : (0:ℝ) < n := by exact_mod_cast hn
      have h := (div_le_iff₀ hnr).mp (w.lower c)
      linarith
    have ho : Setup.offset S n c =
        (Engine.FixedGrid.magnitude (truncateReal n (S.F 0 c)), 0) :=
      (congrFun (offsetWords_ofGrid (t := t) hs) c).symm
    simp only [Function.comp_apply, ho, offsetWords, Engine.FixedGrid.Price.blockLeaf]
    refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left ?_ _))
    simpa [Engine.FixedGrid.magnitude, Engine.FixedGrid.normalize] using hle
  have hb := LocalEmitWords.Packed.batch_work_bound_of_base t hn z i (slot i) ans hl hw _ hbase
  have hsel : GlobalBlockTable.work
      (GlobalBlockTable.pack (LocalBlock.rowsWith S n slot (offsetWords w.primal)), i.val) ≤
      3 * (k + 3 * t.Lc) + 25 := by
    rw [GlobalBlockTable.work_of _ hi, he]
    have hv := hvol
    dsimp only
    omega
  have hcount : IncidentWords.count (LocalEmitWords.Packed.incidentInput
      (PriceTable.ofGrid t n, n, z, ans, ms, IncidentWords.tableOf cols)) ≤ t.Lc :=
    IncidentWords.count_le_trial t n i (slot i) z ans
  have htr : TransactionWords.work
      ((PriceTable.ofGrid t n, n, z, ans, ms, IncidentWords.tableOf cols),
        a.shape S.p S.q, i.val) ≤ TransactionWords.fee t n k a := by
    rw [TransactionWords.work_split]
    change LocalEmitWords.Packed.work (PriceTable.ofGrid t n, n, z, ans, ms,
        IncidentWords.tableOf cols) + ms.length +
      IncidentWords.count (LocalEmitWords.Packed.incidentInput
        (PriceTable.ofGrid t n, n, z, ans, ms, IncidentWords.tableOf cols)) *
        (priceWriteWork (a.shape S.p S.q) + 4) + 2 * (a.h + 1) + 21 ≤ _
    rw [LocalEmitWords.Packed.work_of]
    have hc' := Nat.mul_le_mul_right (priceWriteWork (a.shape S.p S.q) + 4) hcount
    have hb' : PatchBatch.work (n, (PriceTable.ofGrid t n).1,
        Members.base n (Members.current z) ms, Incident.items n z ans cols) ≤
        t.Lc * LocalEmitWords.Packed.batchUnit t n + 9 := hb
    unfold TransactionWords.fee
    simp only [Nat.mul_add] at hc' ⊢
    have hv := hvol
    omega
  change GlobalBlockTable.work (GlobalBlockTable.pack (LocalBlock.rowsWith S n slot
      (offsetWords w.primal)), i.val) + TransactionWords.work
      (GlobalBlockTable.Transaction.transactionInput _) + 2 ≤ _
  rw [GlobalBlockTable.Transaction.input_eq]
  dsimp only
  rw [GlobalBlockTable.output_of _ hi, he]
  dsimp only
  omega

/-- The source meter of the resident countdown, and validity of its final
state: every tick pays the selector and a price step, and only a selected
block pays the block allowance, which consumes one unit of fuel. -/
private theorem resident_charge {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap k : ℕ}
    {c : Call d q overlap} {hk : BlockWidth I k} (ctx : Ctx) {n : ℕ}
    {enough : 2 ^ CallSetup.bits c hk ≤ n} {response : Response c.saddle}
    {approximate : CallApprox c k (storedResponse c n response)}
    {words : SampleWords (ofCall c k hk (storedResponse c n response) approximate) n}
    {slot : LocalBlock.Slots c.saddle} {g : LocalBlock.Oracle}
    {f : Context.Provider Ctx} {F : Ctx × Mutable → List Parts}
    (l : CallSetup.ApproxLocal c hk)
    (hl : l = CallSetup.mountApprox c hk n enough response approximate words slot g
      (fun z => F (ctx, z)))
    (hr : l.Ready) (hreads : Reads f (headOf ctx l slot) g) (hb : AnswersBounded l g)
    (fee : Ctx × Selected → ℕ) (A : ℕ)
    (hA : ∀ z, Valid l.precision l.n l.layout (CacheRep l.precision l.n) z →
      z.1.2.2 < l.layout.stop → ∀ i : Fin c.saddle.q, ∀ fuel,
        fee (ctx, selectedAt (headOf ctx l slot).fixed z i.val fuel) ≤ A)
    (tape : List Resident.DrawWord) (xs : List (Draw (callPlan c k).D)) (i b : ℕ) (z : Mutable)
    (hlen : tape.length = i + xs.length)
    (htape : tape.drop i = xs.map (fun x => (x.1.val, x.2.val)))
    (hz : Valid l.precision l.n l.layout (CacheRep l.precision l.n) z) :
    Countdown.charge Resident.status (Resident.activeStep (Context.fix f ctx))
        (Context.tickWork f fee ctx) xs.length
        ((headOf ctx l slot).fixed, (i, b, 0, tape.length), z, tape) ≤
      xs.length * (Resident.Loop.selectorFee (headOf ctx l slot).fixed +
          priceFee l.precision l.table l.layout + 24) +
        b * (A + TransactionWords.fee l.trial l.n k l.layout + 6 * k + 9 * l.trial.Lc + 60) + 1 ∧
    Valid l.precision l.n l.layout (CacheRep l.precision l.n)
      (Countdown.run Resident.status (Resident.activeStep (Context.fix f ctx)) xs.length
        ((headOf ctx l slot).fixed, (i, b, 0, tape.length), z, tape)).2.2.1 := by
  subst hl
  set L := CallSetup.mountApprox c hk n enough response approximate words slot g
    (fun z => F (ctx, z)) with hL
  have ha : Config L.precision L.n L.layout := Setup.config_with L.sample L.words
  have hcorr := L.correct hr
  set env := L.layout.env c.saddle.p c.saddle.q (callPlan c k).D with henv
  set static : TickWords.Static := (headOf ctx L slot).fixed.2 with hstatic
  have hfixed : (headOf ctx L slot).fixed = (env, static) := rfl
  set Pf := Resident.Loop.selectorFee (headOf ctx L slot).fixed +
    priceFee L.precision L.table L.layout + 24 with hPf
  set Bf := A + TransactionWords.fee L.trial L.n k L.layout + 6 * k + 9 * L.trial.Lc + 60 with hBf
  induction xs generalizing i b z with
  | nil => exact ⟨by simp [Countdown.charge], hz⟩
  | cons x xs ih =>
    have hlen' : tape.length = (i + 1) + xs.length := by
      rw [hlen, List.length_cons]; omega
    have hdraw : Storage.read tape i = (x.1.val, x.2.val) := by
      have h := congrArg (fun l => l[0]?) htape
      simp only [List.getElem?_drop, Nat.add_zero, List.map_cons, List.getElem?_cons_zero] at h
      simp [Storage.read, Coordinates.read, h]
    have htape' : tape.drop (i + 1) = xs.map (fun x => (x.1.val, x.2.val)) := by
      rw [← List.drop_drop, htape]
      rfl
    set st : Resident.State := ((env, static), (i, b, 0, tape.length), z, tape) with hst
    set u := L.layout.packed c.saddle.p c.saddle.q z b x with hu
    set s : Selected := (CappedSelect.output u, static) with hs
    have hsel : select (Resident.request st) = s := by
      change (CappedSelect.output (env, b, z, Storage.read tape i), static) = s
      rw [hdraw]
      rfl
    have hret : (CappedSelect.output u).2 = (env, z) :=
      L.layout.packed_retained c.saddle.p c.saddle.q z b x
    set ans := Answer.answer (Context.fix f ctx) s with hans
    set z' := TickWords.state (dispatch (s, ans)) with hz'
    have hstep : Resident.activeStep (Context.fix f ctx) st =
        ((env, static), (i + 1, (CappedSelect.output u).1.2, Resident.terminal s, tape.length),
          z', tape) := by
      have hd := dispatch_retained (s, ans)
      unfold Resident.activeStep Resident.finish Answer.tick Answer.complete
      rw [hsel, ← hans, hd, ← hz']
      have ht : Resident.terminal (((CappedSelect.output u).1, env, z'), static) =
          Resident.terminal s := by
        unfold Resident.terminal
        rw [hs]
        dsimp only
        rw [hret]
      have hw : (withState (s, ans) z').1 = (((CappedSelect.output u).1, env, z'), static) := by
        change (((CappedSelect.output u).1, (CappedSelect.output u).2.1, z'), static) = _
        rw [hret]
      rw [hw, ht]
      rfl
    have hfuel := Resident.active_fuel_charge (f := Context.fix f ctx) st
    rw [hsel, hstep] at hfuel
    change (if Answer.activeBlock s then 1 else 0) + (CappedSelect.output u).1.2 = b at hfuel
    have hres := L.layout.packed_result c.saddle.p c.saddle.q z b x
    rw [← hu] at hres
    have hopt : CappedSelect.options env = c.saddle.p + c.saddle.q := rfl
    have henvs : s.1.2.1 = env := congrArg Prod.fst hret
    have hstate : s.1.2.2 = z := congrArg Prod.snd hret
    have hidle (hc : c.saddle.p + c.saddle.q ≤ (CappedSelect.output u).1.1) : z' = z := by
      have h := dispatch_idle (s, ans) (by
        change CappedSelect.options (CappedSelect.output u).2.1 ≤ (CappedSelect.output u).1.1
        rw [hret]
        exact hc)
      rw [hz', h]
      exact hstate
    -- a selected option is unstopped
    have hlive (hc : (CappedSelect.output u).1.1 < c.saddle.p + c.saddle.q) :
        z.1.2.2 < L.layout.stop := by
      refine lt_of_not_ge (fun hstop => ?_)
      rw [if_pos hstop] at hres
      have : (CappedSelect.output u).1.1 = c.saddle.p + c.saddle.q + 1 := by rw [hres]
      omega
    have hnext : Valid L.precision L.n L.layout (CacheRep L.precision L.n) z' := by
      by_cases hc : (CappedSelect.output u).1.1 < c.saddle.p + c.saddle.q
      · have h := resident_act (ctx := ctx) (hr := hr) (hreads := hreads) (hb := hb) z hz
          (hlive hc) ⟨_, hc⟩ u hret rfl
        change z' = _ at h
        rw [h]
        exact hcorr.keep_valid ha hz (hlive hc) _
      · rw [hidle (by omega)]
        exact hz
    have hblock (hab : Answer.activeBlock s) :
        Context.tickWork f fee ctx st ≤ Resident.Loop.selectorFee (env, static) + Bf := by
      have hcode : c.saddle.p ≤ (CappedSelect.output u).1.1 ∧
          (CappedSelect.output u).1.1 < c.saddle.p + c.saddle.q := by
        have h := hab
        unfold Answer.activeBlock at h
        rw [henvs] at h
        exact h
      have hlv := hlive hcode.2
      set j := (CappedSelect.output u).1.1 - c.saddle.p with hj
      have hjq : j < c.saddle.q := by omega
      have hsat : s = selectedAt (headOf ctx L slot).fixed z j (CappedSelect.output u).1.2 := by
        refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) hret) rfl
        change (CappedSelect.output u).1.1 = c.saddle.p + j
        omega
      have hfee : fee (ctx, s) ≤ A := by
        rw [hsat]
        exact hA z hz hlv ⟨j, hjq⟩ _
      have hfs : f (ctx, s) = g z j := by
        rw [hsat]
        exact hreads z j _
      have hbd := hb z hz hlv ⟨j, hjq⟩
      have hans' : ans = g z j := by
        rw [hans]
        unfold Answer.answer
        rw [if_pos hab]
        unfold Context.fix
        rw [Resident.BoundedAnswer.output_live (fun s => f (ctx, s)) s L.trial ha.positive
          (by
            change s.1.2.1.2.2.2 = _
            rw [henvs]
            exact ha.stop)
          (by rw [hfs]; exact hbd.2)]
        exact hfs
      have hph : ¬priceHit (s, ans) := by
        unfold priceHit
        change ¬(CappedSelect.output u).1.1 < s.1.2.1.1.1
        rw [henvs]
        exact not_lt.mpr hcode.1
      have hbh : blockHit (s, ans) := by
        unfold blockHit
        change (CappedSelect.output u).1.1 < CappedSelect.options s.1.2.1
        rw [henvs]
        exact hcode.2
      have hsmall : (∑ a, |(observe c.saddle L.n z).1 a|) +
          ∑ a, |(observe c.saddle L.n z).2 a| < cutoff L.trial.U :=
        lt_of_not_ge (fun h => (not_le.mpr hlv) ((ha.stopped hz.1.1).mpr h))
      have hupd : ∀ a, |value L.n (Members.updated c.saddle ⟨j, hjq⟩ (slot ⟨j, hjq⟩) z (g z j) a)| ≤
          BlockFlow.Ipm.Nonlinear.Refine.priceBound L.trial.U := by
        intro a
        have hY : 0 ≤ BlockFlow.Ipm.Nonlinear.Refine.priceBound L.trial.U :=
          zero_le_one.trans (Correction.lower L.trial)
        unfold Members.updated
        split
        · unfold Storage.read Coordinates.read
          cases h : (g z j)[slot ⟨j, hjq⟩ a]? with
          | none => simpa [value, raw] using hY
          | some v => exact (hbd.2 v (List.mem_of_getElem? h)).2
        · have h1 : ∑ a, |(observe c.saddle L.n z).1 a| ≤
              BlockFlow.Ipm.Nonlinear.Refine.priceBound L.trial.U := by
            have h2 : 0 ≤ ∑ a, |(observe c.saddle L.n z).2 a| :=
              Finset.sum_nonneg fun _ _ => abs_nonneg _
            linarith [L.trial.region.cover]
          exact (Finset.single_le_sum (fun _ _ => abs_nonneg _) (Finset.mem_univ a)).trans h1
      have hdim : (Setup.members c.saddle ⟨j, hjq⟩).length ≤ k := by
        have h : (c.saddle.blockDim ⟨j, hjq⟩ : ℝ) ≤ (k : ℝ) := L.trial.dim ⟨j, hjq⟩
        refine le_trans (le_of_eq ?_) (Nat.cast_le.mp h)
        exact Setup.length_members _ _
      have hvol : ((Incident.columns c.saddle L.n ⟨j, hjq⟩ (slot ⟨j, hjq⟩)).map
          fun c => c.2.2.length).sum ≤ L.trial.Lc := by
        have h := IncidentWords.volume_ofCall_le c k hk _ L.approximate L.n ⟨j, hjq⟩
          (slot ⟨j, hjq⟩) z (g z j)
        rwa [IncidentWords.volume_of] at h
      have hwork : GlobalBlockTable.Transaction.work
          ((GlobalBlockTable.pack (LocalBlock.rowsWith c.saddle L.n slot
            (offsetWords L.words.primal)), j), PriceTable.ofGrid L.trial L.n, L.n,
            L.layout.shape c.saddle.p c.saddle.q, z, g z j) ≤
          TransactionWords.fee L.trial L.n k L.layout + 3 * (k + 3 * L.trial.Lc) + 27 :=
        block_work (t := L.trial) L.sample L.words L.layout slot z (g z j) ⟨j, hjq⟩
          hdim hvol hsmall hupd
      have hargs : blockArgs (s, ans) = ((GlobalBlockTable.pack (LocalBlock.rowsWith c.saddle L.n
          slot (offsetWords L.words.primal)), j), PriceTable.ofGrid L.trial L.n, L.n,
          L.layout.shape c.saddle.p c.saddle.q, z, g z j) := by
        unfold blockArgs blockIndex code TickWords.env TickWords.state
        change ((s.2.1, (CappedSelect.output u).1.1 - s.1.2.1.1.1), s.2.2.1, s.2.2.2,
          s.1.2.1.1, s.1.2.2, ans) = _
        rw [henvs, hstate, hans']
        rfl
      have hd : dispatchWork (s, ans) = GlobalBlockTable.Transaction.work (blockArgs (s, ans)) + 4 := by
        simp [dispatchWork, hph, hbh]
      have hlen3 : (f (ctx, s)).length ≤ k := by rw [hfs]; exact hbd.1
      unfold Context.tickWork
      dsimp only
      rw [hsel, ← hans, if_pos hab, hd, hargs]
      change Resident.Loop.selectorFee (env, static) + _ + 2 ≤ _
      rw [hBf]
      omega
    have hother (hab : ¬Answer.activeBlock s) :
        Context.tickWork f fee ctx st ≤ Resident.Loop.selectorFee (env, static) +
          priceFee L.precision L.table L.layout + 12 := by
      have hd : dispatchWork (s, ans) ≤ priceFee L.precision L.table L.layout + 6 := by
        unfold dispatchWork
        by_cases hph : priceHit (s, ans)
        · rw [if_pos hph]
          have hcp : (CappedSelect.output u).1.1 < c.saddle.p := by
            have h := hph
            unfold priceHit at h
            change (CappedSelect.output u).1.1 < s.1.2.1.1.1 at h
            rwa [henvs] at h
          have hlv := hlive (by omega)
          have hp := priceProvider_cost_live ha hz.1 hlv L.table ⟨_, hcp⟩
          have hargs : priceArgs (s, ans) =
              ((L.table, L.n, z, (CappedSelect.output u).1.1),
                L.layout.shape c.saddle.p c.saddle.q) := by
            unfold priceArgs code TickWords.env TickWords.state
            change ((s.2.2.1, s.2.2.2, s.1.2.2, (CappedSelect.output u).1.1), s.1.2.1.1) = _
            rw [henvs, hstate]
            rfl
          rw [hargs]
          unfold PriceTransactionWords.work priceFee
          change priceProviderPlan.cost (L.table, L.n, z, (CappedSelect.output u).1.1) ≤ _ at hp
          dsimp only
          omega
        · have hbh : ¬blockHit (s, ans) := by
            intro h
            refine hab ?_
            exact (Answer.active_iff s ans).mpr ⟨hph, h⟩
          rw [if_neg hph, if_neg hbh]
          omega
      unfold Context.tickWork
      dsimp only
      rw [hsel, ← hans, if_neg hab]
      change Resident.Loop.selectorFee (env, static) + _ + 2 ≤ _
      omega
    have hprice : Context.tickWork f fee ctx st + 2 ≤
        Pf + (if Answer.activeBlock s then Bf else 0) := by
      rw [hPf, hfixed]
      by_cases hab : Answer.activeBlock s
      · rw [if_pos hab]
        have h := hblock hab
        omega
      · rw [if_neg hab]
        have h := hother hab
        omega
    have hfuel' : (if Answer.activeBlock s then Bf else 0) + (CappedSelect.output u).1.2 * Bf =
        b * Bf := by
      rw [← hfuel]
      split <;> ring
    have ih' := ih (i + 1) (CappedSelect.output u).1.2 z' hlen' htape' hnext
    have hc0 : Countdown.charge Resident.status (Resident.activeStep (Context.fix f ctx))
        (Context.tickWork f fee ctx) (x :: xs).length st =
        Context.tickWork f fee ctx st + 2 + Countdown.charge Resident.status
          (Resident.activeStep (Context.fix f ctx)) (Context.tickWork f fee ctx) xs.length
          ((env, static), (i + 1, (CappedSelect.output u).1.2, Resident.terminal s, tape.length),
            z', tape) := by
      rw [List.length_cons, Countdown.charge, if_pos (show Resident.status st = 0 from rfl), hstep]
    have hr0 : Countdown.run Resident.status (Resident.activeStep (Context.fix f ctx))
        (x :: xs).length st = Countdown.run Resident.status
          (Resident.activeStep (Context.fix f ctx)) xs.length
          ((env, static), (i + 1, (CappedSelect.output u).1.2, Resident.terminal s, tape.length),
            z', tape) := by
      rw [List.length_cons, Countdown.run, if_pos (show Resident.status st = 0 from rfl), hstep]
    change Countdown.charge _ _ _ (x :: xs).length st ≤ _ ∧
      Valid _ _ _ _ (Countdown.run _ _ (x :: xs).length st).2.2.1
    rw [hc0, hr0, List.length_cons, Nat.add_mul, Nat.one_mul]
    by_cases hterm : Resident.terminal s = 0
    · have h1 : Countdown.charge Resident.status (Resident.activeStep (Context.fix f ctx))
          (Context.tickWork f fee ctx) xs.length ((env, static), (i + 1,
            (CappedSelect.output u).1.2, Resident.terminal s, tape.length), z', tape) ≤
          xs.length * Pf + (CappedSelect.output u).1.2 * Bf + 1 := by
        rw [hterm]
        exact ih'.1
      refine ⟨by omega, ?_⟩
      rw [hterm]
      exact ih'.2
    · have hh : Resident.status ((env, static), (i + 1, (CappedSelect.output u).1.2,
          Resident.terminal s, tape.length), z', tape) ≠ 0 := hterm
      rw [run_halted _ _ _ hh]
      refine ⟨?_, hnext⟩
      have h1 : Countdown.charge Resident.status (Resident.activeStep (Context.fix f ctx))
          (Context.tickWork f fee ctx) xs.length ((env, static), (i + 1,
            (CappedSelect.output u).1.2, Resident.terminal s, tape.length), z', tape) = 1 := by
        cases xs.length with
        | zero => rfl
        | succ m => rw [Countdown.charge, if_neg hh]
      rw [h1]
      have h2 : (if Answer.activeBlock s then Bf else 0) ≤ b * Bf := by omega
      omega

private theorem attempt_arith (K b Rs dw Lw Sf Pr Fu A Tf k Lc Rf N p : ℕ) (hk : 1 ≤ k)
    (hdw : dw ≤ 25 * (K * (2 * b + 1)) + 12)
    (hL : Lw ≤ 21 * (K * (Sf + Pr + 24) + Fu * (A + Tf + 6 * k + 9 * Lc + 60) + 1)) :
    dw + Rs + Lw + (Rf + (N + p)) + 40 ≤
      5000 * (Rs + K * (2 * b + 1) + K * (Sf + Pr + 1) +
        Fu * (A + Tf + 3 * (k + 3 * Lc) + 1) + Rf + N + p + 1) + 5000 := by
  have hPr : K * (Sf + Pr + 24) ≤ 24 * (K * (Sf + Pr + 1)) := by
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have hBl : Fu * (A + Tf + 6 * k + 9 * Lc + 60) ≤
      60 * (Fu * (A + Tf + 3 * (k + 3 * Lc) + 1)) := by
    rw [Nat.mul_left_comm 60]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

/-- All-path work of one attempt on every binary row. The constant depends on
the compiled regions only, not on the call, its data or the tape. -/
theorem attempt_cost [Loader Ctx] [MachineKit.Control.Layout.MetricBound Ctx]
    {f : Context.Provider Ctx} {F : Ctx × Mutable → List Parts}
    (answer : VerifiedRegion (fun x : Ctx × Selected => (x, f x)))
    (evaluate : VerifiedRegion (fun x : Ctx × Mutable => (x, F x))) :
    ∃ C : ℕ, ∀ (I : BlockInstance) (d : Problem I) (q : ℝ) (overlap k : ℕ)
      (c : Call d q overlap) (hk : BlockWidth I k) (ctx : Ctx) (n : ℕ)
      (enough : 2 ^ CallSetup.bits c hk ≤ n) (response : Response c.saddle)
      (approximate : CallApprox c k (storedResponse c n response))
      (words : SampleWords (ofCall c k hk (storedResponse c n response) approximate) n)
      (slot : LocalBlock.Slots c.saddle) (g : LocalBlock.Oracle),
      let l := CallSetup.mountApprox c hk n enough response approximate words slot g
        (fun z => F (ctx, z))
      let h := headOf ctx l slot
      l.Ready → Reads f h g → AnswersBounded l g → ∀ (A R : ℕ) (M : ℝ),
      (∀ z, Valid l.precision n l.layout (CacheRep l.precision n) z →
        z.1.2.2 < l.layout.stop → ∀ i : Fin c.saddle.q, ∀ fuel,
          answer.plan.cost (ctx, selectedAt h.fixed z i.val fuel) ≤ A) →
      (∀ z, Valid l.precision n l.layout (CacheRep l.precision n) z →
        z.1.2.2 < l.layout.stop → evaluate.plan.cost (ctx, z) ≤ R) →
      (∀ z, Valid l.precision n l.layout (CacheRep l.precision n) z →
        z.1.2.2 < l.layout.stop → ∀ a : Fin c.saddle.N,
          |value n (Storage.read (F (ctx, z)) a.val)| ≤ M) →
      ∀ gs : Fin (callPlan c k).K → Draw (callPlan c k).D,
        (attemptRegion answer evaluate).plan.cost
            (h, rowBits (callPlan c k).bits (callPlan c k).K gs) ≤
          C * attemptBill l h.fixed A R M + C := by
  refine ⟨5000, ?_⟩
  intro I d q overlap k c hk ctx n enough response approximate words slot g l h hr hreads hb
    A R M hA hF hM gs
  have ha : Config l.precision l.n l.layout := Setup.config_with l.sample l.words
  have hx : InitialData l.precision l.n l.layout
      (Setup.initialWith l.trial l.n (offsetWords l.words.primal)) :=
    Setup.initial_valid_with l.sample l.words
  obtain ⟨hret, hzero⟩ := hx.reset ha.positive
  have hv : Valid l.precision l.n l.layout (CacheRep l.precision l.n)
      (Reset.reset h.initial) :=
    ⟨hret, by
      change c.saddle.Dom (observe c.saddle l.n (Reset.reset
        (Setup.initialWith l.trial l.n (offsetWords l.words.primal)))).1
      rw [hzero]
      exact c.saddle.lo_neg⟩
  set x : Head Ctx × List ℕ := (h, rowBits (callPlan c k).bits (callPlan c k).K gs) with hxx
  set tape := (List.ofFn gs).map (fun x : Draw (callPlan c k).D => (x.1.val, x.2.val)) with htape
  have htl : tape.length = (List.ofFn gs).length := by rw [htape, List.length_map]
  have hK : (List.ofFn gs).length = (callPlan c k).K := List.length_ofFn
  have hdraw : BlockFlow.Word.Trial.AttemptWords.drawList (h.draws, h.bits, h.alphabet, x.2) =
      tape := drawWords_rowBits (callPlan c k).bits (callPlan c k).K gs
  have hcharge := resident_charge ctx (F := F) l rfl hr hreads hb answer.plan.cost A hA tape
    (List.ofFn gs) 0 h.fuel (Reset.reset h.initial) (by omega) (by rw [List.drop_zero]) hv
  set st : Resident.State := (h.fixed, (0, h.fuel, 0, tape.length), Reset.reset h.initial, tape)
    with hst
  have hloop : BlockFlow.Word.Trial.AttemptWords.loopState f x =
      Countdown.run Resident.status (Resident.activeStep (Context.fix f ctx))
        (List.ofFn gs).length st := by
    change (BlockFlow.Word.Trial.ContextLoop.output f (ctx, Resident.init
      (h.fixed, h.fuel, Reset.reset h.initial,
        BlockFlow.Word.Trial.AttemptWords.drawList (h.draws, h.bits, h.alphabet, x.2)))).2 = _
    rw [hdraw, ← htl]
    rfl
  have hfinal : Valid l.precision l.n l.layout (CacheRep l.precision l.n)
      (BlockFlow.Word.Trial.AttemptWords.loopState f x).2.2.1 := by
    rw [hloop]
    exact hcharge.2
  set zf := (BlockFlow.Word.Trial.AttemptWords.loopState f x).2.2.1 with hzf
  -- the final evaluation and residual scan, on unstopped states only
  set Rf := R + CombinedWords.sparseFee c.saddle (c.saddle.N * (2 * overlap + 1))
    (ResidualWords.LiveCost.levelBits l.precision)
    (PrimalWords.LiveCost.rawBits l.precision l.n M)
    (ResidualWords.LiveCost.rawBits l.precision l.n) + (c.saddle.N + c.saddle.p) with hRf
  have hscan : ¬x.1.2.1.1.2.2.2 ≤ zf.1.2.2 →
      evaluate.plan.cost (x.1.1, zf) +
        CombinedWords.work ((x.1.2.2.2.2.2.1, x.1.2.1.2.2.2, x.1.2.1.2.2.1.2.1, zf,
          F (x.1.1, zf)), x.1.2.1.2.2.1) +
        (BlockFlow.Word.Trial.AttemptWords.residualList F x.1 zf).length ≤ Rf := by
    intro hs
    have hstop : zf.1.2.2 < l.layout.stop := lt_of_not_ge hs
    have hlive : Live c.saddle l.n l.layout zf := ⟨hfinal.2, hstop⟩
    have he := hF zf hfinal hstop
    have hp := PriceTable.ofGrid_rep l.trial l.n
    have hw := CombinedWords.work_canonical ha hp hfinal.1 hlive (F (ctx, zf))
      (hM zf hfinal hstop)
    have hm := CombinedWords.sparseFee_mono c.saddle (CallSetup.Funding.canonical_nnz_bound c l.n)
      (le_refl (ResidualWords.LiveCost.levelBits l.precision))
      (le_refl (PrimalWords.LiveCost.rawBits l.precision l.n M))
      (le_refl (ResidualWords.LiveCost.rawBits l.precision l.n))
    have hlen : (BlockFlow.Word.Trial.AttemptWords.residualList F x.1 zf).length =
        c.saddle.N + c.saddle.p := by
      change ((PrimalTable.canonical c.saddle l.n).residuals l.n l.table.2.1 zf (F (ctx, zf)) ++
        l.table.residuals l.n zf).length = _
      rw [List.length_append]
      have h1 := (PrimalTable.canonical_rep c.saddle l.n).length
      have h2 : l.table.2.2.length = c.saddle.p := hp.cols
      simp [PrimalTable.residuals, PriceTable.residuals, h1, h2]
    change evaluate.plan.cost (ctx, zf) + CombinedWords.work ((PrimalTable.canonical c.saddle l.n,
      l.n, truncateReal l.n c.saddle.mu, zf, F (ctx, zf)), PriceTable.ofGrid l.trial l.n) +
      (BlockFlow.Word.Trial.AttemptWords.residualList F x.1 zf).length ≤ Rf
    rw [hRf]
    omega
  have hreg := BlockFlow.Word.Trial.AttemptWords.region_cost (F := F) answer evaluate x Rf hscan
  have hcost : (attemptRegion answer evaluate).plan.cost x =
      (BlockFlow.Word.Trial.AttemptWords.region (F := F) answer evaluate).plan.cost x := rfl
  rw [hcost]
  refine hreg.trans ?_
  have hmeter := BlockFlow.Word.Trial.ContextLoop.meter_le answer (x.1.1, st)
  have hinit : Resident.init (x.1.2.1, x.1.2.2.2.1, Reset.reset x.1.2.2.1,
      BlockFlow.Word.Trial.AttemptWords.drawList (x.1.2.2.2.2.2.2.1, x.1.2.2.2.2.2.2.2,
        x.1.2.1.1.2.2.1.2.1, x.2)) = st := by
    change Resident.init (h.fixed, h.fuel, Reset.reset h.initial,
      BlockFlow.Word.Trial.AttemptWords.drawList (h.draws, h.bits, h.alphabet, x.2)) = _
    rw [hdraw]
    rfl
  have hL : (BlockFlow.Word.Trial.ContextLoop.loopRegion answer).plan.cost (x.1.1,
      Resident.init (x.1.2.1, x.1.2.2.2.1, Reset.reset x.1.2.2.1,
        BlockFlow.Word.Trial.AttemptWords.drawList (x.1.2.2.2.2.2.2.1, x.1.2.2.2.2.2.2.2,
          x.1.2.1.1.2.2.1.2.1, x.2))) ≤
      21 * ((callPlan c k).K * (Resident.Loop.selectorFee h.fixed +
          priceFee l.precision l.table l.layout + 24) +
        h.fuel * (A + TransactionWords.fee l.trial l.n k l.layout + 6 * k + 9 * l.trial.Lc + 60)
          + 1) := by
    rw [hinit]
    refine hmeter.trans (Nat.mul_le_mul_left _ ?_)
    have hrem : Resident.remaining st = (List.ofFn gs).length := htl
    have h1 := hcharge.1
    rw [hK] at h1
    refine le_trans (le_of_eq ?_) h1
    unfold Countdown.metered
    rw [hrem, hK]
    rfl
  have hdw : BlockFlow.Word.Trial.AttemptWords.drawWork (x.1.2.2.2.2.2.2.1,
      x.1.2.2.2.2.2.2.2, x.1.2.1.1.2.2.1.2.1, x.2) ≤
      25 * ((callPlan c k).K * (2 * (callPlan c k).bits + 1)) + 12 := by
    change (callPlan c k).K * 2 * (1 + (2 * (callPlan c k).bits + 4) + 5) +
      (callPlan c k).K * 2 + 3 * (callPlan c k).K + 12 ≤ _
    nlinarith only [Nat.zero_le ((callPlan c k).K * (callPlan c k).bits)]
  unfold attemptBill
  rw [hRf]
  exact attempt_arith _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk.1 hdw hL

end BlockFlow.Word.Trial
