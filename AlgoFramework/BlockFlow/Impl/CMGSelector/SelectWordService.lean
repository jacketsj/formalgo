import BlockFlow.Impl.CMGSelector.SelectWordBounds
import BlockFlow.Impl.Finite.RationalServiceBound

/-! # Public word service for cut selection

The same compiled retained program handles every selector
call. The established common-grid width envelope supplies
its guard cap. The exact input code length and explicit
arithmetic fee give near-linear physical word work.
-/

namespace BlockFlow.Impl.CMGSelector.SelectWords

open Engine Engine.RationalWords Formalgo Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Gen BlockFlow.Spec

variable {n D F M N R k : Nat}

private theorem codeLen {A : Type} [Code A Nat] (xs : List A) (s : Nat)
    (h : ∀ z : A, (words z).length = s) : (words xs).length = 1+s*xs.length := by
  change (xs.length :: xs.flatMap (Code.encode (Value := Nat))).length = _
  simp only [List.length_cons,List.length_flatMap,h,List.map_const',List.sum_replicate,nsmul_eq_mul,Nat.cast_id]
  ring

-- Sketch: Two scalar headers and three array headers,
-- two rational tables, and the explicit active vertex list.
theorem source_length (C : Nat) (d p : Fin n → ℚ) (active : List (Fin n)) :
    (words (MomentWords.source C d p active)).length = 5+6*n+active.length := by
  change ([C] ++ (words (List.ofFn (encode ∘ d)) ++ words (List.ofFn (encode ∘ p))) ++
    ([active.length] ++ words (active.map Fin.val))).length = _
  rw [List.length_append,List.length_append,List.length_append,List.length_append,
    codeLen _ 3 (fun _ : Words => rfl),codeLen _ 3 (fun _ : Words => rfl),codeLen _ 1 (fun _ : Nat => rfl)]
  simp
  ring

private theorem fits_width {a : ℚ} {b : Nat} (h : RatWidth b a) : WordMetric.Fits (2^b) (encode a) := by
  have hf := Finite.RationalService.width_fits h
  obtain ⟨h₁,h₂⟩ := FixedGrid.part_le_magnitude (encode a).1
  exact WordMetric.prod (WordMetric.prod (WordMetric.nat (h₁.trans hf.num))
    (WordMetric.nat (h₂.trans hf.num))) (WordMetric.nat hf.den)

-- Sketch: Every stored coordinate and its finite vertex ID
-- fits the common public cap. Reading the packed input and
-- its code length adds only a fixed four-bit allowance.
theorem source_metric (d p : Fin n → ℚ) (active : List (Fin n)) (hn : n ≤ 2^k)
    (hlen : active.length ≤ 2^k) (hd : ∀ i, RatWidth (2*k+1) (d i)) (hp : ∀ i, RatWidth (2*k+1) (p i)) :
    inputMetric (MomentWords.source (2^(selectorBits k)) d p active) ≤ 2^(selectorBits k+4) := by
  let W := selectorBits k
  have hk : k ≤ W := by unfold W selectorBits; omega
  have hb : 2*k+1 ≤ W := by unfold W selectorBits; omega
  have hs : 2^k ≤ 2^W := Nat.pow_le_pow_right (by decide) hk
  have hvec (a : Fin n → ℚ) (ha : ∀ i, RatWidth (2*k+1) (a i)) :
      WordMetric.Fits (2^W) (List.ofFn (encode ∘ a)) := by
    apply WordMetric.list (by simpa using hn.trans hs)
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact fits_width ((ha i).mono hb)
  have ha : WordMetric.Fits (2^W) (active.map Fin.val) := by
    apply WordMetric.list (by simpa using hlen.trans hs)
    intro z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    exact WordMetric.nat (v.isLt.le.trans (hn.trans hs))
  have hf : WordMetric.Fits (2^W) (MomentWords.source (2^W) d p active) :=
    WordMetric.prod (WordMetric.nat le_rfl) (WordMetric.prod
      (WordMetric.prod (hvec d hd) (hvec p hp)) (WordMetric.prod (WordMetric.nat (hlen.trans hs)) ha))
  have hpow : 2^W ≤ 2^(W+4) := Nat.pow_le_pow_right (by decide) (by omega)
  apply WordMetric.metric_le (fun e he => (hf e he).trans hpow)
  rw [show (Code.encode (Value := Nat) (MomentWords.source (2^W) d p active)).length = _ from source_length _ _ _ _,pow_add]
  have hpos : 0 < (2:Nat)^W := by positivity
  have h₁ := hn.trans hs
  have h₂ := hlen.trans hs
  omega

-- Sketch: Sum the explicitly charged phases and bound the
-- fixed parameter tape between their linear scans.
theorem fee_le (x : Input) : fee x ≤ 400*(x.2.2.1+1)*(Guard.work (x.1,0,zero,zero)+1) := by
  unfold fee PrefixWords.work FinishWords.work MomentWords.sumWork MomentWords.work EnergyWords.sumWork EnergyWords.work
    ParameterWords.work Registers.Fixed.charge ParameterWords.cap ThresholdWords.work RegisterBatch.buildWork
  rw [show (FinishWords.parameterPrepare (x,1,zero,zero,zero,zero)).1.1 = x.1 from rfl]
  dsimp only
  ring_nf
  omega

-- Sketch: The source coding charge is linear in the two
-- full local coordinate tables and the active list. The
-- scalar circuit work is linear in the active count and
-- the guard's public bit-size allowance.
theorem source_total (d p : Fin n → ℚ) (active : List (Fin n)) (W : Nat) :
    MachineKit.Control.total fee (MomentWords.source (2^W) d p active) ≤ 40000*(n+active.length+1)*(W+1) := by
  rw [MachineKit.Control.total,source_length]
  have h := fee_le (MomentWords.source (2^W) d p active)
  change fee (MomentWords.source (2^W) d p active) ≤ 400*(active.length+1)*(Guard.work (2^W,0,zero,zero)+1) at h
  unfold Guard.work Guard.cap at h
  simp only [Nat.one_le_pow _ _ (by decide : 0 < 2),max_eq_right,Nat.log2_two_pow] at h
  have hf : 400*(active.length+1)*(24*(W+1)+71+1) ≤ 38400*(active.length+1)*(W+1) := by
    ring_nf
    omega
  have hb := h.trans hf
  ring_nf at ⊢ hb
  omega

abbrev Program (PC : Type) [Fintype PC] :=
  TDAlgorithm Finite.RationalService.Instruction PC Input Output

-- Sketch: Fix the physical compiled selector once. Its exact
-- output cursors agree with the represented rational method,
-- and the common-grid bound makes the guarded path succeed.
-- The word-size and time bounds include serialization.
theorem select_word_service :
    ∃ (C₀ : Nat) (PC : Type) (_ : Fintype PC) (prog : Program PC) (scale : Nat),
      (∀ x, prog.wordBits x ≤ scale * TDMachine.logInputSize x) ∧
      ∀ {n D F M N R k : Nat} (d p : Fin n → ℚ) (active : List (Fin n)),
        (∀ v, GridBound D M (d v)) → (∀ v, GridBound F N (p v)) →
        0 < D → 0 < F → D ≤ 2^k → F ≤ 2^k → M ≤ 2^k → N ≤ 2^k →
        active.length ≤ R → R ≤ 2^k → n ≤ 2^k →
        let x := MomentWords.source (2^(selectorBits k)) d p active
        ∃ cut y t, evalRat (select d p active) = some cut ∧
          Outputs prog (tdWordRAM MachineKit.Portable.wordArithmetic) x y ∧
          y.1 = x ∧ y.2.1 = 1 ∧ selected y.2.2.1 = cut.left.map Fin.val ∧ selected y.2.2.2 = cut.right.map Fin.val ∧
          prog.wordSize x ≤ prog.width+scale*(selectorBits k+5) ∧
          HaltsWithin prog (tdWordRAM MachineKit.Portable.wordArithmetic) x t ∧
          t ≤ C₀*(40000*(n+active.length+1)*(selectorBits k+1)) := by
  obtain ⟨C₀,PC,inst,width,program,scale,hs,ht⟩ := compiled
  let prog : Program PC := ⟨width, program, fun x => scale * TDMachine.logInputSize x⟩
  refine ⟨C₀,PC,inst,prog,scale,fun _ => le_rfl,?_⟩
  intro n D F M N R k d p active hd hp hD hF hDb hFb hMb hNb hlen hRb hn x
  have hfit := fits_grid d p active hd hp hD hF hDb hFb hMb hNb hlen hRb
  have hm := source_metric d p active hn (hlen.trans hRb)
    (fun v => ((hd v).width hD hDb hMb).mono (by omega))
    (fun v => ((hp v).width hF hFb hNb).mono (by omega))
  have he := output_exact (2^(selectorBits k)) d p active hfit
  obtain ⟨y,hy,heq⟩ := hs x
  subst y
  refine ⟨chosen d p active,output x,C₀*MachineKit.Control.total fee x,select_eval d p active,hy,he.1,he.2.1,he.2.2.1,he.2.2.2,?_,ht x,?_⟩
  · exact WordMetric.wordSize_le prog (fun _ => le_rfl) x hm
  · exact Nat.mul_le_mul_left _ (source_total d p active _)

end BlockFlow.Impl.CMGSelector.SelectWords
