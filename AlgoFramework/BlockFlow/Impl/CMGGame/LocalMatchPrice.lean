import BlockFlow.Impl.CMGPrep.MatchingWordsWork
import Engine.WordMetricPairs

/-! Physical matching work: the shortcut pipeline has its proved
harmonic bound, and the final canonical record traversal visits
at most the allocated number of handles. A fixed-depth compiled
front has polynomial metric growth, hence logarithmic word fees. -/

namespace BlockFlow.Impl.CMGPrep.MatchingWords
open Engine Engine.Library Engine.RationalWords Formalgo.Lib.IR
open MachineKit.Control

-- Sketch: The occupied record count lies within the fixed sparse
-- arena sized by the initial arcs and harmonic pairing allowance.
theorem count_sparse (x : Input) (b : Nat)
    (hb : Nat.clog 2 (ShortcutPipeline.n (dim x))≤b) :
    (front x).1.2.1≤20*(b+1)*ShortcutPipeline.span (dim x) := by
  let p := (pipelineInput (rawStage (scaleStage x))).1
  have hs := ShortcutPipeline.reverseOutput_shape p
  have hc := hs.1.trans hs.2
  change (front x).1.2.1≤ShortcutPipeline.capacity p at hc
  have h : ShortcutPipeline.capacity p≤20*(b+1)*ShortcutPipeline.span (dim x) := by
    unfold ShortcutPipeline.capacity ShortcutPipeline.initialPrepare ShortcutPipeline.dimensionsResult
      ShortcutControlWords.dimensions ShortcutControlWords.pairBound ShortcutPipeline.dimensionsInput
      ShortcutInitWords.capacity ShortcutInitWords.count ShortcutInitWords.pairBudget ShortcutInitWords.n ShortcutInitWords.m
    change ShortcutPipeline.m (dim x)+2*ShortcutPipeline.n (dim x)+
      2*(2*(ShortcutPipeline.m (dim x)+2*ShortcutPipeline.n (dim x))*(Nat.clog 2 (ShortcutPipeline.n (dim x))+1))≤_
    let n := ShortcutPipeline.n (dim x)
    let m := ShortcutPipeline.m (dim x)
    have hb' : Nat.clog 2 n≤b := hb
    have hm := Nat.mul_le_mul_left (2*(m+2*n)) (Nat.add_le_add_right hb' 1)
    change m+2*n+2*(2*(m+2*n)*(Nat.clog 2 n+1))≤20*(b+1)*(n+m+1)
    calc
      _ ≤ m+2*n+2*(2*(m+2*n)*(b+1)) := by omega
      _ ≤ _ := by nlinarith [Nat.zero_le (b*n),Nat.zero_le (b*m)]
  exact hc.trans h

-- Sketch: The verified fixed front's polynomial metric growth
-- yields a linear bound in the logarithm of the actual input size.
theorem front_bits : ∃ C d : Nat, ∀ (x : Input) (b : Nat), inputMetric x≤2^b →
    (inputMetric (front x).1).log2≤C+d*(b+2) := by
  obtain ⟨A,d,hA⟩ := front_metric
  refine ⟨Nat.clog 2 A,d,?_⟩
  intro x b hx
  have h2 : inputMetric x+2≤2^(b+2) := by
    rw [pow_add]
    have h1 : 1≤2^b := Nat.one_le_two_pow
    omega
  have hprod : inputMetric (front x).1≤2^(Nat.clog 2 A+d*(b+2)) := calc
    _ ≤ inputMetric (front x) := WordMetric.metric_fst_le _ _
    _ ≤ A*(inputMetric x+2)^d := hA x
    _ ≤ 2^(Nat.clog 2 A)*(2^(b+2))^d := Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.pow_le_pow_left h2 _)
    _ = _ := by rw [← pow_mul,← pow_add,Nat.mul_comm d]
  rw [Nat.log2_eq_log_two]
  exact WordMetric.log_le hprod

-- Sketch: The public matching controller is sparse. The conversion
-- cost is a product of the occupied count bound and a linear bit
-- allowance, with a separate fixed two-instruction scale cost.
theorem price_sparse : ∃ C d : Nat, ∀ (x : Input) (b : Nat),
    inputMetric x≤2^b → ShortcutPipeline.logSpan (dim x)≤b+1 →
    Nat.clog 2 (ShortcutPipeline.n (dim x))≤b →
    work x≤(10000*(b+1)^2+20*(b+1)*(36*(C+d*(b+2)+1)+80)+500*(b+1))*ShortcutPipeline.span (dim x) := by
  obtain ⟨C,d,hbits⟩ := front_bits
  refine ⟨C,d,?_⟩
  intro x b hx hlog hn
  have hc := count_sparse x b hn
  have hm := hbits x b hx
  have hprice := Nat.mul_le_mul hc (show 36*((inputMetric (front x).1).log2+1)+80≤36*(C+d*(b+2)+1)+80 by omega)
  have hrec : ShortcutRecordsWord.work (front x).1≤20*(b+1)*(36*(C+d*(b+2)+1)+80)*ShortcutPipeline.span (dim x)+12 := by
    unfold ShortcutRecordsWord.work
    calc
      _ ≤ 20*(b+1)*ShortcutPipeline.span (dim x)*(36*(C+d*(b+2)+1)+80)+12 := Nat.add_le_add_right hprice 12
      _ = _ := by ring
  have hraw : x.1.1≤2^b := by
    have hf := WordMetric.fits_metric x
    exact ((WordMetric.nat_iff _ _).mp ((WordMetric.prod_iff _ _ _).mp ((WordMetric.prod_iff _ _ _).mp hf).1).1).trans hx
  have hC : Guard.cap x.1.1≤2^b := max_le Nat.one_le_two_pow hraw
  have hL : (Guard.cap x.1.1).log2≤b := by rw [Nat.log2_eq_log_two]; exact (Nat.log_mono_right hC).trans_eq (Nat.log_pow (by decide) b)
  have hscale : RawScaleWord.work x.1≤400*(b+1) := by
    unfold RawScaleWord.work Registers.Fixed.charge
    change 3*2+4+(3*5+4)+1+2*(24*((Guard.cap x.1.1).log2+1)+71+4)+3≤_
    omega
  have hpipe := (ShortcutPipeline.publicWork_log (dim x)).trans
    (Nat.mul_le_mul_left (10000*ShortcutPipeline.span (dim x)) (Nat.pow_le_pow_left hlog 2))
  have he : work x=frontWork x+ShortcutRecordsWord.work (front x).1+1 := by
    unfold work frontWork front
    rw [ShortcutPipeline.work_public]
    have h : ShortcutPipeline.publicWork (pipelineInput (rawStage (scaleStage x))).1=ShortcutPipeline.publicWork (dim x) := rfl
    rw [h]
    change RawScaleWord.work x.1+(5*ShortcutPipeline.m (dim x)+ShortcutPipeline.n (dim x)+13)+_+_+3 = _
    omega
  rw [he]
  unfold frontWork
  let z := ShortcutPipeline.span (dim x)
  have hz : 1≤z := by unfold z ShortcutPipeline.span; omega
  have hm : ShortcutPipeline.m (dim x)≤z := by unfold z ShortcutPipeline.span; omega
  have hn' : ShortcutPipeline.n (dim x)≤z := by unfold z ShortcutPipeline.span; omega
  have hscale' : RawScaleWord.work x.1≤400*(b+1)*z := hscale.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hp : 10000*z*(b+1)^2=10000*(b+1)^2*z := by ring
  rw [hp] at hpipe
  have hconst : 5*ShortcutPipeline.m (dim x)+ShortcutPipeline.n (dim x)+13+2+12+1≤100*(b+1)*z := by
    calc
      _ ≤ 6*z+28 := by omega
      _ ≤ 100*z := by omega
      _ ≤ _ := by exact Nat.mul_le_mul_right _ (by omega)
  change _≤ (10000*(b+1)^2+20*(b+1)*(36*(C+d*(b+2)+1)+80)+500*(b+1))*z
  rw [Nat.add_mul,Nat.add_mul,show 500*(b+1)*z=400*(b+1)*z+100*(b+1)*z by ring]
  dsimp only [z] at hscale' hconst hpipe ⊢
  have hpipe' : ShortcutPipeline.publicWork (dim x)≤10000*(b+1)^2*ShortcutPipeline.span (dim x) := by
    calc
      _ ≤ _ := (ShortcutPipeline.publicWork_log _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog 2))
      _ = _ := by ring
  omega

end BlockFlow.Impl.CMGPrep.MatchingWords
