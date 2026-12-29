import BlockFlow.Ipm.Nonlinear.Words.Runtime.LocalPackedEmit
import BlockFlow.Ipm.Nonlinear.Words.Runtime.IncidentVolume

/-! # Fund the actual local emit kernel on represented data
The correction receives normalized ordinary-grid prices and exact
squared-grid signed increments and old rate. Their bit allowances
follow from the represented live norm, the approximate response
magnitude, the original column mass bound and the total rate cap. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.LocalEmitWords.Packed
open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.FixedGrid.Price
open BlockFlow.Rbcd SaddleSystem BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Ipm.Nonlinear.Refine BlockFlow.Rbcd.Budget BlockFlow.Ipm.Saddle
open BlockFlow.Spec BlockFlow.Ipm.Driver BlockFlow.Impl.Finite BlockFlow.Gen Finset

variable {S : SaddleSystem} {D K : ℕ} {t : Trial S D K}

/-- Public bit allowances for the exact operands used by BatchWords. -/
noncomputable def levelBits (t : Trial S D K) : ℕ := (⌈priceBound t.U+1⌉₊ : ℕ).log2
noncomputable def deltaBits (t : Trial S D K) (n : ℕ) : ℕ :=
  scaleBits ((n:ℝ)^2*(2*priceBound t.U))
noncomputable def rateBits (t : Trial S D K) (n : ℕ) : ℕ :=
  scaleBits ((n:ℝ)^2*rate t.U (t.s*t.k))
noncomputable def capBits (t : Trial S D K) : ℕ :=
  scaleBits (2*(1+priceBound t.U))
noncomputable def batchUnit (t : Trial S D K) (n : ℕ) : ℕ :=
  4*(levelBits t+deltaBits t n+rateBits t n)+2*(capBits t+1)+49

-- Sketch: the live one-norm controls each original coordinate,
-- and the approximate response lies in the trial's certified box.
theorem live_bounds (t : Trial S D K) (z : Mutable) (n : ℕ)
    (i : Fin S.q) (slot : Fin S.N → ℕ) (ans : List Parts)
    (hd : S.Dom (observe S n z).1)
    (hl : (∑ c, |(observe S n z).1 c|)+∑ j, |(observe S n z).2 j|<cutoff t.U)
    (hresp : (fun c=>value n (Members.updated S i slot z ans c))=
      t.approx (observe S n z).1 (observe S n z).2 i) :
    (∀ c, |(observe S n z).1 c|≤priceBound t.U) ∧
    (∀ j, |(observe S n z).2 j|≤priceBound t.U) ∧
    (∀ c, |value n (Members.updated S i slot z ans c)|≤priceBound t.U) := by
  have har : ∑ c, |(observe S n z).1 c|≤priceBound t.U := by
    linarith [t.region.cover,show 0≤∑ j, |(observe S n z).2 j| from sum_nonneg fun _ _=>abs_nonneg _]
  have hav : ∑ j, |(observe S n z).2 j|≤priceBound t.U := by
    linarith [t.region.cover,show 0≤∑ c, |(observe S n z).1 c| from sum_nonneg fun _ _=>abs_nonneg _]
  refine ⟨fun c => (single_le_sum (fun _ _=>abs_nonneg _) (mem_univ c)).trans har,
    fun j => (single_le_sum (fun _ _=>abs_nonneg _) (mem_univ j)).trans hav,?_⟩
  intro c
  change |(fun c=>value n (Members.updated S i slot z ans c)) c|≤_
  rw [hresp]
  exact (t.region.bounds _ _ hd hl i c).2.1

-- Sketch: the forward routine uses the quotient of the normalized
-- price magnitude plus the scale by the scale, so decoded live
-- magnitude suffices even for arbitrary noncanonical words.
theorem level_bound (t : Trial S D K) {n : ℕ} (hn : 0<n) (v : Parts)
    (hv : |value n v|≤priceBound t.U) :
    Dyadic.level n (absNumerator v)≤levelBits t := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hnum := (div_le_iff₀ hnR).mp (show (absNumerator v:ℝ)/(n:ℝ)≤priceBound t.U by
    rw [absNumerator_value]; exact hv)
  let W := ⌈priceBound t.U+1⌉₊
  have hceil : priceBound t.U+1≤(W:ℝ) := Nat.le_ceil _
  have h := mul_le_mul_of_nonneg_right hceil hnR.le
  have hnW : absNumerator v+n≤W*n := by
    have hh : (absNumerator v:ℝ)+(n:ℝ)≤(W:ℝ)*(n:ℝ) := by
      nlinarith only [h,hnum]
    exact_mod_cast hh
  unfold levelBits Dyadic.level Library.ratioLength
  rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
  exact Nat.log_mono_right (Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hnW))

-- Sketch: static signed truncation cannot increase the absolute
-- column mass. The signed increment in any member is bounded by
-- twice the live/response coordinate cap, so the whole column's
-- aggregate change has the same bound, with no dense factor.
theorem gridDelta_abs_le (S : SaddleSystem) {n : ℕ} (hn : 0<n)
    {r w : Fin S.N → ℝ} {Y : ℝ} (hY : 0≤Y)
    (hr : ∀ c, |r c|≤Y) (hw : ∀ c, |w c|≤Y)
    (i : Fin S.q) (j : Fin S.p) :
    |gridDelta S n r w i j|≤2*Y := by
  unfold gridDelta
  calc
    _ ≤ ∑ c with S.blk c=i, |value n (truncateReal n (S.M c j))*(w c-r c)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ c with S.blk c=i, |S.M c j| * (2*Y) := by
      apply sum_le_sum
      intro c _
      rw [abs_mul]
      exact mul_le_mul (truncateReal_bound hn (S.M c j)).1
        ((abs_sub _ _).trans (by linarith [hr c,hw c])) (abs_nonneg _) (abs_nonneg _)
    _ = (∑ c with S.blk c=i, |S.M c j|)*(2*Y) := by rw [sum_mul]
    _ ≤ (∑ c, |S.M c j|)*(2*Y) :=
      mul_le_mul_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>abs_nonneg _))
        (by positivity)
    _ ≤ 1*(2*Y) := mul_le_mul_of_nonneg_right (S.col_sum j) (by positivity)
    _ = _ := one_mul _

theorem delta_bound (t : Trial S D K) {n : ℕ} (hn : 0<n)
    (d : Parts) (hd : |Residual.squaredValue n d|≤2*priceBound t.U) :
    absNumerator d≤2^(deltaBits t n) := by
  rw [Residual.numerator_le_iff hn]
  apply hd.trans
  apply (le_div_iff₀ (by positivity : (0:ℝ)<(n:ℝ)^2)).mpr
  simpa [deltaBits,dyadicScale,mul_comm] using le_dyadicScale ((n:ℝ)^2*(2*priceBound t.U))

-- Sketch: every selected block rate is one nonnegative term of the
-- total rate. The original row mass and block dimensions supply
-- the generic live total-rate bound; rounding can only decrease it.
theorem blockRate_le (t : Trial S D K)
    (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (i : Fin S.q)
    (hl : (∑ c, |r c|)+∑ j, |v j|<cutoff t.U) :
    S.blockRate r v i≤rate t.U (t.s*t.k) := by
  have hr : ∑ c, |r c|≤cutoff t.U :=
    (le_add_of_nonneg_right (by positivity)).trans hl.le
  have hv : ∑ j, |v j|≤cutoff t.U :=
    (le_add_of_nonneg_left (by positivity)).trans hl.le
  have hs0 : 0≤t.s := zero_le_one.trans t.hs
  have hk0 : 0≤t.k := zero_le_one.trans t.hk
  calc
    _ ≤ ∑ l,S.blockRate r v l := single_le_sum (fun l _=>blockRate_nonneg_gen S r v l) (mem_univ i)
    _ ≤ S.totalRate r v := le_add_of_nonneg_left (sum_nonneg (fun j _=>priceRate_nonneg_gen S r v j))
    _ ≤ _ := (S.totalRate_le t.rows hs0 t.dim r v).trans ?_
  have h := t.initial.rate_bound (mul_nonneg hs0 hk0)
  simp only [mul_one] at h
  exact le_trans (by gcongr) h

-- Sketch: the actual old base and compact item masses represent
-- exactly the rounded block rate. This bounds the shared numerator
-- formed by PatchBatch.rate, and therefore also its old base term.
theorem actual_rate_bound (t : Trial S D K) {n : ℕ} (hn : 0<n)
    (z : Mutable) (i : Fin S.q) (slot : Fin S.N → ℕ) (ans : List Parts)
    (hl : (∑ c, |(observe S n z).1 c|)+∑ j, |(observe S n z).2 j|<cutoff t.U) :
    let x : PatchBatch.Input := (n,(PriceTable.ofGrid t n).1,
      Members.base n (Members.current z) (Members.table S n i slot),
      Incident.items n z ans (Incident.columns S n i slot))
    (PatchBatch.rateFrame x).2≤2^(rateBits t n) ∧ x.2.2.1≤2^(rateBits t n) := by
  intro x
  let a := SamplingMagnitudes.ofGrid S n hn
  let r := (observe S n z).1
  let v := (observe S n z).2
  let oldBase := Members.base n (Members.current z) (Members.table S n i slot)
  let js := Incident.support S i
  let item := fun j=>Incident.item n z ans (Incident.column S n i slot j)
  have hb : leafValue n oldBase = 200*(a.system.bCoef r i+
      ∑ c with a.system.blk c=i, |a.system.F 0 c|) := by
    unfold oldBase Members.base Members.table
    rw [List.map_map]
    exact BlockMass.block_value (S:=a.system) n hn i (Setup.members S i)
      (Members.member_nodup S i) (Members.member_mem S i) (readState S z).1 (Setup.offset S n)
      r (fun _ _=>rfl) (fun c _=>Members.offset_grid S hn c)
  have he (j : Fin S.p) := Incident.item_spec S hn z i slot ans
    (fun c=>Storage.read ans (slot c)) (fun _ _=>rfl) j
  have hrate := PatchBatch.rate_value a hn r v oldBase hb js
    (Incident.support_nodup S i) (fun j hj=>(Incident.support_mem S i j).mpr hj)
    item (fun j _=>congrArg (value n) (he j).2.1) (fun j _=>(he j).2.2.1)
  have hR : (PatchBatch.rateFrame x).2≤2^(rateBits t n) := by
    have h : ((PatchBatch.rate n oldBase (js.map item):ℕ):ℝ)/(n:ℝ)^2≤rate t.U (t.s*t.k) :=
      hrate.le.trans ((a.blockRate_le r v i).trans (blockRate_le t r v i hl))
    have h' := (div_le_iff₀ (by positivity : (0:ℝ)<(n:ℝ)^2)).mp h
    have hb : ((PatchBatch.rate n oldBase (js.map item):ℕ):ℝ)≤(2:ℝ)^rateBits t n :=
      h'.trans (by
        simpa [rateBits,dyadicScale,mul_comm] using le_dyadicScale ((n:ℝ)^2*rate t.U (t.s*t.k)))
    have hnat : PatchBatch.rate n oldBase (js.map item)≤2^(rateBits t n) := by exact_mod_cast hb
    change PatchBatch.rate n oldBase (Incident.items n z ans (Incident.columns S n i slot))≤_
    rw [Incident.items_columns]
    exact hnat
  refine ⟨hR,?_⟩
  exact (Nat.le_add_right _ _).trans hR

-- Sketch: the compact gather agrees with represented column items.
-- Each old price and signed change has the bounded exact normalized
-- magnitude from the live state and response, while the batch shares
-- one funded old-rate numerator and one public inverse cap.
theorem batch_work_bound_of_base (t : Trial S D K) {n : ℕ} (hn : 0<n)
    (z : Mutable) (i : Fin S.q) (slot : Fin S.N → ℕ) (ans : List Parts)
    (hl : (∑ c, |(observe S n z).1 c|)+∑ j, |(observe S n z).2 j|<cutoff t.U)
    (hw : ∀ c, |value n (Members.updated S i slot z ans c)|≤priceBound t.U)
    (base : ℕ) (hbase : base ≤ Members.base n (Members.current z) (Members.table S n i slot)) :
    PatchBatch.work (n,(PriceTable.ofGrid t n).1,base,
      Incident.items n z ans (Incident.columns S n i slot))≤t.Lc*batchUnit t n+9 := by
  let x : PatchBatch.Input := (n,(PriceTable.ofGrid t n).1,
    base,Incident.items n z ans (Incident.columns S n i slot))
  let w := Members.updated S i slot z ans
  have hb : (∀ c, |(observe S n z).1 c|≤priceBound t.U) ∧
      (∀ j, |(observe S n z).2 j|≤priceBound t.U) ∧
      (∀ c, |value n (Members.updated S i slot z ans c)|≤priceBound t.U) := by
    have har : ∑ c, |(observe S n z).1 c|≤priceBound t.U := by
      linarith [t.region.cover,show 0≤∑ j, |(observe S n z).2 j| from sum_nonneg fun _ _=>abs_nonneg _]
    have hav : ∑ j, |(observe S n z).2 j|≤priceBound t.U := by
      linarith [t.region.cover,show 0≤∑ c, |(observe S n z).1 c| from sum_nonneg fun _ _=>abs_nonneg _]
    exact ⟨fun c => (single_le_sum (fun _ _=>abs_nonneg _) (mem_univ c)).trans har,
      fun j => (single_le_sum (fun _ _=>abs_nonneg _) (mem_univ j)).trans hav,hw⟩
  have hY : 0≤priceBound t.U := zero_le_one.trans (Correction.lower t)
  have hcap : x.2.1≤2^(capBits t) :=
    Nat.le_pow_clog (by decide : 1<2) _
  have hR : (PatchBatch.rateFrame x).2≤2^(rateBits t n) := by
    refine le_trans ?_ (actual_rate_bound t hn z i slot ans hl).1
    exact Nat.add_le_add_right hbase _
  have harg (u : PatchBatch.Item) (hu : u∈x.2.2.2) :
    Dyadic.level x.1 (absNumerator u.2.2.2)≤levelBits t ∧ absNumerator u.2.2.1≤2^(deltaBits t n) := by
    change u∈Incident.items n z ans (Incident.columns S n i slot) at hu
    rw [Incident.items_columns] at hu
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hu
    have he := Incident.item_spec S hn z i slot ans w
      (fun c hc=>congrArg (value n) (Members.updated_on i slot z ans c hc).symm) j
    refine ⟨?_,?_⟩
    · rw [he.2.1]
      exact level_bound t hn _ (hb.2.1 j)
    · apply delta_bound t hn
      have he' : Residual.squaredValue n (Incident.item n z ans (Incident.column S n i slot j)).2.2.1=
          gridDelta S n (observe S n z).1 (fun c=>value n (w c)) i j := by
        simpa [Residual.squaredValue,value,pow_two] using he.2.2.2
      rw [he']
      exact gridDelta_abs_le S hn hY hb.1 hb.2.2 i j
  have hcount : PatchBatch.count x≤t.Lc := by
    change (Incident.items n z ans (Incident.columns S n i slot)).length≤_
    simp only [Incident.items,List.length_map]
    exact Incident.columns_count t n i slot
  have bw := PatchBatch.work_bits x (levelBits t) (deltaBits t n) (rateBits t n) (capBits t)
    hR hcap harg
  exact bw.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hcount) _)

theorem batch_work_bound (t : Trial S D K) {n : ℕ} (hn : 0<n)
    (z : Mutable) (i : Fin S.q) (slot : Fin S.N → ℕ) (ans : List Parts)
    (hd : S.Dom (observe S n z).1)
    (hl : (∑ c, |(observe S n z).1 c|)+∑ j, |(observe S n z).2 j|<cutoff t.U)
    (hresp : (fun c=>value n (Members.updated S i slot z ans c))=
      t.approx (observe S n z).1 (observe S n z).2 i) :
    PatchBatch.work (n,(PriceTable.ofGrid t n).1,Members.base n (Members.current z) (Members.table S n i slot),
      Incident.items n z ans (Incident.columns S n i slot))≤t.Lc*batchUnit t n+9 :=
  batch_work_bound_of_base t hn z i slot ans hl (live_bounds t z n i slot ans hd hl hresp).2.2
    _ le_rfl

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}

-- Sketch: the concrete call's row-support and block-width bounds
-- pay exactly the scanned original incidence volume, the number of
-- affected columns and the member output traversal. Add the funded
-- scalar-correction work and the constant frame charges.
theorem work_ofCall_bound (c : Call d q overlap) (k : ℕ) (hk : BlockWidth I k)
    (resp : Response c.saddle) (ha : CallApprox c k resp)
    {n : ℕ} (hn : 0<n) (i : Fin c.saddle.q) (slot : Fin c.saddle.N → ℕ)
    (z : Mutable) (ans : List Parts)
    (hd : c.saddle.Dom (observe c.saddle n z).1)
    (hl : (∑ u, |(observe c.saddle n z).1 u|)+∑ j, |(observe c.saddle n z).2 j|<
      cutoff (ofCall c k hk resp ha).U)
    (hresp : (fun u=>value n (Members.updated c.saddle i slot z ans u))=
      (ofCall c k hk resp ha).approx (observe c.saddle n z).1 (observe c.saddle n z).2 i) :
    let t := ofCall c k hk resp ha
    work (PriceTable.ofGrid t n,n,z,ans,Members.table c.saddle n i slot,
      IncidentWords.tableOf (Incident.columns c.saddle n i slot))≤
      t.Lc*(batchUnit t n+18)+5*k+35 := by
  intro t
  have hv := IncidentWords.volume_ofCall_le c k hk resp ha n i slot z ans
  rw [IncidentWords.volume_of] at hv
  have hc := Incident.columns_count t n i slot
  have hm : (Members.table c.saddle n i slot).length≤k := by
    rw [Members.table_length]
    exact system_blockDim_with (eC := Ipm.Saddle.coordNum I) (eP := Ipm.Saddle.cutNum I c.cuts.length)
      (eB := Ipm.Saddle.blockNum I) c.s.y c.s.st c.hyp c.active.ipm.1.tau_pos.le hk i
  have hb := batch_work_bound t hn z i slot ans hd hl hresp
  rw [work_of]
  change ((Incident.columns c.saddle n i slot).map (fun c=>c.2.2.length)).sum≤t.Lc at hv
  rw [Nat.mul_add]
  omega

end BlockFlow.Ipm.Nonlinear.Words.Runtime.LocalEmitWords.Packed
