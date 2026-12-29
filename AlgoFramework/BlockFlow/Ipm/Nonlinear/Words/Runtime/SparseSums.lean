import BlockFlow.Ipm.Nonlinear.Words.Runtime.PatchBatch
import BlockFlow.Ipm.Nonlinear.Words.Runtime.BlockMass
import BlockFlow.Ipm.Nonlinear.Words.Sampler.Grid

/-! # Exact sparse integer reductions for a vector block -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.PatchBatch
open Engine.FixedGrid Engine.FixedGrid.Price Engine.FixedGrid.Storage
open BlockFlow.Rbcd SaddleSystem Finset

variable {S : SaddleSystem} {n : ℕ} {i : Fin S.q}

theorem rate_value (a : SamplingMagnitudes S) (hn : 0<n)
    (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (base : ℕ)
    (hb : leafValue n base = 200*(a.system.bCoef r i +
      ∑ c with a.system.blk c=i, |a.system.F 0 c|))
    (js : List (Fin S.p)) (hu : js.Nodup)
    (hc : ∀ j, S.mBlock i j≠0 → j∈js) (item : Fin S.p → Item)
    (hv : ∀ j∈js, value n (item j).2.2.2=v j)
    (hm : ∀ j∈js, ((item j).2.1:ℝ)/(n:ℝ)=a.system.mBlock i j) :
    leafValue n (rate n base (js.map item)) = a.system.blockRate r v i := by
  unfold rate leafValue
  rw [Nat.cast_add,add_div,List.map_map,← List.sum_toFinset _ hu,Nat.cast_sum,sum_div]
  unfold leafValue at hb
  rw [blockRate,mul_add,hb]
  congr 1
  rw [Finset.mul_sum]
  calc
    _ = ∑ j ∈ js.toFinset, 200*(a.system.mBlock i j*a.system.aCoef v j) := by
      apply sum_congr rfl
      intro j hj
      have h := List.mem_toFinset.mp hj
      change leafValue n (columnLeaf n (item j).2.2.2 (item j).2.1)=_
      rw [columnLeaf_value hn,hv j h,hm j h,aCoef]
      ring
    _ = _ := by
      apply sum_subset (subset_univ _)
      intro j _ hout
      have hz : S.mBlock i j=0 := by
        by_contra hne
        exact hout (List.mem_toFinset.mpr (hc j hne))
      have h0 : 0 ≤ a.system.mBlock i j := sum_nonneg fun _ _ => abs_nonneg _
      rw [le_antisymm ((a.mBlock_le i j).trans_eq hz) h0,zero_mul,mul_zero]

def coefficient (n : Nat) (xs : List Parts) : Nat :=
  (xs.map (fun u => n + magnitude (Engine.FixedGrid.normalize u))).sum

theorem coefficient_value (hn : 0<n) (cs : List (Fin S.N)) (hu : cs.Nodup)
    (hm : ∀ c, c∈cs ↔ S.blk c=i) (r : Fin S.N → Parts) :
    (coefficient n (cs.map r):ℝ)/(n:ℝ)=S.bCoef (fun c => value n (r c)) i := by
  have hs : cs.toFinset=univ.filter (fun c => S.blk c=i) := by ext c; simp [hm]
  unfold coefficient bCoef
  rw [List.map_map,← List.sum_toFinset _ hu,hs,Nat.cast_sum,sum_div]
  have h : ∀ c, ((n + magnitude (Engine.FixedGrid.normalize (r c)):ℕ):ℝ)/(n:ℝ)=1+|value n (r c)| := by
    intro c
    have hp : (0:ℝ)<n := by exact_mod_cast hn
    rw [Nat.cast_add,add_div,div_self hp.ne',magnitude_eq_abs _ (normalize_canonical _),
      raw_normalize,value,abs_div,abs_of_pos hp]
  simp only [Function.comp_apply,h,Finset.sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]

def change (n : Nat) (xs : List (Parts × Parts × Parts)) : Parts :=
  (Dot.totals n (xs.map (fun u => (u.1,(0,0),sub u.2.2 u.2.1)))).1

theorem change_value (hn : 0<n) (j : Fin S.p) (cs : List (Fin S.N)) (hu : cs.Nodup)
    (hm : ∀ c, c∈cs → S.blk c=i) (hc : ∀ c, S.blk c=i → S.M c j≠0 → c∈cs)
    (r w : Fin S.N → Parts) :
    raw (change n (cs.map (fun c => (truncateReal n (S.M c j),r c,w c))))/(n:ℝ)^2 =
      gridDelta S n (fun c => value n (r c)) (fun c => value n (w c)) i j := by
  rw [change,Dot.rawDot_real hn,mul_div_cancel_left₀ _ (by positivity : (n:ℝ)^2≠0)]
  simp only [List.map_map,Function.comp_def,value_sub]
  rw [← List.sum_toFinset _ hu,gridDelta]
  apply sum_subset
  · intro c hc'
    exact mem_filter.mpr ⟨mem_univ _,hm c (List.mem_toFinset.mp hc')⟩
  · intro c hmem hout
    have hz : S.M c j=0 := by
      by_contra hne
      exact hout (List.mem_toFinset.mpr (hc c (mem_filter.mp hmem).2 hne))
    have he := (truncateReal_bound hn (S.M c j)).1
    rw [hz,abs_zero] at he
    rw [hz,abs_nonpos_iff.mp he,zero_mul]


end BlockFlow.Ipm.Nonlinear.Words.Runtime.PatchBatch
