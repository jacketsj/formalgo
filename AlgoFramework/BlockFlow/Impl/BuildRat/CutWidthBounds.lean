import BlockFlow.Impl.BuildRat.ResidualCaps
import BlockFlow.Spec.RationalChecked

/-! Width invariant for the accumulators of the first cut scan. Each
request increases the magnitude budget by at most one source-term cap.
The width accumulator shares the primal denominator and the residual
numerator shares the primal-demand product denominator. -/

namespace BlockFlow.Impl.BuildRat.CutWidth
open Engine BlockFlow.Gen BlockFlow.Spec

abbrev Totals := ℚ × ℚ × Bool

def traceWidth (w v : Nat) : Nat := 16*(w+v+1)
def Magnitude (W b : Nat) := b * residualMagnitude W

structure Bound (P D W b : Nat) (s : Totals) : Prop where
  width_den : Denom P s.1
  num_den : Denom (P*D) s.2.1
  width_mag : |s.1| ≤ (Magnitude W b : Nat)
  num_mag : |s.2.1| ≤ (Magnitude W b : Nat)

structure Grids (P D W : Nat) : Prop where
  primal_pos : 0 < P
  demand_pos : 0 < D
  primal_le : P ≤ 2^W
  demand_le : D ≤ 2^W

theorem Grids.of_source {n m J L K P D W : Nat} {x : IpmIn ℚ n m J L K}
    (h : SourceWidth x P D W) : Grids P D W :=
  ⟨h.grid_pos,h.demand_pos,h.grid_le,h.demand_le⟩

theorem Bound.mono {P D W b c : Nat} {s : Totals} (h : Bound P D W b s) (hle : b ≤ c) :
    Bound P D W c s := by
  have hm : (Magnitude W b : ℚ) ≤ (Magnitude W c : ℚ) := by
    exact_mod_cast (Nat.mul_le_mul_right (residualMagnitude W) hle)
  exact ⟨h.width_den,h.num_den,h.width_mag.trans hm,h.num_mag.trans hm⟩

private theorem add_mag {a t : ℚ} {W b : Nat} (ha : |a| ≤ (Magnitude W b : Nat))
    (ht : |t| ≤ (residualMagnitude W : Nat)) : |a+t| ≤ (Magnitude W (b+1) : Nat) := by
  calc
    |a+t| ≤ |a|+|t| := abs_add_le _ _
    _ ≤ (Magnitude W b : ℚ) + residualMagnitude W := add_le_add ha ht
    _ = _ := by simp [Magnitude,Nat.add_mul]

private theorem sub_mag {a t : ℚ} {W b : Nat} (ha : |a| ≤ (Magnitude W b : Nat))
    (ht : |t| ≤ (residualMagnitude W : Nat)) : |a-t| ≤ (Magnitude W (b+1) : Nat) := by
  rw [sub_eq_add_neg]
  exact add_mag ha (by simpa using ht)

theorem Bound.bumpWidth {P D W b : Nat} {s : Totals} {r : ℚ} (h : Bound P D W b s)
    (hd : Denom P r) (hm : |r| ≤ (residualMagnitude W : Nat)) :
    Bound P D W (b+1) (s.1+r,s.2.1,true) :=
  ⟨h.width_den.add hd,h.num_den,add_mag h.width_mag hm,(h.mono (by omega)).num_mag⟩

theorem Bound.bumpNum {P D W b : Nat} {s : Totals} {r : ℚ} (h : Bound P D W b s)
    (hd : Denom (P*D) r) (hm : |r| ≤ (residualMagnitude W : Nat)) :
    Bound P D W (b+1) (s.1,s.2.1+r,s.2.2) :=
  ⟨h.width_den,h.num_den.add hd,(h.mono (by omega)).width_mag,add_mag h.num_mag hm⟩

theorem Bound.subNum {P D W b : Nat} {s : Totals} {r : ℚ} (h : Bound P D W b s)
    (hd : Denom (P*D) r) (hm : |r| ≤ (residualMagnitude W : Nat)) :
    Bound P D W (b+1) (s.1,s.2.1-r,s.2.2) :=
  ⟨h.width_den,h.num_den.sub hd,(h.mono (by omega)).width_mag,sub_mag h.num_mag hm⟩

private theorem common_width {P D W V b : Nat} {r : ℚ} (g : Grids P D W)
    (hb : b ≤ 2^V) (hd : Denom (P*D) r) (hm : |r| ≤ (Magnitude W b : Nat)) :
    RatWidth (traceWidth W V) r := by
  have hD : P*D ≤ 2^(W+W) := by rw [Nat.pow_add]; exact Nat.mul_le_mul g.primal_le g.demand_le
  have hM : Magnitude W b ≤ 2^(V+(10*W+6)) := by
    unfold Magnitude residualMagnitude
    calc
      b * 2^(10*W+6) ≤ 2^V * 2^(10*W+6) := Nat.mul_le_mul hb le_rfl
      _ = 2^(V+(10*W+6)) := (Nat.pow_add 2 V (10*W+6)).symm
  exact (hd.width (Nat.mul_pos g.primal_pos g.demand_pos) hm hD hM).mono
    (by unfold traceWidth; omega)

theorem Bound.widthWidth {P D W V b : Nat} {s : Totals} (g : Grids P D W) (h : Bound P D W b s)
    (hb : b ≤ 2^V) : RatWidth (traceWidth W V) s.1 :=
  common_width g hb (h.width_den.mono (Nat.dvd_mul_right _ _)) h.width_mag

theorem Bound.numWidth {P D W V b : Nat} {s : Totals} (g : Grids P D W) (h : Bound P D W b s)
    (hb : b ≤ 2^V) : RatWidth (traceWidth W V) s.2.1 := common_width g hb h.num_den h.num_mag

theorem termWidth {P D W V : Nat} {r : ℚ} (g : Grids P D W)
    (hd : Denom (P*D) r) (hm : |r| ≤ (residualMagnitude W : Nat)) :
    RatWidth (traceWidth W V) r := common_width g (Nat.pow_pos (by decide) (n := V)) hd
      (by simpa [Magnitude] using hm)

theorem checkedNumAdd {P D W V b : Nat} {s : Totals} {r : ℚ} (g : Grids P D W)
    (h : Bound P D W b s) (hb : b+1 ≤ 2^V) (hd : Denom (P*D) r)
    (hm : |r| ≤ (residualMagnitude W : Nat)) :
    RatChecked (traceWidth W V) (l3a_add s.2.1 r) (fun n => Bound P D W (b+1) (s.1,n,s.2.2)) :=
  RatChecked.ask ⟨h.numWidth g (by omega),termWidth g hd hm⟩ rfl (h.bumpNum hd hm)

theorem checkedNumSub {P D W V b : Nat} {s : Totals} {r : ℚ} (g : Grids P D W)
    (h : Bound P D W b s) (hb : b+1 ≤ 2^V) (hd : Denom (P*D) r)
    (hm : |r| ≤ (residualMagnitude W : Nat)) :
    RatChecked (traceWidth W V) (l3a_sub s.2.1 r) (fun n => Bound P D W (b+1) (s.1,n,s.2.2)) :=
  RatChecked.ask ⟨h.numWidth g (by omega),termWidth g hd hm⟩ rfl (h.subNum hd hm)

theorem checkedWidthAdd {P D W V b : Nat} {s : Totals} {r : ℚ} (g : Grids P D W)
    (h : Bound P D W b s) (hb : b+1 ≤ 2^V) (hd : Denom P r)
    (hm : |r| ≤ (residualMagnitude W : Nat)) :
    RatChecked (traceWidth W V) (do let a ← l3a_add s.1 r; pure (a,true))
      (fun a => Bound P D W (b+1) (a.1,s.2.1,a.2)) := by
  have hstep := h.bumpWidth hd hm
  refine (RatChecked.ask (q := .add s.1 r)
    (post := fun a => Bound P D W (b+1) (a,s.2.1,true))
    ⟨h.widthWidth g (by omega),termWidth g (hd.mono (Nat.dvd_mul_right _ _)) hm⟩ rfl hstep).bind ?_
  intro a ha
  exact RatChecked.pure ha

theorem checkedCond {A : Type} {w : Nat} {m : Method (OpRet ℚ) A} {P : A → Prop}
    (b : Bool) (a : A) (h : RatChecked w m P) (ha : P a) : RatChecked w (l3a_cond b m a) P := by
  cases b
  · exact RatChecked.pure ha
  · exact h

end BlockFlow.Impl.BuildRat.CutWidth
