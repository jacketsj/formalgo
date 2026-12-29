import BlockFlow.Impl.Fair.PairWords.Caps
import BlockFlow.Impl.Fair.FinalizeWords.ScalarExact
import BlockFlow.Impl.Fair.TracePair

/-! Exact interpretation of the guarded runtime cap constructor.
The source formula uses the full public iteration count even if
the finite iteration halts early. Every constructed grid is then
a common multiple of the grids used on successful paths. -/
namespace BlockFlow.Impl.Fair.PairWords.Caps

open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Impl.Fair

def sourceInput (m E B W N k K : Nat) (ε : ℚ) : Input :=
  (m,encode ε,E,2^B,2^W,N,k,K)

def sourceD (E N k : Nat) := E*Grid.factor k^N
def sourceF (m E N k K : Nat) (ε : ℚ) :=
  sourceD E N k*(ε.den*24)*Grid.factor K^(Nat.clog 2 m)
def sourceMass (m B : Nat) := m*(2*2^B)

structure Adequate (m E B W N k K : Nat) (ε : ℚ) : Prop where
  outerGrid : 2*sourceD E N k ≤ 2^W
  correctionGrid : sourceF m E N k K ε ≤ 2^W
  outerBalance : gridWidth (2*sourceD E N k) (sourceMass m B) ≤ W
  correctionBalance : gridWidth (sourceF m E N k K ε) (sourceMass m B) ≤ W
  finalGrid : sourceF m E N k K ε*(Grid.shrink ε).den ≤ 2^W

variable {m₀ E₀ B W N₀ k₀ K₀ w : Nat} {e : ℚ}

theorem factor_eq (k : Nat) : factor k=Grid.factor k := rfl

theorem output_source (ha : Adequate m₀ E₀ B W N₀ k₀ K₀ e)
    (he : RatWidth w e) (hw : w+6 ≤ W) :
    output (sourceInput m₀ E₀ B W N₀ k₀ K₀ e) =
      ((k₀,2^W,2^(gridWidth (sourceD E₀ N₀ k₀*2) (sourceMass m₀ B)),
        sourceD E₀ N₀ k₀*2),
      (K₀,2^(gridWidth (sourceF m₀ E₀ N₀ k₀ K₀ e) (sourceMass m₀ B)),
        sourceF m₀ E₀ N₀ k₀ K₀ e,Nat.clog 2 m₀),
      sourceF m₀ E₀ N₀ k₀ K₀ e*(Grid.shrink e).den) := by
  let x := sourceInput m₀ E₀ B W N₀ k₀ K₀ e
  have hd : D x=sourceD E₀ N₀ k₀ := by
    change min (2^W) (E₀*min (2^W) (factor k₀^N₀))=_
    rw [CappedNatPower.clip_mul_right,factor_eq]
    apply min_eq_right
    have h := ha.outerGrid
    unfold sourceD at h
    omega
  have hd2 : D2 x=2*sourceD E₀ N₀ k₀ := by
    unfold D2
    rw [hd]
    exact min_eq_right ha.outerGrid
  have hf : F x=sourceF m₀ E₀ N₀ k₀ K₀ e := by
    unfold F
    rw [hd]
    change min (2^W) (sourceD E₀ N₀ k₀*(e.den*24)*
      min (2^W) (factor K₀^(Nat.clog 2 m₀)))=_
    rw [CappedNatPower.clip_mul_right,factor_eq]
    exact min_eq_right ha.correctionGrid
  have hb1 : outerBal x=2^(gridWidth (2*sourceD E₀ N₀ k₀) (sourceMass m₀ B)) := by
    unfold outerBal
    rw [hd2]
    apply cappedPower_of_le
    exact Nat.pow_le_pow_right (by decide) ha.outerBalance
  have hb2 : corrBal x=2^(gridWidth (sourceF m₀ E₀ N₀ k₀ K₀ e) (sourceMass m₀ B)) := by
    unfold corrBal
    rw [hf]
    apply cappedPower_of_le
    exact Nat.pow_le_pow_right (by decide) ha.correctionBalance
  have hz : finalDenom x=sourceF m₀ E₀ N₀ k₀ K₀ e*(Grid.shrink e).den := by
    unfold finalDenom
    rw [hf]
    change min (2^W) (sourceF m₀ E₀ N₀ k₀ K₀ e*
      (FinalizeWords.shrink (2^W,encode e)).2.2)=_
    rw [FinalizeWords.shrink_eq he hw]
    exact min_eq_right ha.finalGrid
  change output x=_
  unfold output
  rw [hb1,hb2,hd2,hf,hz,Nat.mul_comm 2 (sourceD E₀ N₀ k₀)]
  rfl

theorem sourceD_le (hE : E₀ ≤ 2^w) (hk : k₀ ≤ 2^w) :
    sourceD E₀ N₀ k₀ ≤ 2^(w+(1+w)*N₀) := by
  unfold sourceD
  rw [pow_add,pow_mul]
  exact Nat.mul_le_mul hE (Nat.pow_le_pow_left (Grid.factor_bound hk) _)

theorem sourceF_le (hE : E₀ ≤ 2^w) (he : RatWidth w e)
    (hk : k₀ ≤ 2^w) (hK : K₀ ≤ 2^w) :
    sourceF m₀ E₀ N₀ k₀ K₀ e ≤
      2^(w+(1+w)*N₀+(w+5)+(1+w)*Nat.clog 2 m₀) := by
  unfold sourceF
  rw [pow_add,pow_add,pow_mul,pow_add 2 w 5]
  exact Nat.mul_le_mul (Nat.mul_le_mul (sourceD_le hE hk)
    (Nat.mul_le_mul he.2.le (by decide))) (Nat.pow_le_pow_left (Grid.factor_bound hK) _)

theorem sourceMass_le (hm : m₀ ≤ 2^w) :
    sourceMass m₀ B ≤ 2^(w+B+1) := by
  unfold sourceMass
  rw [pow_add,pow_add,Nat.mul_comm 2 (2^B),← Nat.mul_assoc]
  exact Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right (2^B) hm)

/-- One shared bit allowance pays the grid products, both balancers
and the final common denominator. No positivity of capacities or
success of the numerical iteration is required. -/
theorem adequate_of_width (hE : E₀ ≤ 2^w) (he : RatWidth w e)
    (hm : m₀ ≤ 2^w) (hk : k₀ ≤ 2^w) (hK : K₀ ≤ 2^w)
    (hb : w+(1+w)*N₀+(w+5)+(1+w)*Nat.clog 2 m₀ ≤ B)
    (hw : 4*B+6 ≤ W) :
    Adequate m₀ E₀ B W N₀ k₀ K₀ e := by
  have hD := (sourceD_le (N₀ := N₀) hE hk).trans
    (Nat.pow_le_pow_right (by decide : 0<2) (show w+(1+w)*N₀ ≤ B by omega))
  have hF := (sourceF_le (m₀ := m₀) (N₀ := N₀) hE he hk hK).trans
    (Nat.pow_le_pow_right (by decide : 0<2) hb)
  have hD2 : 2*sourceD E₀ N₀ k₀ ≤ 2^(B+1) := by
    rw [pow_add,pow_one,Nat.mul_comm (2^B) 2]
    exact Nat.mul_le_mul_left 2 hD
  have hz := Nat.clog_le_of_le_pow (b := 2) (sourceMass_le (B := B) hm)
  have h1 := Nat.clog_le_of_le_pow (b := 2) hD2
  have h2 := Nat.clog_le_of_le_pow (b := 2) hF
  have hden := Nat.mul_le_mul hF (FinalizeWords.shrink_width he).2.le
  rw [← pow_add] at hden
  refine ⟨hD2.trans (Nat.pow_le_pow_right (by decide) (by omega)),
    hF.trans (Nat.pow_le_pow_right (by decide) (by omega)),?_,?_,
    hden.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  · unfold gridWidth
    omega
  · unfold gridWidth
    omega

/-- The existing public fair-call widths are sufficient for every
power computed by the physical cap constructor. -/
theorem fair_adequate (a : FairCounts) (r : Nat)
    (hE : E₀ ≤ 2^w) (he : RatWidth w e) (hm : m₀ ≤ 2^w)
    (hk : a.residual ≤ 2^w) (hK : a.correction ≤ 2^w) :
    Adequate m₀ E₀ (Trace.fairMassBits w a) (Trace.fairBits w r a)
      a.outer a.residual a.correction e := by
  apply adequate_of_width hE he hm hk hK (Trace.budget a hm).2.1
  unfold Trace.fairBits
  dsimp only
  omega

end BlockFlow.Impl.Fair.PairWords.Caps
