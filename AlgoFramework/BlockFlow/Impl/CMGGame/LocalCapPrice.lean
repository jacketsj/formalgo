import BlockFlow.Impl.CMGGame.LocalScalePrice
import BlockFlow.Spec.GridWidthBounds

/-! The actual common-grid auxiliary capacity construction and
canonical reduction charge a uniform sparse price under the
represented output envelope, independently of the chosen mode. -/
namespace BlockFlow.Impl.CMGGame.NaturalCapsWords

open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Impl.CMGPrep.NaturalDegree

-- Sketch: Numerator cells are products of their common denominator
-- with decoded magnitudes. This supplies a tight word envelope
-- even when the raw rational pair is not yet reduced.
theorem construction_sparse (x : Input) (v : Nat)
    (hD : 0<grid x) (hg : grid x≤2^v) (hlen : count x≤2^v)
    (hu : ∀ u∈(output x).2, |numValue (grid x) u|≤(2^v:Nat)) :
    work x+capWork (output x)+3 ≤1000*(v+1)*(n x+m x+1) := by
  let b := 2*(v+1)
  have hvb : v≤b := by unfold b; omega
  have hDb := hg.trans (Nat.pow_le_pow_right (by decide) hvb)
  have hub : ∀ u∈(output x).2,u≤2^b := by
    intro u hm
    have hprod := bits_mul_le hg (show (2^v:Nat)≤2^v from le_rfl)
    exact (numerator_le hD (hu u hm)).trans (hprod.trans
      (Nat.pow_le_pow_right (by decide) (by unfold b; omega)))
  have ht : (output x).2.length=count x := by simp [output]
  have hl : (output x).2.length+3≤2^b := by
    rw [ht]
    have h : 1≤2^v := Nat.one_le_two_pow
    have hv : count x+3≤2^(v+2) := by
      rw [pow_add]; simp only [Nat.reducePow]
      omega
    exact hv.trans (Nat.pow_le_pow_right (by decide) (by unfold b; omega))
  have hp := capWork_sparse (grid x) b (output x).2 hDb hub hl
  change capWork (output x)≤_ at hp
  rw [ht] at hp
  unfold work count at *
  unfold b at hp
  calc
    _ ≤ 3*(m x+3*n x)+5+((36*(2*(v+1)+1)+64)*(m x+3*n x)+3)+3 :=
      Nat.add_le_add_right (Nat.add_le_add_left hp _) _
    _ ≤ _ := by
      nlinarith [Nat.zero_le (v*n x),Nat.zero_le (v*m x)]

end BlockFlow.Impl.CMGGame.NaturalCapsWords
