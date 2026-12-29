import BlockFlow.Impl.Finite.Serialization.ControlsWords
import MachineKit.Growth

/-! All intermediate unreduced fractions grow by a fixed factor of the
input bit budget. This proves the public threshold work bound without
assuming normalized ratios or unit-cost integer division. -/

namespace BlockFlow.Impl.Finite.Serialization.ControlsWords
open Engine Engine.NatFraction Formalgo.Lib.IR MachineKit.Control

structure InputFits (x : Input) (w : Nat) : Prop where
  scale : x.1 ≤ 2 ^ w
  upper : x.2.1.1 ≤ 2 ^ w
  mass : x.2.1.2.1 ≤ 2 ^ w
  lo : NatFraction.Fits x.2.1.2.2.1 w
  hi : NatFraction.Fits x.2.1.2.2.2 w
  step : NatFraction.Fits x.2.2.1 w
  target : NatFraction.Fits x.2.2.2 w

theorem margin_fits {x : Input} {w : Nat} (h : InputFits x w) :
    NatFraction.Fits (marginParts x.2.1) (6 * (w + 1)) := by
  have hu := NatFraction.fits_ofNat h.upper
  have hm := NatFraction.fits_ofNat h.mass
  have h1 : NatFraction.Fits (NatFraction.ofNat 1) 0 := NatFraction.fits_ofNat (by decide)
  exact (h.lo.div ((hu.add h.hi).add ((hm.add h1).mul hu))).mono (by omega)

theorem slope_fits {x : Input} {w : Nat} (h : InputFits x w) :
    NatFraction.Fits (slopeParts x.2.1 x.2.2.1 (marginParts x.2.1)) (16 * (w + 1)) := by
  have h2 : NatFraction.Fits (NatFraction.ofNat 2) 1 := NatFraction.fits_ofNat (by decide)
  have hb := (margin_fits h).div h2
  exact ((h.hi.mul h.step).div (hb.mul hb)).mono (by omega)

theorem adjusted_fits {x : Input} {w : Nat} (h : InputFits x w) :
    NatFraction.Fits (adjustedParts x.2.1 x.2.2.1 x.2.2.2 (marginParts x.2.1))
      (48 * (w + 1)) := by
  have h2 : NatFraction.Fits (NatFraction.ofNat 2) 1 := NatFraction.fits_ofNat (by decide)
  have h3 : NatFraction.Fits (NatFraction.ofNat 3) 2 := NatFraction.fits_ofNat (by decide)
  have hv := (slope_fits h).add (NatFraction.fits_ofNat h.mass)
  exact ((h.target.mul (h3.add (h2.mul hv))).div (h2.mul (h2.add hv))).mono (by omega)

theorem work_le_bits {x : Input} {w : Nat} (h : InputFits x w) :
    work x ≤ 256 * (w + 1) := by
  have hs : x.1 * x.1 ≤ 2 ^ (w + w) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul h.scale h.scale
  have h4 : NatFraction.Fits (NatFraction.ofNat 4) 2 := NatFraction.fits_ofNat (by decide)
  have hm := (margin_fits h).div h4
  have ht := adjusted_fits h
  have hc := scaleCeil_work_le_bits (x := (requests x).1) hs hm.num hm.den
  have hf := scaleFloor_work_le_bits (x := (requests x).2.1) hs ht.num
  rw [max_eq_left (by omega : 6 * (w + 1) + 2 ≤ w + w + (6 * (w + 1) + 2))] at hc
  unfold work
  omega

private theorem fitsOfMetric (x : Input) : InputFits x ((inputMetric x).log2 + 1) := by
  let m := inputMetric x
  let w := m.log2 + 1
  have hm : m ≤ 2 ^ w := Nat.lt_log2_self.le
  have hf : WordMetric.Fits (2 ^ w) x :=
    fun z hz => (WordMetric.fits_metric x z hz).trans hm
  rcases x with ⟨n, ⟨u, mass, lo, hi⟩, h, eta⟩
  simp only [WordMetric.prod_iff, WordMetric.nat_iff] at hf
  have part {p : FractionParts} (hp : WordMetric.Fits (2 ^ w) p) :
      NatFraction.Fits p w := by
    obtain ⟨h₁, h₂⟩ := (WordMetric.prod_iff _ _ _).mp hp
    exact ⟨(WordMetric.nat_iff _ _).mp h₁, (WordMetric.nat_iff _ _).mp h₂⟩
  exact ⟨hf.1, hf.2.1.1, hf.2.1.2.1, part hf.2.1.2.2.1,
    part hf.2.1.2.2.2, part hf.2.2.1, part hf.2.2.2⟩

theorem work_le_metric (x : Input) : work x ≤ 256 * ((inputMetric x).log2 + 2) :=
  work_le_bits (fitsOfMetric x)

instance : Growth work :=
  Growth.of_le (g := fun x => 256 * ((inputMetric x).log2 + 2)) work_le_metric

end BlockFlow.Impl.Finite.Serialization.ControlsWords
