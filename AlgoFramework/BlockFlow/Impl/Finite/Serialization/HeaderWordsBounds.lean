import BlockFlow.Impl.Finite.Serialization.HeaderWordsPlan
import BlockFlow.Impl.Finite.Serialization.ControlsWordsBounds

/-! Header work is linear in a common input word-width cap.
The large public powers are capped by the supplied word, the actual
tree dimensions use a logarithmic traversal, and the remaining work
is a fixed number of rational operations. -/

namespace BlockFlow.Impl.Finite.Serialization.HeaderWords
open Engine Engine.Library Formalgo.Lib.IR MachineKit.Control

private theorem log_le {n w : Nat} (h : n ≤ 2 ^ w) : n.log2 ≤ w := by
  rw [Nat.log2_eq_log_two]
  exact (Nat.log_mono_right h).trans_eq (Nat.log_pow (by decide) w)

private theorem partsFits {p : NatFraction.Parts} {w : Nat}
    (h : WordMetric.Fits (2 ^ w) p) : NatFraction.Fits p w :=
  let h := (WordMetric.prod_iff _ _ _).mp h
  ⟨(WordMetric.nat_iff _ _).mp h.1, (WordMetric.nat_iff _ _).mp h.2⟩

theorem setupWork_le_bits {x : Scalars} {w : Nat}
    (hf : WordMetric.Fits (2 ^ w) x) : setupWork x ≤ 512 * (w + 1) := by
  rcases x with ⟨⟨n, ell, k, g, cap⟩, ⟨μ, h, eta⟩,
    ⟨N, p, q, U, mass, lo, hi⟩, ⟨bits, up, down, K⟩⟩
  let x : Scalars := ((n, ell, k, g, cap), (μ, h, eta), (N, p, q, U, mass, lo, hi),
    (bits, up, down, K))
  simp only [WordMetric.prod_iff, WordMetric.nat_iff] at hf
  have hn : n ≤ 2 ^ w := hf.1.1
  have hc : cap ≤ 2 ^ w := hf.1.2.2.2.2
  have hp : p ≤ 2 ^ w := hf.2.2.1.2.1
  have hq : q ≤ 2 ^ w := hf.2.2.1.2.2.1
  have hμ := (partsFits hf.2.1.1).num
  have hh := (partsFits hf.2.1.2.1).num
  have hce : ControlsWords.InputFits (acceptanceInput x) w :=
    ⟨hn, hf.2.2.1.2.2.2.1, hf.2.2.1.2.2.2.2.1,
      partsFits hf.2.2.1.2.2.2.2.2.1, partsFits hf.2.2.1.2.2.2.2.2.2,
      partsFits hf.2.1.2.1, partsFits hf.2.1.2.2⟩
  have hcontrol := ControlsWords.work_le_bits hce
  have hμwork := NatFraction.scaleFloor_work_le_bits (x := muQuery x) hn hμ
  have hhwork := NatFraction.scaleFloor_work_le_bits (x := stepQuery x) hn hh
  have htop : topCount x ≤ 2 ^ (w + 2) := by
    change p + q + p ≤ _
    rw [Nat.pow_add]
    omega
  have hpad : 2 * topCount x + 1 ≤ 2 ^ (w + 4) := by
    have hz : 1 ≤ 2 ^ w := Nat.one_le_pow _ _ (by decide)
    rw [Nat.pow_add] at htop ⊢
    omega
  have htoplog := log_le htop
  have hpadlog := log_le hpad
  have hcaplog := log_le hc
  have hqlog := log_le hq
  change setupWork x ≤ _
  unfold setupWork paramsWork treeDimensionsWork
  change (NatFraction.floorWork (muQuery x) + NatFraction.floorWork (stepQuery x) +
    3 * (2 * (cap.log2 + 1) + 3) + 6) +
    (2 * (topCount x).log2 + 2 * (2 * topCount x + 1).log2 + 14) +
    (2 * q.log2 + 6) + (2 * (cap.log2 + 1) + 3) +
    ControlsWords.work (acceptanceInput x) + 6 ≤ _
  omega

theorem work_le_bits {x : Input} {w : Nat} (hf : WordMetric.Fits (2 ^ w) x.1) :
    work x ≤ 512 * (w + 1) + 1 :=
  Nat.add_le_add_right (setupWork_le_bits hf) _

theorem work_le_metric (x : Input) : work x ≤ 512 * ((inputMetric x).log2 + 2) + 1 := by
  have hm : inputMetric x ≤ 2 ^ ((inputMetric x).log2 + 1) := Nat.lt_log2_self.le
  have hfit : WordMetric.Fits (2 ^ ((inputMetric x).log2 + 1)) x :=
    fun z hz => (WordMetric.fits_metric x z hz).trans hm
  exact work_le_bits ((WordMetric.prod_iff _ _ _).mp hfit).1

instance : Growth work :=
  Growth.of_le (g := fun x => 512 * ((inputMetric x).log2 + 2) + 1) work_le_metric

end BlockFlow.Impl.Finite.Serialization.HeaderWords
