import BlockFlow.Impl.Finite.Serialization.PayloadWordsPlan
import BlockFlow.Impl.Finite.Serialization.PayloadWordsSize
import MachineKit.Growth

/-! Public width and structural work estimates for sparse payload
conversion. Each processed scalar is bounded in terms of its own
finite input representation. The block coefficient products add only
a fixed factor to the input bit budget. -/

namespace BlockFlow.Impl.Finite.Serialization.PayloadWords
open Engine Engine.FixedGrid Formalgo.Lib.IR MachineKit.Control

private theorem ratioFits {a : Ratio} {w : Nat} (h : WordMetric.Fits (2 ^ w) a) :
    SignedRatio.Fits a (w + 1) := by
  have h' := (WordMetric.prod_iff _ _ _).mp h
  have hn := (WordMetric.prod_iff _ _ _).mp h'.1
  have h₁ := (WordMetric.nat_iff _ _).mp hn.1
  have h₂ := (WordMetric.nat_iff _ _).mp hn.2
  have hd := (WordMetric.nat_iff _ _).mp h'.2
  refine ⟨?_, hd.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  change a.1.1 ≤ 2 ^ w at h₁
  change a.1.2 ≤ 2 ^ w at h₂
  unfold magnitude
  rw [Nat.pow_succ]
  omega

private theorem weight_cost {S w : Nat} {a : Prefix} (hs : S ≤ 2 ^ w)
    (ha : SignedRatio.Fits a.1 w) (hb : SignedRatio.Fits a.2 w) :
    weightPlan.cost (S, a) ≤ 64 * (w + 1) := by
  have h := ofRatio_work_le_bits (x := weightQuery (S, a)) hs (ha.sub hb).num
  have hc := weightPlan_cost (S, a)
  omega

private theorem entry_cost {S w : Nat} {a : RowEntry} (hs : S ≤ 2 ^ w)
    (ha : SignedRatio.Fits a.2 w) :
    entryPlan.cost (S, a) ≤ 64 * (w + 1) := by
  have h := ofRatio_work_le_bits (x := entryQuery (S, a)) hs ha.num
  have hc := entryPlan_cost (S, a)
  omega

private theorem meta_cost {S w : Nat} {a : BlockEntry} (hs : S ≤ 2 ^ w)
    (ha : SignedRatio.Fits a.2.1 w) (hb : SignedRatio.Fits a.2.2.1 w)
    (hc : SignedRatio.Fits a.2.2.2 w) :
    metaPlan.cost (S, a) ≤ 64 * (w + 1) := by
  have h₁ := ofRatio_work_le_bits (x := originQuery (S, a)) hs (ha.mul (hb.sub hc)).num
  have h₂ := ofRatio_work_le_bits (x := barrierQuery (S, a)) hs (ha.mul hc).num
  have h := metaPlan_cost (S, a)
  omega

private theorem log_le {n w : Nat} (h : n ≤ 2 ^ w) : n.log2 ≤ w := by
  rw [Nat.log2_eq_log_two]
  exact (Nat.log_mono_right h).trans_eq (Nat.log_pow (by decide) w)

theorem cost_le_bits {x : Input} {w : Nat} (h : WordMetric.Fits (2 ^ w) x) :
    plan.cost x ≤ count x * (64 * (w + 2) + 3) + 2 * w + 16 := by
  have h' := (WordMetric.prod_iff _ _ _).mp h
  have hraw := (WordMetric.prod_iff _ _ _).mp h'.2
  have hs := ((WordMetric.nat_iff _ _).mp h'.1).trans
    (Nat.pow_le_pow_right (by decide) (show w ≤ w + 1 by omega))
  have hc := (WordMetric.prod_iff _ _ _).mp hraw.1
  have hq := (WordMetric.nat_iff _ _).mp hc.1
  have hps := (WordMetric.prod_iff _ _ _).mp ((WordMetric.prod_iff _ _ _).mp hc.2).2
  have hr := (WordMetric.prod_iff _ _ _).mp hraw.2
  have hrows := (WordMetric.prod_iff _ _ _).mp hr.2
  have hentries := (WordMetric.prod_iff _ _ _).mp hrows.1
  have hw : ∀ a ∈ x.2.1.2.2.2, weightPlan.cost (x.1, a) ≤ 64 * (w + 2) := by
    intro a ha
    have h := ((WordMetric.list_iff _ _).mp hps.2).2 a ha
    have h' := (WordMetric.prod_iff _ _ _).mp h
    exact weight_cost hs (ratioFits h'.1) (ratioFits h'.2)
  have ho : ∀ a ∈ x.2.2.1, ofRatioLoopPlan.cost (x.1, a) ≤ 64 * (w + 2) := by
    intro a ha
    have h := ((WordMetric.list_iff _ _).mp hr.1).2 a ha
    have hw := (ofRatioLoopPlan_cost (x.1, a)).trans
      (ofRatio_work_le_bits hs (ratioFits h).num)
    omega
  have he : ∀ a ∈ x.2.2.2.1.2, entryPlan.cost (x.1, a) ≤ 64 * (w + 2) := by
    intro a ha
    have h := ((WordMetric.list_iff _ _).mp hentries.2).2 a ha
    exact entry_cost hs (ratioFits ((WordMetric.prod_iff _ _ _).mp h).2)
  have hm : ∀ a ∈ x.2.2.2.2, metaPlan.cost (x.1, a) ≤ 64 * (w + 2) := by
    intro a ha
    have h := ((WordMetric.list_iff _ _).mp hrows.2).2 a ha
    have h₁ := (WordMetric.prod_iff _ _ _).mp h
    have h₂ := (WordMetric.prod_iff _ _ _).mp h₁.2
    have h₃ := (WordMetric.prod_iff _ _ _).mp h₂.2
    exact meta_cost hs (ratioFits h₂.1) (ratioFits h₃.1) (ratioFits h₃.2)
  have hb := cost_le_uniform x (64 * (w + 2)) hw ho he hm
  have hl := log_le hq
  change x.2.1.1.log2 ≤ w at hl
  omega

def work (x : Input) : Nat :=
  count x * (64 * ((inputMetric x).log2 + 3) + 3) + 2 * (inputMetric x).log2 + 18

theorem cost_le (x : Input) : plan.cost x ≤ work x := by
  have hm : inputMetric x ≤ 2 ^ ((inputMetric x).log2 + 1) := Nat.lt_log2_self.le
  have hf : WordMetric.Fits (2 ^ ((inputMetric x).log2 + 1)) x :=
    fun a ha => (WordMetric.fits_metric x a ha).trans hm
  have h := cost_le_bits hf
  have he : (inputMetric x).log2 + 1 + 2 = (inputMetric x).log2 + 3 := by omega
  rw [he] at h
  unfold work
  omega

theorem count_le_metric (x : Input) : count x ≤ inputMetric x := by
  have h := length_le_inputMetric x
  rw [words_length] at h
  unfold count
  omega

instance : Growth work :=
  Growth.of_le
    (g := fun x => inputMetric x * (64 * ((inputMetric x).log2 + 3) + 3) +
      2 * (inputMetric x).log2 + 18) (fun x =>
    Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (count_le_metric x)) _) _)

theorem solves : plan.kernel.Solves (fun x y => y = build x) work :=
  plan.correct.bound cost_le

end BlockFlow.Impl.Finite.Serialization.PayloadWords
