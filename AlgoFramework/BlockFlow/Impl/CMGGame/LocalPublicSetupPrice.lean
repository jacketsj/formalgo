import BlockFlow.Impl.CMGGame.LocalSetupSparse
import BlockFlow.Impl.CMGGame.LocalSeedPrice
import BlockFlow.Impl.CMGGame.LocalPackedShared
import BlockFlow.Impl.Fair.PairWords.SparsePublicPrice
import BlockFlow.Impl.Level.EnvelopeArithmetic

/-! Public polynomial pricing of the actual compact setup and seed.
The retained sparse family controls the sorting key widths, and the
shared capacity grid controls the one padded-degree reduction. -/
namespace BlockFlow.Impl.CMGGame.LocalReplayData

open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.IncidentPack BlockFlow.Approx BlockFlow.Approx.Level
open BlockFlow.Impl.PackedGraph BlockFlow.Impl.Level BlockFlow.Impl.Fair
open BlockFlow.Impl.CMGPrep NaturalDegree LocalSetupWords

private theorem before_le (B r q : Nat) :
    beforeFairBits B r q≤hierarchyWidthPolynomial B r q := by
  have h : beforeFairBits B r q≤publicNodeBits B r q := by
    unfold publicNodeBits fairInputBits
    omega
  exact h.trans (node_le_hierarchy B r q)

variable {n m a k l L B r q D T depth W : Nat} {G : Digraph n m} {A : Finset (Fin n)}
    {pack : IncidentPack G A k l} {d : PackedGraph.Data ℚ n m a k l}
    {P : Fin n → Nat} {c : Fin m → ℚ} {cuts : List (Finset (Fin n))}

-- Sketch: Sparse cut membership counts bound both sorting keys.
-- The auxiliary geometry keeps its two physical edge scans linear.
theorem public_setup_price (hrep : PackedGraph.Rep pack d P c cuts L)
    (hk : k≤B) (hl : l≤B) (hL : L≤levelCountBound B)
    (hW : hierarchyWidthPolynomial B r q≤W) (ctl : Control) :
    LocalSetupWords.work (sourceInput ctl d.geometry d.rows)≤25000*(W+1)^2*(k+l+1) := by
  let b := beforeFairBits B r q
  have hbW : b≤W := (before_le B r q).trans hW
  have hLb : L+1≤b := by unfold b beforeFairBits publicConstantBits; omega
  have hdims := publicAuxDims_le (B := B) (r := r) (q := q) hk hl
  have hM : 2*(l+(k+(k+k)))≤2^(b+1) := by
    rw [pow_succ]
    exact (Nat.mul_le_mul_left 2 hdims.2).trans_eq (Nat.mul_comm _ _)
  have hN : k+3≤2^(b+1) := hdims.1.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hkey₁ := PairWords.key_log_le hN hM
  have hkey₁' : ((k+3)*(2*(l+(k+(k+k)))+1)+2*(l+(k+(k+k)))).log2≤4*(W+1) := by
    have hle : (k+3)*(2*(l+(k+(k+k)))+1)+2*(l+(k+(k+k)))≤
        (k+3)*(2*(l+(k+(k+k)))+2)+(2*(l+(k+(k+k)))+1) := by nlinarith
    have hh := Nat.log_mono_right (b := 2) hle
    rw [← Nat.log2_eq_log_two,← Nat.log2_eq_log_two] at hh
    exact hh.trans (hkey₁.trans (by omega))
  have hrow := hrep.family.overlap.length_le hrep.family.nonempty
  rw [d.cuts_length] at hrow
  have hr : d.rowCount≤2^(b+b) := hrow.trans
    (bits_mul_le (hLb.trans Nat.lt_two_pow_self.le) hdims.1)
  have hn' : k+3≤2^(b+b) := hdims.1.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hkey₂ := PairWords.key_log_le hr hn'
  have hkey₂' : (d.rowCount*(k+3+1)).log2≤4*(W+1) := by
    have he : d.rowCount*(k+3+1)≤d.rowCount*(k+3+2)+(k+3+1) := by nlinarith
    have hh := Nat.log_mono_right (b := 2) he
    rw [← Nat.log2_eq_log_two,← Nat.log2_eq_log_two] at hh
    exact hh.trans (hkey₂.trans (by omega))
  have hrowrep := packedRowData_rep hrep
  unfold packedRowData at hrowrep
  rw [packedAuxPlan_graph] at hrowrep
  have hs := setup_sparse ctl d.geometry d.rows d.cuts d.cuts_length hrowrep hrep.family.overlap
    hrep.family.nonempty hkey₁' hkey₂'
  have hunit : setupUnit (4*(W+1)) (L+1)≤25000*(W+1)^2 := by
    unfold setupUnit
    have hR : L+1+1≤W+1 := by omega
    calc
      _ ≤ 5000*(5*(W+1))*(W+1) := by gcongr; omega
      _ = _ := by ring
  exact hs.trans (Nat.mul_le_mul_right _ hunit)

-- Sketch: Padded degree numerators are bounded by the product of
-- the original grid and the twice-incident capacity mass envelope.
theorem public_seed_price (G : Digraph k l) (u : Fin l → Nat) (P : Fin k → Nat)
    (on : Fin k → Bool) (sh : Shared)
    (hD : 0<D) (hDb : D≤2^q) (hk : k≤B) (hl : l≤B)
    (hT : T≤roundBound B r) (hW : hierarchyWidthPolynomial B r q≤W)
    (hc : ∀ e, GridBound D (2^q) (numValue D (u e))) :
    LocalSeedWords.work (LocalSeedWords.sourceInput G (publicControl D B r q T depth L) u P on sh)≤
      4000*(W+1)*(k+l+1) := by
  let b := beforeFairBits B r q
  have hbW : b≤W := (before_le B r q).trans hW
  have hq : q≤b := by unfold b beforeFairBits; omega
  have hTb : T≤b := hT.trans (by unfold b beforeFairBits; omega)
  have hdims := publicAuxDims_le (B := B) (r := r) (q := q) hk hl
  have hm : l≤2^b := (show l≤l+(k+(k+k)) by omega).trans hdims.2
  have hM : 2*2^q≤2^(1+b) := bits_mul_le (by decide : 2≤2^1)
    (Nat.pow_le_pow_right (by decide) hq)
  have hmass₀ := bits_mul_le hm hM
  have hmass : degreeMass l (2^q)≤2^(b+(1+b)+1) := by
    unfold degreeMass
    rw [pow_succ]
    have ho : 1≤2^(b+(1+b)) := Nat.one_le_two_pow
    omega
  have hnum : D*degreeMass l (2^q)≤2^(3*(W+1)) := by
    have h := bits_mul_le (hDb.trans (Nat.pow_le_pow_right (by decide) hq)) hmass
    exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hn : k+3≤2^(3*(W+1)) := hdims.1.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hs := LocalSeedWords.seed_sparse G (publicControl D B r q T depth L) u P on sh
    (3*(W+1)) (2^q) hD hc hnum hn
  have hfee : 1000*(3*(W+1)+LocalSetupWords.T (publicControl D B r q T depth L)+1)≤4000*(W+1) := by
    change 1000*(3*(W+1)+T+1)≤_
    omega
  exact hs.trans (Nat.mul_le_mul_right _ hfee)

end BlockFlow.Impl.CMGGame.LocalReplayData
