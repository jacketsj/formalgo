import BlockFlow.Impl.CMGGame.LocalSetupMetric
import BlockFlow.Impl.CMGGame.LocalPublicControlMetric
import BlockFlow.Impl.CMGGame.LocalPublicSetupPrice

/-! The exact represented compact setup input fits a word exponent
linear in the graph's public bit allowance. The global prefix's
label reserve enters explicitly through the actual packed labels. -/
namespace BlockFlow.Impl.CMGGame.LocalReplayData

open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.IncidentPack BlockFlow.Approx BlockFlow.Approx.Level
open BlockFlow.Impl.PackedGraph BlockFlow.Impl.Level BlockFlow.Impl.Fair
open BlockFlow.Impl.Finite.RationalService (width_fits)
open LocalSetupWords Formalgo.Lib.IR

variable {n m a k l L B r q D T depth W : Nat} {G : Digraph n m} {A : Finset (Fin n)}
    {pack : IncidentPack G A k l} {d : PackedGraph.Data ℚ n m a k l}
    {P : Fin n → Nat} {c : Fin m → ℚ} {cuts : List (Finset (Fin n))}

-- Sketch: Restriction reads either one bounded original label or
-- the zero at the dummy exterior vertex.
theorem packed_labels_bound (hrep : PackedGraph.Rep pack d P c cuts L)
    (htop : ∀ v,P v≤2^W) : ∀ v,d.geometry.labels v≤2^W := by
  rw [hrep.top]
  intro v
  unfold IncidentPack.restrict
  split
  · exact htop _
  · exact Nat.zero_le _

set_option maxHeartbeats 1000000 in
-- Sketch: The common-grid capacity fields bound each canonical
-- rational word, and the family's overlap bounds both row count
-- and payload size. No original tape or global scratch is encoded.
theorem public_setup_metric (hrep : PackedGraph.Rep pack d P c cuts L)
    (hm : m≤B) (ha : a≤B) (hk : k≤B) (hl : l≤B) (hL : L≤levelCountBound B)
    (hD : 0<D) (hDb : D≤2^q) (hT : T≤roundBound B r)
    (hd : depth≤depthBound B r) (hW : hierarchyWidthPolynomial B r q≤W)
    (hc : ∀ e,GridBound D (2^q) (d.geometry.cap e))
    (htop : ∀ v,P v≤2^W) :
    inputMetric (sourceInput (publicControl D B r q T depth L) d.geometry d.rows)≤2^(10*(W+1)) := by
  let b := beforeFairBits B r q
  let w := 3*(W+1)
  let C := 2^w
  have hb : b≤W := by
    have h := node_le_hierarchy B r q
    have h' : b≤publicNodeBits B r q := by unfold b publicNodeBits fairInputBits; omega
    exact h'.trans (h.trans hW)
  have hq : q≤b := by unfold b beforeFairBits; omega
  have hLb : L+1≤b := by unfold b beforeFairBits publicConstantBits; omega
  have hdims := publicAuxDims_le (B := B) (r := r) (q := q) hk hl
  have hdims' := publicAuxDims_le (B := B) (r := r) (q := q) ha hm
  have hpow : 2^b≤C := Nat.pow_le_pow_right (by decide) (by unfold w; omega)
  have hpow₂ : 2^(b+b)≤C := Nat.pow_le_pow_right (by decide) (by unfold w; omega)
  have hm' : m≤C := (show m ≤ m+(a+(a+a)) by omega).trans (hdims'.2.trans hpow)
  have ha' : a≤C := (show a ≤ a+3 by omega).trans (hdims'.1.trans hpow)
  have hl' : l≤C := (show l ≤ l+(k+(k+k)) by omega).trans (hdims.2.trans hpow)
  have hrow := hrep.family.overlap.length_le hrep.family.nonempty
  rw [d.cuts_length] at hrow
  have hR : d.rowCount≤C := hrow.trans
    ((bits_mul_le (hLb.trans Nat.lt_two_pow_self.le) hdims.1).trans hpow₂)
  have hv := (packedRowData_rep hrep).vertexSize_le hrep.family.overlap
  unfold packedRowData at hv
  rw [packedAuxPlan_graph] at hv
  rw [← member_volume d.geometry d.rows] at hv
  have hV : d.rows.toList.flatten.length≤C := hv.trans
    ((bits_mul_le (hLb.trans Nat.lt_two_pow_self.le) hdims.1).trans hpow₂)
  have hctl := public_control_fits hDb hT hd hL hW
  have hC : 1≤C := Nat.one_le_two_pow
  have hWC : 2^W≤C := Nat.pow_le_pow_right (by decide) (by unfold w; omega)
  have hctl' : WordMetric.Fits C (publicControl D B r q T depth L) :=
    fun i hi => (hctl i hi).trans hWC
  have hcap' (e : Fin l) : WordMetric.Fits C (encode (d.geometry.cap e)) :=
    WordMetric.ratio (width_fits ((hc e).width hD hDb le_rfl))
      (Nat.pow_le_pow_right (by decide) (by unfold w; omega))
  have hlab : ∀ v,d.geometry.labels v≤C := fun v => (packed_labels_bound hrep htop v).trans hWC
  have hs := setup_metric d.geometry d.rows (publicControl D B r q T depth L) hC hm' ha'
    (hdims.1.trans hpow) hl' hR hV hctl' hcap' hlab
  calc
    _ ≤64*C := hs
    _ =2^(6+w) := by unfold C; rw [pow_add]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold w; omega)

end BlockFlow.Impl.CMGGame.LocalReplayData
