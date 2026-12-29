import BlockFlow.Impl.Level.RationalFairAdapter
import BlockFlow.Impl.Fair.PairWords.Callback
import BlockFlow.Impl.Fair.PairWords.ScheduleBound

/-! # Exact public guard of a local fair request

The parent representation controls overlap after extending
the auxiliary edge table. The common grid bounds every cell
independently of the random signs and the current round.
-/

namespace BlockFlow.Impl.Level

open Engine Engine.Library BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx
open BlockFlow.Gen.IncidentPack BlockFlow.Gen.BinaryRounding
open BlockFlow.Approx.Level BlockFlow.Impl.Fair BlockFlow.Impl.CMGGame BlockFlow.Impl.PackedGraph

variable {n m L a k l B r q D M T : ℕ}

variable {G : Digraph n m} {A : Finset (Fin n)} {p : IncidentPack G A k l}
variable {d : Data ℚ n m a k l} {P : Fin n → ℕ} {c : Fin m → ℚ}
variable {cuts : List (Finset (Fin n))} {φ ε quality : ℚ}

-- Sketch: Use the actual auxiliary dimensions and the
-- represented sparse membership lists. The physical schedule
-- combines the bit bounds of both directed routing stages.
theorem packed_fair_bounds (h : Rep p d P c cuts L)
    (hk : k ≤ B) (hl : l ≤ B) (hL : L ≤ levelCountBound B)
    (hD : 0 < D) (hDb : D ≤ 2^q) (hMb : M ≤ 2^q)
    (hT : T ≤ roundBound B r)
    (hφ : RatWidth (beforeFairBits B r q) φ) (hε : RatWidth (beforeFairBits B r q) ε)
    (hq : RatWidth (beforeFairBits B r q) quality)
    (caps : Fin (l+(k+(k+k))) → ℚ)
    (hc : ∀ e, AuxBound D M (CMGPrep.degreeMass l M) (beforeFairBits B r q) φ ε (caps e)) :
    PairWords.Schedule.Bounds
      (PairWords.Callback.request (packedAuxPlan d).value (packedRowData d) caps ε quality
        (auxGrid D φ ε))
      (publicCounts B r) (fairInputBits B r q) (fairOverlap B)
      (PairWords.ScheduleFormula.fairWidth (fairInputBits B r q) (fairOverlap B)
        (publicCounts B r)) := by
  let b := fairInputBits B r q
  have hb : beforeFairBits B r q ≤ b := by unfold b fairInputBits; omega
  have hdims := publicAuxDims_le (B := B) (r := r) (q := q) hk hl
  have hN : k+3 ≤ 2^b := hdims.1.trans (Nat.pow_le_pow_right (by decide) hb)
  have hE : l+(k+(k+k)) ≤ 2^b := hdims.2.trans (Nat.pow_le_pow_right (by decide) hb)
  have hshape (S : Vector Bool (k+3)) :
      Trace.Shape ((packedRowData d).extend (storedGraph (packedAuxPlan d).value) S)
        b (fairOverlap B) := by
    have hs := Trace.packed_shape h b hN hE S
    exact ⟨hs.vertices,hs.edges,fun v => (hs.members v).trans (by unfold fairOverlap; omega)⟩
  have hcap := publicAuxGridMass (B := B) (r := r) hDb hMb hk hl hT hφ hε
  have hg : GridSize b (auxGrid D φ ε) := ⟨auxGrid_pos hD,hcap.1⟩
  have hcells : Trace.Cells (auxGrid D φ ε) b caps := by
    intro e
    exact ⟨(hc e).1,(hc e).2.trans (by exact_mod_cast hcap.2)⟩
  exact ⟨hcells,hg,hε.mono hb,hq.mono hb,hN,hE,
    (publicFairCounts_power B r q).1,(publicFairCounts_power B r q).2,hshape,
    (PairWords.Schedule.width_formula _ _ _).le⟩

end BlockFlow.Impl.Level
