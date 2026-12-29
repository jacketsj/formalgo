import BlockFlow.Impl.Level.RationalConcreteEnvelope
import BlockFlow.Impl.Fair.TracePackedShape
import BlockFlow.Impl.Fair.TraceBudget

/-!
# Concrete fair-capacity width adapter

The actual packed auxiliary graph and row preprocessing satisfy
the uniform overlap and dimension bounds. Convert the node's
common denominator and magnitude hypotheses to the fair solver's
bit-based contract. Its returned exact flow then supplies the
deterministic game matching grid and magnitude.
-/

namespace BlockFlow.Impl.Level

open Engine Engine.Library BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx
open BlockFlow.Gen.IncidentPack BlockFlow.Gen.BinaryRounding
open BlockFlow.Approx.Level BlockFlow.Impl.Fair BlockFlow.Impl.CMGGame BlockFlow.Impl.PackedGraph

variable {n m L a k l B r q D M T : ℕ}

/-- The remaining fair provider contract, at the exact public
counts and bit envelope. It is independently supplied by the
D26 finite solver's trace proof. -/
def FairTraceAvailable (B r q : ℕ) : Prop :=
  ∀ {k l u : ℕ} (x : Euler.Input (k+3) (l+(k+(k+k))))
    (rows : RowData (k+3) (l+(k+(k+k))) u) {D : ℕ}
    (ε quality : ℚ) (caps : Fin (l+(k+(k+k))) → ℚ),
    Trace.Cells D (fairInputBits B r q) caps →
    GridSize (fairInputBits B r q) D →
    RatWidth (fairInputBits B r q) ε →
    RatWidth (fairInputBits B r q) quality →
    k+3 ≤ 2^(fairInputBits B r q) →
    l+(k+(k+k)) ≤ 2^(fairInputBits B r q) →
    (publicCounts B r).residual ≤ 2^(fairInputBits B r q) →
    (publicCounts B r).correction ≤ 2^(fairInputBits B r q) →
    (∀ S, Trace.Shape (rows.extend (storedGraph x) S)
      (fairInputBits B r q) (fairOverlap B)) →
    RatRun (publicFairBits B r q) (hierarchyFairCall x rows B r ε quality caps)
      (fun out => ∀ f, out = some f →
        Trace.Cells (Grid.outputGrid D (l+(k+(k+k))) (publicCounts B r) ε)
          (Trace.fairMassBits (fairInputBits B r q) (publicCounts B r)) f.f)

variable {G : Digraph n m} {A : Finset (Fin n)} {p : IncidentPack G A k l}
variable {d : Data ℚ n m a k l} {P : Fin n → ℕ} {c : Fin m → ℚ}
variable {cuts : List (Finset (Fin n))} {φ ε quality : ℚ}

-- Sketch: The represented packed family ensures actual sparse
-- overlap, and the common input grid and magnitude satisfy the
-- D26 trace's power-envelope hypotheses. Its result fields have
-- the deterministic fair output grid and magnitude.
theorem concreteFairCall_bound (h : Rep p d P c cuts L) (hfair : FairTraceAvailable B r q)
    (hk : k ≤ B) (hl : l ≤ B) (hL : L ≤ levelCountBound B)
    (hD : 0 < D) (hDb : D ≤ 2^q) (hMb : M ≤ 2^q)
    (hT : T ≤ roundBound B r)
    (hφ : RatWidth (beforeFairBits B r q) φ) (hε : RatWidth (beforeFairBits B r q) ε)
    (hq : RatWidth (beforeFairBits B r q) quality) :
    (hierarchyFairCall (packedAuxPlan d).value (packedRowData d) B r ε quality).Bound
      (auxGrid D φ ε)
      (auxMass (beforeFairBits B r q) M (BlockFlow.Impl.CMGPrep.degreeMass l M))
      (concreteGameWidth D M B r q T k l φ ε).fair := by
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
  intro caps hc
  have hcells : Trace.Cells (auxGrid D φ ε) b caps := by
    intro e
    exact ⟨(hc e).1,(hc e).2.trans (by exact_mod_cast hcap.2)⟩
  have hp := hfair (packedAuxPlan d).value (packedRowData d) ε quality caps
    hcells hg (hε.mono hb) (hq.mono hb) hN hE
    (publicFairCounts_power B r q).1 (publicFairCounts_power B r q).2 hshape
  refine ⟨hp.trace,hp.post.mono fun out ho f hf e => ?_⟩
  exact ⟨(ho f hf e).grid,by exact_mod_cast (ho f hf e).mag⟩

end BlockFlow.Impl.Level
