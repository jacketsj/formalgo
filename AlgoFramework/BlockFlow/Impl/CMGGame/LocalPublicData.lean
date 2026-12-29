import BlockFlow.Impl.CMGGame.LocalConfiguredData

/-! Public validation of the local frame, using abstract width guard transport. -/
namespace BlockFlow.Impl.CMGGame.LocalReplayData
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx
open BlockFlow.Approx.Level BlockFlow.Impl.Level BlockFlow.Impl.Fair
open BlockFlow.Impl.CMGPrep NaturalDegree
open LocalSetupWords BlockFlow.Impl.Projection
variable {n m : Nat} (G : Digraph n m)

theorem public_valid (D B r q T depth L : Nat) (u : Fin m → Nat) (P : Fin n → Nat) (on : Fin n → Bool)
    (sh : Shared) (p : Prepared ℚ n)
    (hD : 0<D) (hDb : D≤2^q) (hn : n≤B) (hm : m≤B)
    (hT : T≤roundBound B r) (hd : depth≤depthBound B r) (hL : L≤levelCountBound B)
    (hc : ∀ e, GridBound D (2^q) (numValue D (u e)))
    (hp : evalRat (prepareWeights G (numValue D ∘ u) P on T)=some p)
    (ha : ∀ v, numValue D (NaturalWeightsWords.actualNum G D u P on v)=p.weights.actual v)
    (ht : numValue D (NaturalWeightsWords.totalNum G D u P on)=p.weights.total)
    (hth : p.threshold=p.weights.total/(6*T:ℚ))
    (hpos : ∀ v, p.positive v=decide (0<p.weights.actual v)) :
    (publicData G D B r q T depth L u P on sh p).Valid := by
  have hb := publicConstants_bound (B := B) (r := r) (q := q) hT hd hL
  have hφ := ratios_nonneg T depth L
  exact configured_valid G D B r q T depth (rationalConstants T depth L) u P on sh p
    hD hDb hn hm hT hb hφ.1 (fun h => (ratios_pos (d := depth) (L := L) h).1) hφ.2 hc hp ha ht hth hpos

end BlockFlow.Impl.CMGGame.LocalReplayData
