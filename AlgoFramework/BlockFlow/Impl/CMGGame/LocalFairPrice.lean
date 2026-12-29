import BlockFlow.Impl.CMGGame.LocalFairExact
import BlockFlow.Impl.CMGGame.LocalCapPrice
import BlockFlow.Impl.Level.WordFairPrice

/-! Complete sparse price of the actual local fair region, including
its common-grid numerator fill, canonical capacity reductions, owned
row copies, every directed response and the final correction. -/
namespace BlockFlow.Impl.CMGGame.LocalFairWords
open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.IncidentPack BlockFlow.Approx BlockFlow.Approx.Level
open BlockFlow.Impl.Fair PairWords BlockFlow.Impl.Level BlockFlow.Impl.PackedGraph
open BlockFlow.Impl.CMGPrep.NaturalDegree

def publicUnit (H : Nat) := physicalPairUnit H+1000*(H+1)

variable {n m a k j L B r q E : Nat} {G : Digraph n m} {A : Finset (Fin n)}
    {pack : IncidentPack G A k j} {d : PackedGraph.Data ℚ n m a k j}
    {P : Fin n → Nat} {c : Fin m → ℚ} {cuts : List (Finset (Fin n))}

-- Sketch: Numeric materialization is charged on its actual common
-- grid using the checked schedule's pointwise capacity envelope.
-- The retained request agrees with the same source packed row data.
theorem callback_sparse (x : Input) (hrep : Rep pack d P c cuts L)
    (hk : k≤B) (hj : j≤B) (hL : L≤levelCountBound B)
    (caps : Fin (j+(k+(k+k))) → ℚ) (ε quality : ℚ)
    (h : Schedule.Bounds (Callback.request (packedAuxPlan d).value (packedRowData d) caps ε quality E)
      (publicCounts B r) (fairInputBits B r q) (fairOverlap B)
      (ScheduleFormula.fairWidth (fairInputBits B r q) (fairOverlap B) (publicCounts B r)))
    (hn : NaturalCapsWords.n x.1=k) (hm : NaturalCapsWords.m x.1=j)
    (hg : NaturalCapsWords.grid x.1=E)
    (hc : (NaturalCapsWords.output x.1).2.map (numValue E)=List.ofFn caps)
    (hs : x.2.1=(ArcRowsWords.sourceInput (packedAuxPlan d).value,
      (ProgressWords.raw (storedGraph (packedAuxPlan d).value) (packedRowData d)
        (CorrectionWords.Data.mask (k+3))).2))
    (hp : x.2.2=((k+1,k+2,encode ε,encode quality,(publicCounts B r).outer),
      2^(Trace.fairMassBits (fairInputBits B r q) (publicCounts B r)),
      2^(ScheduleFormula.fairWidth (fairInputBits B r q) (fairOverlap B) (publicCounts B r)),
      (publicCounts B r).residual,(publicCounts B r).correction)) :
    work x ≤ publicUnit (hierarchyWidthPolynomial B r q)*(k+j+1) := by
  let v := fairInputBits B r q
  let H := hierarchyWidthPolynomial B r q
  have hVH : v≤H := by
    have hh := node_le_hierarchy B r q
    unfold publicNodeBits at hh
    omega
  have hu : ∀ u∈(NaturalCapsWords.output x.1).2, |numValue (NaturalCapsWords.grid x.1) u|≤(2^v:Nat) := by
    intro u hum
    have hmem := List.mem_map_of_mem (f := numValue E) hum
    rw [hc] at hmem
    obtain ⟨e,he⟩ := List.mem_ofFn.mp hmem
    rw [hg,← he]
    exact_mod_cast (h.capacity e).mag
  have hlen : NaturalCapsWords.count x.1≤2^v := by
    unfold NaturalCapsWords.count
    rw [hn,hm]
    have hh : j+(k+(k+k))≤2^v := h.edges
    omega
  have hcap := NaturalCapsWords.construction_sparse x.1 v (by rw [hg]; exact h.grid.1) (by rw [hg]; exact h.grid.2) hlen hu
  rw [hn,hm] at hcap
  have hcap' : NaturalCapsWords.work x.1+NaturalCapsWords.capWork (NaturalCapsWords.output x.1)+3≤
      1000*(H+1)*(k+j+1) := hcap.trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1000 (Nat.add_le_add_right hVH 1)))
  have hr := packed_fair_work hrep hk hj hL _ rfl h
  rw [work,fairRequest_eq x _ _ caps ε quality hg hc hs hp]
  unfold publicUnit
  have hsum := Nat.add_le_add hcap' hr
  rw [← Nat.add_mul,Nat.add_comm (1000*(H+1))] at hsum
  exact le_trans (by omega) hsum

end BlockFlow.Impl.CMGGame.LocalFairWords
