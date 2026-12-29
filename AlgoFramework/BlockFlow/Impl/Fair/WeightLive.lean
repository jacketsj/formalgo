import BlockFlow.Impl.Fair.WeightStep
import Engine.RationalRegisterLive

/-!
# A uniform live bound for signed row observations

The new weights are observations of a six-register program. A row
holds twelve words during transfer and seven after observation.
The sparse sum guard bounds the first triple even when the input
columns cannot be decoded.
-/

namespace BlockFlow.Impl.Fair.WeightLoop

open Engine Engine.RationalWords MachineKit.Control

variable {M : Nat}

theorem pair_default (hm : 1 < M) :
    SizeOK M (default : Nat × Words × Words) := by
  have hz := RegisterBatch.defaultFits hm
  exact SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (show 0 < M by omega),
    SizeOK.pair_iff.mpr ⟨hz,hz⟩⟩

theorem signs_live (r : RecordInput) (hm : 1 < M) (hn : 12*r.1 < M)
    (hi : SizeOK M r.2.1) (hp : SizeOK M r.2.2) :
    SizeOK M (records r).2 := by
  apply liveMap
  · rw [List.length_range]; omega
  · rw [List.length_range]
    change 9*r.1 < M
    omega
  · intro i
    exact SizeOK.pair_iff.mpr ⟨SizeOK.rowGet hi (RegisterBatch.defaultFits hm),
      (SizeOK.pair_iff.mp (SizeOK.rowGet (i := i) hp (pair_default hm))).2⟩

theorem update_live (x : UpdateWords.Input) (hm : 18 < M) (hn : 12*x.1.2.2.1 < M)
    (hc : Guard.cap x.1.1 < M) (hr : SizeOK M x.2.1) (hs : SizeOK M x.2.2) :
    SizeOK M (UpdateWords.output x).2.2 := by
  let z : UpdateWords.Mid := (SegmentSums.build x.1,x.2)
  let ys := (List.range (UpdateWords.length z)).map (UpdateWords.cell z)
  have hM : 1 < M := by omega
  have hl : UpdateWords.length z = x.1.2.2.1 := rfl
  have ht : SizeOK M ys := by
    apply liveMap
    · rw [List.length_range,hl]; omega
    · rw [List.length_range,hl]
      exact hn
    · intro i
      exact SizeOK.pair_iff.mpr ⟨SegmentSums.live x.1 hc i,
        SizeOK.rowGet hs (SizeOK.pair_iff.mp (UpdateRows.defaultBound hM)).2⟩
  let e := UpdateWords.second (z,ys)
  refine RegisterBatch.live 6 6 UpdateRows.field UpdateRows.observe UpdateRows.instruction e
    UpdateRows.fieldBound UpdateRows.observeBound hc hr ?_ (by omega) hm ?_ ?_
  · exact fun _ => SizeOK.rowGet ht (UpdateRows.defaultBound hM)
  · change x.1.2.2.1 < M
    omega
  · change 7*x.1.2.2.1 < M
    omega

end BlockFlow.Impl.Fair.WeightLoop
