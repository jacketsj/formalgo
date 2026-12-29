import BlockFlow.Impl.BuildWords.CoefficientTape
import Engine.RationalRegisterBatchWord

/-! The coefficient and f0 batch uses one immutable scalar denominator,
one fixed instruction tape, one reused scratch register bank and a
single result table. Each source row contains only the remaining
original coefficient fields. -/

namespace BlockFlow.Impl.BuildWords.CoefficientBatch
open Engine.RationalWords MachineKit.Control

abbrev Row := Words × Words × Words × Words × Words × Words × Words × Words
abbrev Env := RegisterBatch.Env Words Row
abbrev Output := RegisterBatch.Input Words Row CoefficientTape.Result

def combine (d : Words) (r : Row) : CoefficientTape.Fields := (r.1,d,r.2)

def field (d : Words) (r : Row) (i : Nat) : Words := CoefficientTape.register (0,combine d r) i

def observe (a : Registers.Acc) : CoefficientTape.Result :=
  (a.1,Engine.Coordinates.read a.2 9,Engine.Coordinates.read a.2 14,
    Engine.Coordinates.read a.2 15,Engine.Coordinates.read a.2 18)

def build (x : Env) : Output := RegisterBatch.build 10 19 field observe CoefficientTape.instruction x

def work (x : Env) : Nat := RegisterBatch.buildWork 10 19 x

def plan : Engine.Algorithm build := RegisterBatch.buildPlan 10 19 field observe CoefficientTape.instruction

private theorem zeroSize {M : Nat} (hM : 1 < M) : SizeOK M zero :=
  SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega),
    SizeOK.nat_iff.mpr (by omega)⟩,SizeOK.nat_iff.mpr hM⟩

private theorem defaultWordSize {M : Nat} (hM : 1 < M) : SizeOK M (default : Words) := by
  change SizeOK M (((0,0),0) : Words)
  exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega),
    SizeOK.nat_iff.mpr (by omega)⟩,SizeOK.nat_iff.mpr (by omega)⟩

theorem fieldBound : RegisterBatch.FieldBound field := by
  intro M d r hM hd hr i
  obtain ⟨h₀, hr⟩ := SizeOK.pair_iff.mp hr
  obtain ⟨h₂, hr⟩ := SizeOK.pair_iff.mp hr
  obtain ⟨h₃, hr⟩ := SizeOK.pair_iff.mp hr
  obtain ⟨h₄, hr⟩ := SizeOK.pair_iff.mp hr
  obtain ⟨h₅, hr⟩ := SizeOK.pair_iff.mp hr
  obtain ⟨h₆, hr⟩ := SizeOK.pair_iff.mp hr
  obtain ⟨h₇, h₈⟩ := SizeOK.pair_iff.mp hr
  unfold field CoefficientTape.register combine
  dsimp only
  split
  · exact h₀
  split
  · exact hd
  split
  · exact h₂
  split
  · exact h₃
  split
  · exact h₄
  split
  · exact h₅
  split
  · exact h₆
  split
  · exact h₇
  split
  · exact h₈
  · exact zeroSize hM

theorem observeBound : RegisterBatch.ObservationBound observe := by
  intro M a hM ha
  obtain ⟨hf,hr⟩ := SizeOK.pair_iff.mp ha
  have hs (i : Nat) : SizeOK M (Engine.Coordinates.read a.2 i) :=
    SizeOK.rowGet hr (defaultWordSize hM)
  exact SizeOK.pair_iff.mpr ⟨hf,SizeOK.pair_iff.mpr ⟨hs 9,
    SizeOK.pair_iff.mpr ⟨hs 14,SizeOK.pair_iff.mpr ⟨hs 15,hs 18⟩⟩⟩⟩

theorem defaultBound : RegisterBatch.DefaultBound (R := Row) := by
  intro M hM
  have hz := defaultWordSize hM
  exact SizeOK.pair_iff.mpr ⟨hz,SizeOK.pair_iff.mpr ⟨hz,SizeOK.pair_iff.mpr ⟨hz,
    SizeOK.pair_iff.mpr ⟨hz,SizeOK.pair_iff.mpr ⟨hz,SizeOK.pair_iff.mpr ⟨hz,
      SizeOK.pair_iff.mpr ⟨hz,hz⟩⟩⟩⟩⟩⟩⟩

end BlockFlow.Impl.BuildWords.CoefficientBatch
