import Engine.RationalLiveTables
import Engine.RationalRegisterBatchWord

/-!
# Fixed-width observations from a register batch

Only the immutable frame fields and the observed registers need to
fit the live bound. The scratch tape is local to the batch.
-/

namespace Engine.RationalWords.RegisterBatch
open MachineKit.Control

variable {P R B : Type} [Inhabited R] [Layout P] [Layout R] [Layout B]
  [Inhabited B] [Layout (List B)] [Layout.RowForm B]
variable (nt nr : Nat) (field : P → R → Nat → Words) (observe : Registers.Acc → B)
    (instruction : Nat → Registers.Instruction)

-- Sketch: Each row starts from a fresh list of selected operands.
-- The register bank preserves its bound, so its observation does too.
theorem live {M : Nat} (x : Env P R)
    (hf : FieldBound field) (ho : ObservationBound observe)
    (hc : Guard.cap x.1 < M) (hp : SizeOK M x.2.1)
    (hr : ∀ i, SizeOK M (header x i))
    (hn : nr < M) (hw : 3 * nr < M)
    (hl : x.2.2.1 < M) (hb : Layout.width (A := B) * x.2.2.1 < M) :
    SizeOK M (build nt nr field observe instruction x).2.2 := by
  have hm : 1 < M := (le_max_left _ _).trans_lt hc
  rw [build_rows]
  refine liveMap (by simpa using hl) (by simpa using hb) fun i => ?_
  unfold rowResult
  apply ho hm
  apply Registers.output_size _ hc
  refine SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr hm,?_⟩
  apply liveMap
  · simpa using hn
  · rw [List.length_range]
    exact hw
  · exact hf hm hp (hr i)

end Engine.RationalWords.RegisterBatch
