import Engine.RationalSegmentSumsWord

/-!
# Growth of the sparse charge under changes of input layout

Only the number of segments, physical index length and arithmetic
cap enter the coarse polynomial bound. The execution budget still
uses the precise sum of clamped segment lengths.
-/

namespace Engine.RationalWords.SegmentSums
open Formalgo MachineKit.Control

def coarse (cap count volume : Nat) :=
  count+1 + (count*volume*(Guard.work (cap,0,zero,zero)+4) +
    count*(Guard.work (cap,0,zero,zero)+8)+3)

theorem work_coarse (x : Env) : work x ≤ coarse x.1 x.2.2.1 x.2.1.2.length := by
  unfold work RowBatch.buildWork coarse
  rw [RowBatch.work_eq]
  have h := RowBatch.volume_le size view (RowBatch.allocated x) x.2.1.2.length
    (fun _ => (Nat.min_le_right _ _).trans (Nat.sub_le _ _))
  exact Nat.add_le_add le_rfl (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_right _ h) le_rfl) le_rfl)

theorem projected {A : Type} [Code A Nat] (f : A → Env)
    [Growth (fun x => (f x).1)] [Growth (fun x => (f x).2.2.1)]
    [Growth (fun x => (f x).2.1.2.length)] :
    Growth (fun x => work (f x)) := by
  haveI : Growth (fun x => coarse (f x).1 (f x).2.2.1 (f x).2.1.2.length) := by
    unfold coarse Guard.work Guard.cap
    dsimp only
    infer_instance
  exact Growth.of_le fun x => work_coarse (f x)

end Engine.RationalWords.SegmentSums
