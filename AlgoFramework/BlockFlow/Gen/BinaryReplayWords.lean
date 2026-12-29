import BlockFlow.Gen.BinaryReplayCursor
import BlockFlow.MaxFlow.Check.Spec
import BlockFlow.MaxFlow.Driver.Threshold
import BlockFlow.Impl.Finite.OuterDigits
import Engine.Tabulate

/-! Copy exactly the requested contiguous digit segment from
one retained raw tape. Each requested entry reads its single
index (default zero on a short tape), and reduces the raw word
modulo two to agree with the indexed replay interpreter. -/

namespace BlockFlow.Gen.BinaryReplay.TapeWords
open Engine Engine.Library BlockFlow.MaxFlow.Input MachineKit.Control

abbrev Input := List ℕ × ℕ × ℕ

def output (x : Input) : List ℕ := (List.range x.2.2).map
  (fun j => (Coordinates.read x.1 (x.2.1+j))%2)

def plan : Algorithm (fun x : Input => (x,output x)) :=
  Algorithm.fillRows (fun x : Input => x.2.2) (fun x j => (Coordinates.read x.1 (x.2.1+j))%2)

-- Sketch: A single allocated array has one bounded scalar
-- action per requested digit.
theorem plan_cost (x : Input) : plan.cost x=3*x.2.2+4 := by
  change x.2.2+1+(2*x.2.2+3)=_
  omega

/-- A fixed draw consumes its entire declared digit count,
including padding when the original tape was short. -/
-- Sketch: Induct over the original repeatDraw program and
-- unfold indexed playback on the one bit query.
theorem repeat_source (xs : List ℕ) (i k : ℕ) :
    BinaryReplay.run xs (repeatDraw drawDigit k) i =
      ((List.range k).map (fun j => BinaryReplay.read xs (i+j)),i+k) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [repeatDraw,BinaryReplay.run_bind]
    change BinaryReplay.run xs (repeatDraw drawDigit k >>= fun ys =>
      pure (BinaryReplay.read xs i::ys)) (i+1)=_
    rw [BinaryReplay.run_bind,ih]
    change (BinaryReplay.read xs i :: (List.range k).map (fun j => BinaryReplay.read xs (i+1+j)),i+1+k)=_
    rw [List.range_succ_eq_map,List.map_cons,List.map_map]
    apply Prod.ext
    · simp [Function.comp_def,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    · omega

/-- The materialized raw digit words and updated offset are
exactly the original source's fixed-length draw. -/
-- Sketch: Each digit's natural encoding is the same modulo
-- two operation on the total indexed lookup.
theorem source_output (xs : List ℕ) (i k : ℕ) :
    output (xs,i,k)=(BinaryReplay.run xs (repeatDraw drawDigit k) i).1.map Fin.val := by
  rw [repeat_source]
  unfold output
  rw [List.map_map]
  rfl

theorem source_offset (xs : List ℕ) (i k : ℕ) :
    (BinaryReplay.run xs (repeatDraw drawDigit k) i).2=i+k := by rw [repeat_source]

end BlockFlow.Gen.BinaryReplay.TapeWords
