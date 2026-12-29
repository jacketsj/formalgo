import MachineKit.SliceOutput
import MachineKit.Rows

/-! Write a variable slice of packed fixed-width rows. The logical count
is emitted as the header; only the selected encoded fields are scanned. -/
namespace MachineKit.Control
open Formalgo.Lib.IR Layout

/-- A contiguous logical row interval corresponds to a contiguous interval
of the packed payload, including rows of width zero. -/
private theorem packed_interval {R : Type} [Layout R] [Formalgo.Code R Nat] [Flat R]
    (ys : List R) {l r : Nat} (hlr : l ≤ r) (hr : r ≤ ys.length) :
    words ((ys.drop l).take (r - l)) = (r - l) ::
      ((MachineKit.Control.rows ys).2.drop (width (A := R) * l)).take
        (width (A := R) * r - width (A := R) * l) := by
  let pre := ys.take l
  let selected := (ys.drop l).take (r - l)
  let suffix := (ys.drop l).drop (r - l)
  have hl : l ≤ ys.length := hlr.trans hr
  have hpre : pre.length = l := by simp [pre, List.length_take, Nat.min_eq_left hl]
  have hselected : selected.length = r - l := by
    simp only [selected, List.length_take, List.length_drop]
    exact Nat.min_eq_left (by omega)
  have hsplit : ys = pre ++ selected ++ suffix := by
    simp [pre, selected, suffix, List.append_assoc]
  have hpayload : (MachineKit.Control.rows ys).2 = (MachineKit.Control.rows pre).2 ++
      (MachineKit.Control.rows selected).2 ++ (MachineKit.Control.rows suffix).2 := by
    simpa only [MachineKit.Control.rows, List.flatMap_append] using
      congrArg (fun zs => (MachineKit.Control.rows zs).2) hsplit
  have hstart : (MachineKit.Control.rows pre).2.length = width (A := R) * l := by
    rw [length_payload, hpre]
  have hcount : (MachineKit.Control.rows selected).2.length =
      width (A := R) * r - width (A := R) * l := by
    rw [length_payload, hselected, Nat.mul_sub_left_distrib]
  change words selected = _
  rw [words_rows, hselected, ← hstart, hpayload, List.append_assoc, List.drop_append_length,
    hstart, ← hcount, List.take_append_length]

namespace Output
variable {S A B : Type} [Layout S] [Layout A] [Layout B] [Formalgo.Code A Nat]
  [Formalgo.Code B Nat] [Flat A] [Flat B] {limit : Nat}
  {xs : S → List (A × B)} {left right : S → Nat}

/-- A packed row array has a logical length field and a word-array field. -/
private def rowView (array : Field (ready S limit) xs) :
    Field (ready S limit) (fun x => MachineKit.Control.rows (xs x)) where
  pos := array.pos
  block := array.block
  words := array.words
  fits := array.fits
  buffers := array.buffers

/-- Output a slice of packed rows without copying. The width literal is
covered by the static limit. Clamping first ensures that each multiplication
is bounded by the original payload length, even for reversed or large endpoints. -/
def sliceRows (lo : Scalar (ready S limit) left) (hi : Scalar (ready S limit) right)
    (array : Field (ready S limit) xs) (size : width (A := A × B) ≤ limit + 1) :
    Output limit (fun x => ((xs x).drop (left x)).take (right x - left x)) :=
  let view := rowView array
  let logical := view.fst.scalar
  let payload := view.snd
  let start := lo.min logical (fun hr => hr.one)
  let finish := start.max (hi.min logical (fun hr => hr.one)) (fun hr => hr.one)
  let count := finish.subOfLe start (fun _ => le_max_left _ _)
  let stride : Scalar (ready S limit) (fun _ => width (A := A × B)) :=
    Scalar.lit _ (fun hr => hr.literal size)
  let rawStart := stride.mul start (by
    intro W x st hr
    have hcap : (MachineKit.Control.rows (xs x)).2.length < W := payload.size.bound hr
    rw [length_payload] at hcap
    exact (Nat.mul_le_mul_left _ (min_le_right _ _)).trans_lt hcap)
  let rawFinish := stride.mul finish (by
    intro W x st hr
    have hcap : (MachineKit.Control.rows (xs x)).2.length < W := payload.size.bound hr
    rw [length_payload] at hcap
    exact (Nat.mul_le_mul_left _ (max_le (min_le_right _ _) (min_le_right _ _))).trans_lt hcap)
  wordInterval rawStart rawFinish count payload
    (fun _ => Nat.mul_le_mul_left _ (le_max_left _ _))
    (fun x => by
      change width (A := A × B) * max (min (left x) (xs x).length) (min (right x) (xs x).length) ≤
        (MachineKit.Control.rows (xs x)).2.length
      rw [length_payload]
      exact Nat.mul_le_mul_left _ (max_le (min_le_right _ _) (min_le_right _ _)))
    (fun x => by
      rw [clamp_slice]
      exact packed_interval (xs x) (le_max_left _ _) (max_le (min_le_right _ _) (min_le_right _ _)))

end Output
end MachineKit.Control
