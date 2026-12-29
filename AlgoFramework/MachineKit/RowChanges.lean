import MachineKit.Changes
import MachineKit.Rows

/-! Size changes of fixed-width row storage. Both the number of rows
and the packed payload fit the cap, and replacing a row preserves the
payload length. -/
namespace MachineKit.Control
open Layout

/-- The live-size description of a list of fixed-width rows. The
natural-word layout and the packed product layout satisfy this law. -/
class Layout.RowForm (R : Type) [Layout R] [Layout (List R)] : Prop where
  size_iff : ∀ {n : Nat} {xs : List R}, SizeOK n xs ↔
    xs.length < n ∧ width (A := R) * xs.length < n ∧ ∀ x ∈ xs, SizeOK n x

namespace Layout.RowForm

instance nat : RowForm Nat where
  size_iff := by
    intro n xs
    constructor
    · intro h
      obtain ⟨hlen, hv⟩ := SizeOK.list_iff.mp h
      refine ⟨hlen, ?_, fun x hx => SizeOK.nat_iff.mpr (hv x hx)⟩
      change 1 * xs.length < n
      simpa only [Nat.one_mul] using hlen
    · intro h
      exact SizeOK.list_iff.mpr ⟨h.1, fun x hx => SizeOK.nat_iff.mp (h.2.2 x hx)⟩

instance pair {B C : Type} [Layout B] [Layout C]
    [Formalgo.Code B Nat] [Formalgo.Code C Nat] [Flat B] [Flat C] : RowForm (B × C) where
  size_iff := by
    intro n xs
    have encoded : SizeOK n xs ↔ SizeOK n (MachineKit.Control.rows xs) :=
      ⟨fun h => ⟨h.fits, h.bounded⟩, fun h => ⟨h.fits, h.bounded⟩⟩
    rw [encoded, SizeOK.pair_iff, SizeOK.nat_iff, SizeOK.list_iff, length_payload]
    constructor
    · rintro ⟨hlen, hpayload, hvals⟩
      refine ⟨hlen, hpayload, fun x hx => ⟨?_, ?_⟩⟩
      · intro v hv
        apply hvals v
        have eq : fields x = words x := Flat.encode x
        exact List.mem_flatMap.mpr ⟨x, hx, by rwa [← eq]⟩
      · rw [Flat.empty]
        simp [Bounded]
    · rintro ⟨hlen, hpayload, hrow⟩
      refine ⟨hlen, hpayload, ?_⟩
      intro v hv
      obtain ⟨x, hx, hw⟩ := List.mem_flatMap.mp hv
      have eq : fields x = words x := Flat.encode x
      exact (hrow x hx).fits v (by rwa [eq])

end Layout.RowForm

namespace SizeOK

variable {R : Type} [Layout R] [Layout (List R)] [RowForm R]
  {n : Nat} {xs : List R} {i : Nat} {v : R}

theorem rowSize (h : SizeOK n xs) : SizeOK n xs.length :=
  nat_iff.mpr (RowForm.size_iff.mp h).1

theorem rowGet (h : SizeOK n xs) (hv : SizeOK n v) : SizeOK n ((xs[i]?).getD v) := by
  by_cases hi : i < xs.length
  · rw [List.getElem?_eq_getElem hi, Option.getD_some]
    exact (RowForm.size_iff.mp h).2.2 _ (List.getElem_mem hi)
  · simpa [List.getElem?_eq_none (Nat.le_of_not_gt hi)] using hv

theorem rowSet (h : SizeOK n xs) (hv : SizeOK n v) : SizeOK n (xs.set i v) := by
  obtain ⟨hlen, hpayload, hrow⟩ := RowForm.size_iff.mp h
  refine RowForm.size_iff.mpr ⟨by simpa using hlen, by simpa using hpayload, ?_⟩
  intro w hw
  rcases List.mem_or_eq_of_mem_set hw with hm | rfl
  · exact hrow w hm
  · exact hv

end SizeOK

variable {A B C R : Type} [Layout A] {u : A → A}

namespace FixedBound

def fst [Layout B] [Layout C] {f : A → B × C} (a : FixedBound u f) :
    FixedBound u (fun x => (f x).1) where
  bound := a.bound
  sound hm h := (SizeOK.pair_iff.mp (a.sound hm h)).1

def snd [Layout B] [Layout C] {f : A → B × C} (a : FixedBound u f) :
    FixedBound u (fun x => (f x).2) where
  bound := a.bound
  sound hm h := (SizeOK.pair_iff.mp (a.sound hm h)).2

variable [Layout R] [Layout (List R)] [RowForm R]

def rowSize {f : A → List R} (a : FixedBound u f) :
    FixedBound u (fun x => (f x).length) where
  bound := a.bound
  sound hm h := SizeOK.rowSize (a.sound hm h)

def rowGet {f : A → List R} {v : A → R} (a : FixedBound u f) (i : A → Nat)
    (b : FixedBound u v) : FixedBound u (fun x => ((f x)[i x]?).getD (v x)) where
  bound := a.bound.join b.bound
  sound hm h := by
    obtain ⟨hf, hv⟩ := SizeOK.pair_iff.mp ((a.pair b).sound hm h)
    exact SizeOK.rowGet hf hv

def rowSet {f : A → List R} {v : A → R} (a : FixedBound u f) (i : A → Nat)
    (b : FixedBound u v) : FixedBound u (fun x => (f x).set (i x) (v x)) where
  bound := a.bound.join b.bound
  sound hm h := by
    obtain ⟨hf, hv⟩ := SizeOK.pair_iff.mp ((a.pair b).sound hm h)
    exact SizeOK.rowSet hf hv

end FixedBound

namespace Change

def fst [Layout B] [Layout C] {f : A → B × C} (a : Change u f) :
    Change u (fun x => (f x).1) where
  delta := a.delta
  sound hm hle hs h := (SizeOK.pair_iff.mp (a.sound hm hle hs h)).1

def snd [Layout B] [Layout C] {f : A → B × C} (a : Change u f) :
    Change u (fun x => (f x).2) where
  delta := a.delta
  sound hm hle hs h := (SizeOK.pair_iff.mp (a.sound hm hle hs h)).2

variable [Layout R] [Layout (List R)] [RowForm R]

def rowSize {f : A → List R} (a : Change u f) : Change u (fun x => (f x).length) where
  delta := a.delta
  sound hm hle hs h := SizeOK.rowSize (a.sound hm hle hs h)

def rowGet {f : A → List R} {v : A → R} (a : Change u f) (i : A → Nat)
    (b : Change u v) : Change u (fun x => ((f x)[i x]?).getD (v x)) where
  delta := a.delta.join b.delta
  sound hm hle hs h := by
    obtain ⟨hf, hv⟩ := SizeOK.pair_iff.mp ((a.pair b).sound hm hle hs h)
    exact SizeOK.rowGet hf hv

def rowSet {f : A → List R} {v : A → R} (a : Change u f) (i : A → Nat)
    (b : Change u v) : Change u (fun x => (f x).set (i x) (v x)) where
  delta := a.delta.join b.delta
  sound hm hle hs h := by
    obtain ⟨hf, hv⟩ := SizeOK.pair_iff.mp ((a.pair b).sound hm hle hs h)
    exact SizeOK.rowSet hf hv

end Change
end MachineKit.Control
