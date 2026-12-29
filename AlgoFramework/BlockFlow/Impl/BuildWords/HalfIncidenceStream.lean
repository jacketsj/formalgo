import BlockFlow.Impl.BuildWords.HalfIncidence
import Engine.Library.FlagFilterPairs
import Engine.Library.FlatRuns.CSRTraversal

/-! The physical two-slot fill, zero-flag compaction and tag order agree
with a forward occurrence stream. Original incidences precede all
midpoint rows. This equality does not require valid edge keys. -/

namespace BlockFlow.Impl.BuildWords.HalfIncidence
open Engine Engine.Library Engine.Library.FlatRuns

def origSlot (x : Expanded) (a h : Nat) : Nat × Nat :=
  let v := a/(x.2.1+1)
  let e := a%(x.2.1+1)
  let ends := Coordinates.read x.2.2.1 e
  let side := if h=0 then ends.1 else ends.2
  let t := 2*(e+h*x.2.1)
  (v*cellBase x.1 x.2.1+t*nodes x.1 x.2.1+(x.1+e),if side=v then 0 else 1)

def midSlot (x : Expanded) (e h : Nat) : Nat × Nat :=
  let ends := Coordinates.read x.2.2.1 e
  let side := if h=0 then ends.1 else ends.2
  let t := 2*(e+h*x.2.1)+1
  ((x.1+e)*cellBase x.1 x.2.1+t*nodes x.1 x.2.1+side,0)

def origSlots (x : Expanded) (a : Nat) : List (Nat×Nat) :=
  [origSlot x a 0,origSlot x a 1]

def midSlots (x : Expanded) (e : Nat) : List (Nat×Nat) :=
  [midSlot x e 0,midSlot x e 1]

private theorem slot_div (q h : Nat) (hh : h<2) : (2*q+h)/2=q ∧ (2*q+h)%2=h := by
  rw [Nat.mul_add_div (by decide : 0<2),Nat.mul_add_mod,
    Nat.div_eq_of_lt hh,Nat.mod_eq_of_lt hh,Nat.add_zero]
  exact ⟨rfl,rfl⟩

theorem slot_orig (x : Expanded) (q h : Nat) (hq : q<x.2.2.2.length) (hh : h<2) :
    slot x (2*q+h) = origSlot x (Coordinates.read x.2.2.2 q) h := by
  unfold slot
  rw [(slot_div q h hh).1,(slot_div q h hh).2]
  simp only [hq,if_true,origSlot]

theorem slot_mid (x : Expanded) (e h : Nat) (hh : h<2) :
    slot x (2*(x.2.2.2.length+e)+h) = midSlot x e h := by
  unfold slot
  rw [(slot_div _ h hh).1,(slot_div _ h hh).2]
  simp [midSlot]

def allPairs (x : Expanded) : List (Nat×Nat) := (List.range (slotCount x)).map (slot x)

theorem allPairs_eq (x : Expanded) :
    allPairs x = x.2.2.2.flatMap (origSlots x)++(List.range x.2.1).flatMap (midSlots x) := by
  unfold allPairs slotCount
  rw [CSR.two_slots,List.range_add,List.flatMap_append,List.flatMap_map]
  congr 1
  · calc
      _ = (List.range x.2.2.2.length).flatMap (origSlots x ∘ Coordinates.read x.2.2.2) := by
        apply List.flatMap_congr
        intro i hi
        have hlt := List.mem_range.mp hi
        rw [show 2*i=2*i+0 by simp,slot_orig x i 0 hlt (by decide),slot_orig x i 1 hlt (by decide)]
        rfl
      _ = ((List.range x.2.2.2.length).map (Coordinates.read x.2.2.2)).flatMap (origSlots x) := by
        rw [List.flatMap_map]
        rfl
      _ = _ := by rw [FlatRuns.read_range]
  · apply List.flatMap_congr
    intro e _
    rw [show 2*(x.2.2.2.length+e)=2*(x.2.2.2.length+e)+0 by simp,
      slot_mid x e 0 (by decide),slot_mid x e 1 (by decide)]
    rfl

def present (xs : List (Nat×Nat)) : List Nat :=
  (xs.filter (fun a => decide (a.2=0))).map Prod.fst

def origPresent (x : Expanded) (a : Nat) : List Nat := present (origSlots x a)
def midPresent (x : Expanded) (e : Nat) : List Nat := present (midSlots x e)

theorem filtered_eq (x : Expanded) :
    FlagFilter.output (keys x,flags x) =
      x.2.2.2.flatMap (origPresent x) ++ (List.range x.2.1).flatMap (midPresent x) := by
  have hk : keys x = (allPairs x).map Prod.fst := by simp [keys,allPairs,List.map_map,Function.comp_def]
  have hf : flags x = (allPairs x).map Prod.snd := by simp [flags,allPairs,List.map_map,Function.comp_def]
  rw [hk,hf,FlagFilter.output_pairs,allPairs_eq]
  simp only [List.filter_append,List.map_append,List.filter_flatMap,List.map_flatMap]
  rfl

end BlockFlow.Impl.BuildWords.HalfIncidence
