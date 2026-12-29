import Engine.Library.ShortcutStoreWords
import MachineKit.RowChanges

/-! Every shortcut store operation uses fixed integer rows.
Erasure, stale-head removal, and amount subtraction never
increase retained magnitudes; insertion increases only the
occupied cursor and the two endpoint degree cells. -/

namespace Engine.Library.ShortcutStoreWords

open Engine MachineKit.Control

variable {M : Nat}

theorem store_parts {s : Store} (h : SizeOK M s) : SizeOK M (used s) ∧ SizeOK M (slots s) ∧ SizeOK M (inHeads s) ∧ SizeOK M (outHeads s) ∧ SizeOK M (degrees s) := by
  obtain ⟨a,h⟩ := SizeOK.pair_iff.mp h
  obtain ⟨b,h⟩ := SizeOK.pair_iff.mp h
  obtain ⟨c,h⟩ := SizeOK.pair_iff.mp h
  obtain ⟨d,e⟩ := SizeOK.pair_iff.mp h
  exact ⟨a,b,c,d,e⟩

theorem store_size {s : Store} (h : SizeOK M (used s)) (a : SizeOK M (slots s)) (b : SizeOK M (inHeads s)) (c : SizeOK M (outHeads s)) (d : SizeOK M (degrees s)) : SizeOK M s :=
  SizeOK.pair_iff.mpr ⟨h,SizeOK.pair_iff.mpr ⟨a,SizeOK.pair_iff.mpr ⟨b,SizeOK.pair_iff.mpr ⟨c,d⟩⟩⟩⟩

theorem read_live (xs : List Nat) (i : Nat) (hm : 1 < M) (h : SizeOK M xs) : SizeOK M (Coordinates.read xs i) := SizeOK.get h (by omega)

theorem slot_live (s : Store) (i : Nat) (hm : 1 < M) (h : SizeOK M s) : SizeOK M (slot s i) := by
  have hzero : SizeOK M (default : Slot) := by change SizeOK M (0,(0,0,0),0,0); simp only [SizeOK.pair_iff,SizeOK.nat_iff]; omega
  unfold slot
  split
  · exact hzero
  · split
    · exact SizeOK.rowGet (store_parts h).2.1 hzero
    · exact hzero

-- Sketch: Two endpoint writes increase the relevant cells
-- by at most two, including the coincident-endpoint case.
theorem incDeg_live (ds : List Nat) (r : Record) (hm : 1 < M) (h : SizeOK M ds) : SizeOK (M+2) (incDeg ds r) := by
  have ht : Coordinates.read ds (tail r) < M := SizeOK.nat_iff.mp (read_live _ _ hm h)
  have hv : SizeOK (M+1) (Coordinates.read ds (tail r)+1) := SizeOK.nat_iff.mpr (by omega)
  let a := ds.set (tail r) (Coordinates.read ds (tail r)+1)
  have ha : SizeOK (M+1) a := SizeOK.set (i := tail r) (h.widen (by omega)) hv
  have hh : Coordinates.read a (head r) < M+1 := SizeOK.nat_iff.mp (read_live _ _ (by omega) ha)
  change SizeOK (M+2) (a.set (head r) (Coordinates.read a (head r)+1))
  exact SizeOK.set (i := head r) (ha.widen (by omega)) (SizeOK.nat_iff.mpr (by omega))

theorem decDeg_live (ds : List Nat) (r : Record) (hm : 1 < M) (h : SizeOK M ds) : SizeOK M (decDeg ds r) := by
  have ht : Coordinates.read ds (tail r) < M := SizeOK.nat_iff.mp (read_live _ _ hm h)
  let a := ds.set (tail r) (Coordinates.read ds (tail r)-1)
  have ha : SizeOK M a := SizeOK.set (i := tail r) h (SizeOK.nat_iff.mpr (by omega))
  have hh : Coordinates.read a (head r) < M := SizeOK.nat_iff.mp (read_live _ _ hm ha)
  change SizeOK M (a.set (head r) (Coordinates.read a (head r)-1))
  exact SizeOK.set (i := head r) ha (SizeOK.nat_iff.mpr (by omega))

-- Sketch: The new row carries only the supplied record,
-- a live bit and two old adjacency heads. All arrays keep
-- their previous length. The degree bound includes both writes.
theorem insert_live (s : Store) (r : Record) (hm : 1 < M) (h : SizeOK M s) (hr : SizeOK M r) : SizeOK (M+2) (insert s r) := by
  obtain ⟨hu,hs,hi,ho,hd⟩ := store_parts h
  have hu' : used s < M := SizeOK.nat_iff.mp hu
  have hc : SizeOK (M+2) (used s+1) := SizeOK.nat_iff.mpr (by omega)
  have hrow : SizeOK M (1,r,inHead s (head r),outHead s (tail r)) :=
    SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr hm,SizeOK.pair_iff.mpr ⟨hr,SizeOK.pair_iff.mpr ⟨read_live _ _ hm hi,read_live _ _ hm ho⟩⟩⟩
  unfold insert
  split
  · apply store_size hc
    · exact SizeOK.rowSet (i := used s) (hs.widen (by omega)) (hrow.widen (by omega))
    · exact SizeOK.set (i := head r) (hi.widen (by omega)) hc
    · exact SizeOK.set (i := tail r) (ho.widen (by omega)) hc
    · exact incDeg_live _ _ hm hd
  · exact h.widen (by omega)

-- Sketch: Only the flag is lowered and the two degree cells
-- are decremented. The old node and both links remain bounded.
theorem erase_live (s : Store) (i : Nat) (hm : 1 < M) (h : SizeOK M s) : SizeOK M (erase s i) := by
  obtain ⟨hu,hs,hi,ho,hd⟩ := store_parts h
  have hr := (SizeOK.pair_iff.mp (slot_live s i hm h)).2
  unfold erase
  dsimp only
  split
  · apply store_size (s := (used s,(slots s).set (i-1) (0,(slot s i).2),inHeads s,outHeads s,decDeg (degrees s) (slot s i).2.1)) hu _ hi ho (decDeg_live _ _ hm hd)
    exact SizeOK.rowSet (i := i-1) hs (SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega),hr⟩)
  · exact h

theorem skipIn_live (s : Store) (v : Nat) (hm : 1 < M) (h : SizeOK M s) : SizeOK M (skipIn s v) := by
  obtain ⟨hu,hs,hi,ho,hd⟩ := store_parts h
  have hl := (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (slot_live s (inHead s v) hm h)).2).2).1
  exact store_size hu hs (SizeOK.set hi hl) ho hd

theorem skipOut_live (s : Store) (v : Nat) (hm : 1 < M) (h : SizeOK M s) : SizeOK M (skipOut s v) := by
  obtain ⟨hu,hs,hi,ho,hd⟩ := store_parts h
  have hl := (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (slot_live s (outHead s v) hm h)).2).2).2
  exact store_size hu hs hi (SizeOK.set ho hl) hd

-- Sketch: Each splice erases two records before inserting
-- at most two replacements. Their endpoints and amounts
-- already fit the old bound, and amounts only decrease.
theorem splice_live (s : Store) (i j : Nat) (hm : 1 < M) (h : SizeOK M s) : SizeOK (M+4) (splice s i j) := by
  let a := (slot s i).2.1
  let b := (slot s j).2.1
  let t := erase (erase s i) j
  have ha : SizeOK M a := (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (slot_live s i hm h)).2).1
  have hb : SizeOK M b := (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (slot_live s j hm h)).2).1
  obtain ⟨hat,ha'⟩ := SizeOK.pair_iff.mp ha
  obtain ⟨hah,haq⟩ := SizeOK.pair_iff.mp ha'
  obtain ⟨hbt,hb'⟩ := SizeOK.pair_iff.mp hb
  obtain ⟨hbh,hbq⟩ := SizeOK.pair_iff.mp hb'
  have ht := erase_live _ j hm (erase_live s i hm h)
  have hjoin (q : Nat) (hq : SizeOK M q) : SizeOK (M+2) (insertJoin t a b q) := by
    unfold insertJoin
    split
    · exact ht.widen (by omega)
    · exact insert_live t _ hm ht (SizeOK.pair_iff.mpr ⟨hat,SizeOK.pair_iff.mpr ⟨hbh,hq⟩⟩)
  have hsub₁ : SizeOK M (tail a,head a,amount a-amount b) := by
    have haq' : amount a < M := SizeOK.nat_iff.mp haq
    exact SizeOK.pair_iff.mpr ⟨hat,SizeOK.pair_iff.mpr ⟨hah,SizeOK.nat_iff.mpr (by omega)⟩⟩
  have hsub₂ : SizeOK M (tail b,head b,amount b-amount a) := by
    have hbq' : amount b < M := SizeOK.nat_iff.mp hbq
    exact SizeOK.pair_iff.mpr ⟨hbt,SizeOK.pair_iff.mpr ⟨hbh,SizeOK.nat_iff.mpr (by omega)⟩⟩
  unfold splice
  dsimp only
  split
  · split
    · exact (hjoin _ haq).widen (by omega)
    · exact insert_live (M := M+2) _ _ (by omega) (hjoin _ haq) (hsub₂.widen (by omega))
  · exact insert_live (M := M+2) _ _ (by omega) (hjoin _ hbq) (hsub₁.widen (by omega))

end Engine.Library.ShortcutStoreWords
