import Engine.Library.HeapQueueWords
import MachineKit.RowChanges

/-! A bounded-size row argument for arbitrary heap inputs.
The descent copies only existing labels and addresses. Each
unwind increases a rank and the occupied cursor by at most
one. Thus padding both traversals yields affine size growth,
independent of the validity of the input tree. -/

namespace Engine.Library.HeapWords

open Engine MachineKit.Control

variable {M : Nat}

-- Sketch: Each guarded read returns either a stored row or
-- the fixed zero dummy row. No pointer interpretation is
-- needed to bound its scalar fields.
theorem read_live (a : Arena) (h : Nat) (hm : 1 < M) (ha : SizeOK M a) : SizeOK M (read a h) := by
  have hz : SizeOK M (((0,(0,0)),0,0) : Node) := by simp only [SizeOK.pair_iff,SizeOK.nat_iff]; omega
  unfold read
  split
  · exact hz
  · split
    · exact SizeOK.rowGet (SizeOK.pair_iff.mp ha).2 hz
    · exact hz

-- Sketch: The next address and occupied count each increase
-- by one. Fixed-width row replacement retains the allocation.
theorem allocate_live (a : Arena) (r : Node) (hm : 1 < M) (ha : SizeOK M a) (hr : SizeOK (M+1) r) :
    SizeOK (M+1) (allocate a r) := by
  obtain ⟨hu,hrows⟩ := SizeOK.pair_iff.mp ha
  have hu' : SizeOK (M+1) (a.1+1) := by rw [SizeOK.nat_iff] at hu ⊢; omega
  unfold allocate
  split
  · exact SizeOK.pair_iff.mpr ⟨hu',SizeOK.pair_iff.mpr ⟨hu',SizeOK.rowSet (hrows.widen (by omega)) hr⟩⟩
  · exact SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega),ha.widen (by omega)⟩

-- Sketch: A descent copies child references and the selected
-- frame. Only its frame count can increase, by one.
theorem down_live (z : Down) (i : Nat) (hm : 1 < M) (h : SizeOK M z) : SizeOK (M+1) (downStep z i) := by
  let x := z.1
  obtain ⟨hx,hct⟩ := SizeOK.pair_iff.mp h
  obtain ⟨hd,hx⟩ := SizeOK.pair_iff.mp hx
  obtain ⟨hl,hx⟩ := SizeOK.pair_iff.mp hx
  obtain ⟨hr,hx⟩ := SizeOK.pair_iff.mp hx
  obtain ⟨ha,hf⟩ := SizeOK.pair_iff.mp hx
  have hv₁ := read_live (arena x) (left x) hm ha
  have hv₂ := read_live (arena x) (right x) hm ha
  have hcount : SizeOK (M+1) (z.2+1) := by rw [SizeOK.nat_iff] at hct ⊢; omega
  obtain ⟨ht₁,hs₁⟩ := SizeOK.pair_iff.mp hv₁
  obtain ⟨_,hitem₁⟩ := SizeOK.pair_iff.mp ht₁
  obtain ⟨hleft₁,hright₁⟩ := SizeOK.pair_iff.mp hs₁
  obtain ⟨ht₂,hs₂⟩ := SizeOK.pair_iff.mp hv₂
  obtain ⟨_,hitem₂⟩ := SizeOK.pair_iff.mp ht₂
  obtain ⟨hleft₂,hright₂⟩ := SizeOK.pair_iff.mp hs₂
  have hf₁ := SizeOK.rowSet (i := z.2) hf (SizeOK.pair_iff.mpr ⟨hitem₁,hleft₁⟩)
  have hf₂ := SizeOK.rowSet (i := z.2) hf (SizeOK.pair_iff.mpr ⟨hitem₂,hleft₂⟩)
  have hnext₁ : SizeOK M (depth x,(read (arena x) (left x)).2.2,right x,arena x,(frames x).set z.2 ((read (arena x) (left x)).1.2,(read (arena x) (left x)).2.1)) :=
    SizeOK.pair_iff.mpr ⟨hd,SizeOK.pair_iff.mpr ⟨hright₁,SizeOK.pair_iff.mpr ⟨hr,SizeOK.pair_iff.mpr ⟨ha,hf₁⟩⟩⟩⟩
  have hnext₂ : SizeOK M (depth x,left x,(read (arena x) (right x)).2.2,arena x,(frames x).set z.2 ((read (arena x) (right x)).1.2,(read (arena x) (right x)).2.1)) :=
    SizeOK.pair_iff.mpr ⟨hd,SizeOK.pair_iff.mpr ⟨hl,SizeOK.pair_iff.mpr ⟨hright₂,SizeOK.pair_iff.mpr ⟨ha,hf₂⟩⟩⟩⟩
  unfold downStep
  dsimp only
  split_ifs
  · exact h.widen (by omega)
  · exact h.widen (by omega)
  · exact SizeOK.pair_iff.mpr ⟨hnext₁.widen (by omega),hcount⟩
  · exact SizeOK.pair_iff.mpr ⟨hnext₂.widen (by omega),hcount⟩
  · exact h.widen (by omega)

-- Sketch: Preparing the unwind retains one old root,
-- the unchanged arena and frame array, and the saved count.
theorem base_live (z : Down) (h : SizeOK M z) : SizeOK M (base z) := by
  obtain ⟨hx,hc⟩ := SizeOK.pair_iff.mp h
  obtain ⟨_,hx⟩ := SizeOK.pair_iff.mp hx
  obtain ⟨hl,hx⟩ := SizeOK.pair_iff.mp hx
  obtain ⟨hr,hx⟩ := SizeOK.pair_iff.mp hx
  obtain ⟨ha,hf⟩ := SizeOK.pair_iff.mp hx
  unfold base
  refine SizeOK.pair_iff.mpr ⟨?_,SizeOK.pair_iff.mpr ⟨ha,SizeOK.pair_iff.mpr ⟨hf,hc⟩⟩⟩
  split <;> assumption

-- Sketch: The reconstructed node takes one copied label,
-- two existing child references and one plus a child rank.
-- It and the occupied arena cursor fit the affine cap.
theorem up_live (z : Up) (i : Nat) (hm : 1 < M) (h : SizeOK M z) : SizeOK (M+1) (upStep z i) := by
  obtain ⟨hr,hrest⟩ := SizeOK.pair_iff.mp h
  obtain ⟨ha,hrest⟩ := SizeOK.pair_iff.mp hrest
  obtain ⟨hf,hcount⟩ := SizeOK.pair_iff.mp hrest
  let f := Coordinates.read z.2.2.1 (z.2.2.2-1)
  have hzero : SizeOK M (((0,0),0) : Frame) := by simp only [SizeOK.pair_iff,SizeOK.nat_iff]; omega
  have hframe : SizeOK M f := SizeOK.rowGet hf hzero
  obtain ⟨hitem,hleft⟩ := SizeOK.pair_iff.mp hframe
  have hrl : SizeOK M ((read z.2.1 f.2).1.1) := (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (read_live z.2.1 f.2 hm ha)).1).1
  have hrr : SizeOK M ((read z.2.1 z.1).1.1) := (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (read_live z.2.1 z.1 hm ha)).1).1
  have hrl' : SizeOK (M+1) ((read z.2.1 f.2).1.1+1) := by have h : (read z.2.1 f.2).1.1 < M := SizeOK.nat_iff.mp hrl; exact SizeOK.nat_iff.mpr (by omega)
  have hrr' : SizeOK (M+1) ((read z.2.1 z.1).1.1+1) := by have h : (read z.2.1 z.1).1.1 < M := SizeOK.nat_iff.mp hrr; exact SizeOK.nat_iff.mpr (by omega)
  have hrow₁ : SizeOK (M+1) (((read z.2.1 z.1).1.1+1,f.1),f.2,z.1) :=
    SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨hrr',hitem.widen (by omega)⟩,SizeOK.pair_iff.mpr ⟨hleft.widen (by omega),hr.widen (by omega)⟩⟩
  have hrow₂ : SizeOK (M+1) (((read z.2.1 f.2).1.1+1,f.1),z.1,f.2) :=
    SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨hrl',hitem.widen (by omega)⟩,SizeOK.pair_iff.mpr ⟨hr.widen (by omega),hleft.widen (by omega)⟩⟩
  have hc : SizeOK (M+1) (z.2.2.2-1) := by have h : z.2.2.2 < M := SizeOK.nat_iff.mp hcount; exact SizeOK.nat_iff.mpr (by omega)
  unfold upStep
  dsimp only
  split
  · exact h.widen (by omega)
  · split
    · obtain ⟨h₁,h₂⟩ := SizeOK.pair_iff.mp (allocate_live z.2.1 _ hm ha hrow₁)
      exact SizeOK.pair_iff.mpr ⟨h₁,SizeOK.pair_iff.mpr ⟨h₂,SizeOK.pair_iff.mpr ⟨hf.widen (by omega),hc⟩⟩⟩
    · obtain ⟨h₁,h₂⟩ := SizeOK.pair_iff.mp (allocate_live z.2.1 _ hm ha hrow₂)
      exact SizeOK.pair_iff.mpr ⟨h₁,SizeOK.pair_iff.mpr ⟨h₂,SizeOK.pair_iff.mpr ⟨hf.widen (by omega),hc⟩⟩⟩

-- Sketch: Both indexed passes retain the supplied depth,
-- and each of their updates increases the live bound by at
-- most one. The saved comparison count fits the same bound.
theorem descended_depth (x : Input) : depth (descended x).1 = depth x := by
  have h (i : Nat) : depth ((List.range i).foldl downStep (x,0)).1 = depth x := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      have hstep (z : Down) : depth (downStep z i).1 = depth z.1 := by unfold downStep; dsimp only; split_ifs <;> rfl
      rw [hstep,ih]
  exact h _

theorem counted_live (x : Input) (hm : 1 < M) (h : SizeOK M x) : SizeOK (M+2*depth x) (counted x) := by
  have hd (i : Nat) : SizeOK (M+i) ((List.range i).foldl downStep (x,0)) := by
    induction i with
    | zero => exact SizeOK.pair_iff.mpr ⟨h,SizeOK.nat_iff.mpr (by omega)⟩
    | succ i ih =>
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact down_live (M := M+i) _ _ (by omega) ih
  have hz : SizeOK (M+depth x) (descended x) := hd _
  have hb := base_live _ hz
  have hu (i : Nat) : SizeOK (M+depth x+i) ((List.range i).foldl upStep (base (descended x))) := by
    induction i with
    | zero => exact hb
    | succ i ih =>
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact up_live (M := M+depth x+i) _ _ (by omega) ih
  have hw : SizeOK (M+2*depth x) (unwound (descended x)) := by
    unfold unwound; rw [descended_depth]; exact (hu _).widen (by omega)
  obtain ⟨hroot,hrest⟩ := SizeOK.pair_iff.mp hw
  obtain ⟨ha,hrest⟩ := SizeOK.pair_iff.mp hrest
  obtain ⟨hf,_⟩ := SizeOK.pair_iff.mp hrest
  exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨hroot,SizeOK.pair_iff.mpr ⟨ha,hf⟩⟩,(SizeOK.pair_iff.mp hz).2.widen (by omega)⟩

end Engine.Library.HeapWords
