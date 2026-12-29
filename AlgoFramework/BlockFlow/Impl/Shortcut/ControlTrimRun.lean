import BlockFlow.Impl.Shortcut.ControlLocalPhase
import Mathlib.Logic.Function.Iterate

/-! A whole logical stale-prefix cleanup is executed by
the exact number of consecutive physical microsteps. Each
microstep tests one allocated dead head, and no padded scan
of unrelated incidence entries occurs. -/

namespace BlockFlow.Impl.Shortcut.StoreWords

open Engine Engine.Library Engine.Library.ShortcutControlWords Engine.Library.ShortcutStoreWords

-- Sketch: Skipping a stack link leaves the selected degree
-- unchanged, even while iterating over a long stale prefix.
theorem iterate_skip_degree (s : Store) (dir : Bool) (v w j : Nat) :
    degree ((skip · dir v)^[j] s) w = degree s w := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',skip_degree,ih]

-- Sketch: Outgoing stale cleanup cannot change the live
-- incoming head or any underlying allocated slot row.
theorem iterate_skip_out_in (s : Store) (v w j : Nat) : inHead ((skipOut · v)^[j] s) w = inHead s w := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',skip_out_in,ih]

theorem iterate_skip_out_slot (s : Store) (v h j : Nat) : slot ((skipOut · v)^[j] s) h = slot s h := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',skip_out_slot,ih]

-- Sketch: Induct over the stated number of skipped entries.
-- The exact dead-head test is the next physical branch, and
-- its updated state has the simple local-frame representation.
theorem trim_in_steps (x : WordState) (j : Nat) (hp : phase x=2) (hf : flag x=0)
    (hc : notificationCursor x=0) (hd : 0 < degree (store x) (vertex x))
    (hdead : ∀ i < j, let s := (skipIn · (vertex x))^[i] (store x);
      0 < inHead s (vertex x) ∧ (slot s (inHead s (vertex x))).1 = 0) :
    reverseStep^[j] x = localFrame x j ((skipIn · (vertex x))^[j] (store x)) := by
  induction j with
  | zero => exact (localFrame_zero x hp hf hc).symm
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih (fun i hi => hdead i (by omega))]
    let s := (skipIn · (vertex x))^[j] (store x)
    obtain ⟨hh,hl⟩ := hdead j (Nat.lt_succ_self _)
    have hd' : 0 < degree s (vertex x) := by
      change 0 < degree ((skip · true (vertex x))^[j] (store x)) (vertex x)
      rw [iterate_skip_degree]; exact hd
    rw [step_skipIn (localFrame x j s) rfl hd' hh.ne' hl,skipIn_frame]
    rw [Function.iterate_succ_apply']

-- Sketch: After incoming cleanup has found its live head,
-- outgoing dead-head removal preserves that head through
-- every microstep and advances just the outgoing pointer.
theorem trim_out_steps (x : WordState) (j : Nat) (hp : phase x=2) (hf : flag x=0)
    (hc : notificationCursor x=0) (hd : 0 < degree (store x) (vertex x))
    (hi : inHead (store x) (vertex x) ≠ 0) (hl : (slot (store x) (inHead (store x) (vertex x))).1=1)
    (hdead : ∀ i < j, let s := (skipOut · (vertex x))^[i] (store x);
      0 < outHead s (vertex x) ∧ (slot s (outHead s (vertex x))).1 = 0) :
    reverseStep^[j] x = localFrame x j ((skipOut · (vertex x))^[j] (store x)) := by
  induction j with
  | zero => exact (localFrame_zero x hp hf hc).symm
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih (fun i hi => hdead i (by omega))]
    let s := (skipOut · (vertex x))^[j] (store x)
    obtain ⟨hh,hf'⟩ := hdead j (Nat.lt_succ_self _)
    have hd' : 0 < degree s (vertex x) := by
      change 0 < degree ((skip · false (vertex x))^[j] (store x)) (vertex x)
      rw [iterate_skip_degree]; exact hd
    have hi' : inHead s (vertex x) ≠ 0 := by unfold s; rw [iterate_skip_out_in]; exact hi
    have hl' : (slot s (inHead s (vertex x))).1 = 1 := by unfold s; rw [iterate_skip_out_in,iterate_skip_out_slot]; exact hl
    rw [step_skipOut (localFrame x j s) rfl hd' hi' hl' hh.ne' hf',skipOut_frame]
    rw [Function.iterate_succ_apply']

-- Sketch: The frame's two consecutive stale counters and
-- countdown decrements add, so the two direction phases
-- share exactly the same cumulative local counters.
theorem localFrame_add (x : WordState) (i j : Nat) (s t : Store) :
    localFrame (localFrame x i s) j t = localFrame x (i+j) t := by
  unfold localFrame
  simp [fuel,flag,phase,vertex,vertices,remaining,seedCursor,notificationCount,notificationCursor,pairs,skipped,pushes,pops,comparisons,counts,store,active,touched,Nat.sub_sub,add_assoc]

end BlockFlow.Impl.Shortcut.StoreWords
