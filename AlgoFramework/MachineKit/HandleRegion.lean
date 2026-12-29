import MachineKit.HandleLeave
import MachineKit.HandleRun

/-! # An isolated region as a handle-level execution

Run the existing body once on its canonical handle assignment.
The result is then valid under every enclosing layout with enough
space for the nested statement and its constant interface cost.
-/

namespace MachineKit.Control.Handles.Isolation
open Formalgo.Lib.IR

def region (d D e n m q : Nat) (p : Stmt) : Stmt :=
  .seq (.seq (enter d e n q) (route n p)) (leave d D e n m q)

theorem region_formed (d D e n m q : Nat) (p : Stmt) :
    (region d D e n m q p).wfCalls [] := by
  simp [region,Stmt.wfCalls,enter_formed,route_formed,leave_formed]

def allowance (d D e n m q k : Nat) :=
  bankPrice d e n + 1 + (n+2)*k + leavePrice D e n m q

variable {d D e n m q W V j k : Nat} {s t u r : State} {p : Stmt}

theorem enough : k ≤ allowance d D e n m q k := by
  unfold allowance
  rw [Nat.add_mul,Nat.two_mul]
  omega

theorem words (s u r : State) (d D e n : Nat)
    (h : heapWords u.heap ≤ heapWords (s.heap.take n) + k) :
    heapWords (joined s u r d D e n).heap ≤ heapWords s.heap + k := by
  have he : heapWords s.heap = heapWords (s.heap.take n) + heapWords (s.heap.drop n) := by
    simpa only [heapWords,List.map_append,List.sum_append] using congrArg heapWords (List.take_append_drop n s.heap).symm
  rw [he]
  change heapWords (u.heap ++ _) ≤ _
  unfold heapWords at *
  rw [List.map_append,List.sum_append]
  omega

-- Sketch: Enter the local view, simulate the fixed execution while protecting
-- the caller suffix, then merge the output pointers with the saved pointers.
theorem isolated (hs : s.heap.length = n+q) (hu : u.heap.length = m)
    (hj : j ≤ k) (fit : ∀ i, i < d+e → s.env i < W)
    (fit' : ∀ i, i < D → u.env i < W)
    (raw : Exec [] W p (virtual s d n) r j) (last : View m u r)
    (bill : heapWords u.heap ≤ heapWords (s.heap.take n) + k) :
    Run W (region d D e n m q p) s (joined s u r d D e n) (allowance d D e n m q k) where
  words := Nat.le_trans (words s u r d D e n bill) (Nat.add_le_add_left enough _)
  exec := by
    intro V t one le start room
    rw [hs] at start
    have small : t.heap.length + j < V := by
      have := enough (d := d) (D := D) (e := e) (n := n) (m := m) (q := q) (k := k)
      omega
    have fitV (i : Nat) (hi : i < d+e) := Nat.lt_of_lt_of_le (fit i hi) le
    have entry := enter_exec start (show t.heap.length < V by omega) fitV
    obtain ⟨w,i,body,v,f,c⟩ := route_protected (widen_exec raw le) one
      (entered_view (d := d) (e := e) start hs) small
    have h : Bridge d e n m q s t u r w := ⟨start,hs,last,hu,v,f⟩
    have wide : w.heap.length ≤ t.heap.length + j := by
      have hr := (heap_length raw).2
      have hl : (virtual s d n).heap.length = n := by simp [virtual,hs]
      rw [v.size,h.gap_eq,start.size]
      omega
    obtain ⟨a,l,out,va,ha,b⟩ := h.leave_exec one (by omega)
      (fun i hi => Nat.lt_of_lt_of_le (fit' i hi) le) fitV
    have hl : (joined s u r d D e n).heap.length = m+q := by simp [joined,hs,hu]
    rw [hl]
    refine ⟨a,_,.seq (.seq entry body) out,va,?_,?_⟩
    · rw [ha]
      have := enough (d := d) (D := D) (e := e) (n := n) (m := m) (q := q) (k := k)
      omega
    · have := Nat.mul_le_mul_left (n+2) hj
      unfold allowance
      omega

-- Sketch: Choose one execution at the advertised envelope. Its positive
-- cost also pays for a fixed amount of work at the call boundary.
theorem realize (hs : s.heap.length = n+q) (hu : u.heap.length = m)
    (one : 1 < W) (le : V ≤ W) (space : n+k < W)
    (fit : ∀ i, i < d+e → s.env i < W) (fit' : ∀ i, i < D → u.env i < W)
    (h : Run V p (localState s d n) u k) :
    ∃ r, Run W (region d D e n m q p) s (joined s u r d D e n) (allowance d D e n m q k)
      ∧ 0 < k := by
  have init := virtual_view s d n (by omega)
  have hl : (localState s d n).heap.length = n := by simp [localState,hs]
  have hv : (virtual s d n).heap.length = n := by simp [virtual,hs]
  have run := h.exec (t := virtual s d n) one le
  rw [hl,hu,hv] at run
  obtain ⟨r,j,raw,last,_,cost⟩ := run init space
  exact ⟨r,isolated hs hu cost fit fit' raw last h.words,Nat.lt_of_lt_of_le raw.steps_pos cost⟩

end MachineKit.Control.Handles.Isolation
