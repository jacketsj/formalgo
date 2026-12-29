import MachineKit.HandleBank

/-! # Enter a retained call

Only the leading blocks are visible. The suffix of caller blocks
remains in the physical heap, outside the new address image.
-/

namespace MachineKit.Control.Handles.Isolation
open Formalgo.Lib.IR

def enter (d e n q : Nat) : Stmt :=
  .seq (bank d e n) (.setVar gap (.bin .add (.var gap) (.lit q)))

theorem enter_formed (d e n q : Nat) : (enter d e n q).wfCalls [] := by
  simp [enter,Stmt.wfCalls,bank_formed]

def entered (s t : State) (d e n q : Nat) : State :=
  {t with env := (staged t.env s.env d e n).set gap (t.env gap+q)}

def jump (n q b : Nat) : Nat := if b < n then b else b+q

variable {s t : State} {d e n q : Nat}

theorem enter_address (s t : State) (d e n q b : Nat) :
    address n (entered s t d e n q).env b = address (n+q) t.env (jump n q b) := by
  have hp : (entered s t d e n q).env (ptr b) = t.env (ptr b) := by
    simp [entered,Env.set,show ptr b ≠ gap by change 4*b+1 ≠ 3; omega,staged_ptr]
  have hg : (entered s t d e n q).env gap = t.env gap+q := by simp [entered]
  unfold address jump
  rw [hp,hg]
  split <;> split <;> simp_all <;> omega

theorem entered_view (h : View (n+q) s t) (len : s.heap.length = n+q) :
    View n (virtual s d n) (entered s t d e n q) := by
  refine ⟨?_,h.input,h.output,?_,?_,?_,?_⟩
  · intro i
    simp only [entered,virtual,Env.set_ne _ _ (gap_ne_reg i).symm]
    exact staged_regs h.vars i
  · simp [virtual,len]
  · have hg : (entered s t d e n q).env gap = t.env gap+q := by simp [entered]
    rw [hg]
    change t.heap.length = (s.heap.take n).length + _
    rw [h.size,List.length_take,len]
    omega
  · intro i j he
    rw [enter_address,enter_address] at he
    have := h.unique he
    unfold jump at this
    split at this <;> split at this <;> omega
  · intro b
    rw [enter_address]
    change t.heap[_]? = (s.heap.take n)[b]?
    rw [h.block,List.getElem?_take]
    by_cases hi : b < n
    · simp [jump,hi]
    · simp [jump,hi,List.getElem?_eq_none (show s.heap.length ≤ b+q by omega)]

theorem hidden (h : View (n+q) s t) {i : Nat} (hi : i < q) :
    ∀ j, address n (entered s t d e n q).env j ≠ address (n+q) t.env (n+i) := by
  intro j
  rw [enter_address]
  intro he
  have := h.unique he
  unfold jump at this
  split at this <;> omega

theorem enter_exec {V : Nat} (h : View (n+q) s t)
    (room : t.heap.length < V) (fits : ∀ i, i < d+e → s.env i < V) :
    Exec [] V (enter d e n q) t (entered s t d e n q) (bankPrice d e n+1) := by
  have hb := h.base
  have hs := h.size
  refine .seq (bank_exec h.vars fits (by omega)) (.setVar _ ?_)
  simp [evalExpr,evalBinOp,staged_gap,show t.env gap < V by omega,
    show q < V by omega,show t.env gap+q < V by omega]

end MachineKit.Control.Handles.Isolation
