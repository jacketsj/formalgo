import MachineKit.Handles

namespace MachineKit.Control.Handles
open Formalgo.Lib.IR

/-- Assign a consecutive list of destinations, beginning at slot j. -/
private def assignments (dest : Nat → Var) (rhs : Nat → Nat → Expr) :
    Nat → List Nat → Stmt
  | _, [] => .skip
  | j, i :: rest => .seq (.setVar (dest j) (rhs j i)) (assignments dest rhs (j+1) rest)

private theorem assignments_formed (dest : Nat → Var) (rhs : Nat → Nat → Expr)
    (j : Nat) (xs : List Nat) : (assignments dest rhs j xs).wfCalls [] := by
  induction xs generalizing j with
  | nil => simp [assignments, Stmt.wfCalls]
  | cons i rest ih => simp [assignments, Stmt.wfCalls, ih]

/-- Execute the assignments under a stable invariant on the environment.
The frame includes every variable outside the assigned destinations. -/
private theorem assignments_exec {W : Nat}
    (dest : Nat → Var) (injective : Function.Injective dest)
    (rhs : Nat → Nat → Expr) (value : Nat → Nat) (P : Env → Prop)
    (keep : ∀ j v e, P e → P (e.set (dest j) v))
    (j : Nat) (xs : List Nat) (t : State) (ok : P t.env)
    (eval : ∀ a, ∀ h : a < xs.length, ∀ e, P e →
      evalExpr W e (rhs (j+a) xs[a]) = some (value xs[a])) :
    ∃ e, Exec [] W (assignments dest rhs j xs) t {t with env := e} (xs.length+1) ∧
      P e ∧
      (∀ x, (∀ a, a < xs.length → x ≠ dest (j+a)) → e x = t.env x) ∧
      (∀ a, ∀ h : a < xs.length, e (dest (j+a)) = value xs[a]) := by
  induction xs generalizing j t with
  | nil =>
    exact ⟨t.env, .skip t, ok, fun _ _ => rfl, fun a h => by simp at h⟩
  | cons i rest ih =>
    have head : evalExpr W t.env (rhs j i) = some (value i) := by
      exact eval 0 (by simp) t.env ok
    let mid := {t with env := t.env.set (dest j) (value i)}
    have tail : ∀ a, ∀ h : a < rest.length, ∀ e, P e →
        evalExpr W e (rhs ((j+1)+a) rest[a]) = some (value rest[a]) := by
      intro a h e he
      have ha : a+1 < (i :: rest).length := by simpa using h
      simpa [Nat.add_assoc, Nat.add_comm 1 a] using eval (a+1) ha e he
    obtain ⟨e, run, pe, frame, vals⟩ := ih (j+1) mid (keep _ _ _ ok) tail
    refine ⟨e, ?_, pe, ?_, ?_⟩
    · have result := Exec.seq (Exec.setVar (procs := []) (x := dest j) t head) run
      simpa [assignments, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, mid] using result
    · intro x hx
      have tailFrame : ∀ a, a < rest.length → x ≠ dest (j+1+a) := by
        intro a ha
        simpa [Nat.add_assoc, Nat.add_comm 1 a] using hx (a+1) (by simpa using ha)
      rw [frame x tailFrame]
      exact Env.set_ne _ _ (by simpa using hx 0 (by simp))
    · intro a ha
      cases a with
      | zero =>
        have noTail : ∀ a, a < rest.length → dest j ≠ dest (j+1+a) := by
          intro a _ eq
          have := injective eq
          omega
        simpa [mid] using (frame (dest j) noTail).trans (Env.set_self t.env (dest j) (value i))
      | succ a =>
        have hb : a < rest.length := by simpa using ha
        simpa [Nat.add_assoc, Nat.add_comm 1 a] using vals a hb

/-- Read the physical address of a block, using the appropriate representation
for its logical index at entry to the shuffle. -/
private def readAddress (n i : Nat) : Expr :=
  if i < n then .var (ptr i) else .bin .add (.lit i) (.var gap)

/-- Save all selected addresses before changing any pointer, then retire the
unselected portion of the logical heap by increasing the gap. -/
def shuffle (n total : Nat) (order : List Nat) : Stmt :=
  .seq (assignments tmp (fun _ i => readAddress n i) 0 order)
    (.seq (assignments ptr (fun j _ => .var (tmp j)) 0 order)
      (.setVar gap (.bin .add (.var gap) (.lit (total-order.length)))))

theorem shuffle_formed (n total : Nat) (order : List Nat) : (shuffle n total order).wfCalls [] := by
  simp [shuffle, Stmt.wfCalls, assignments_formed]

private theorem tmp_injective : Function.Injective tmp := by
  intro i j eq
  change 4*i+2 = 4*j+2 at eq
  omega

private theorem ptr_injective : Function.Injective ptr := by
  intro i j eq
  change 4*i+1 = 4*j+1 at eq
  omega

private theorem eval_address {W n i : Nat} {e : Env}
    (lt : i < W) (g : e gap < W) (fits : address n e i < W) :
    evalExpr W e (readAddress n i) = some (address n e i) := by
  by_cases h : i < n
  · simp [address, h] at fits
    simp [readAddress, address, h, evalExpr, fits]
  · simp [address, h] at fits
    simp [readAddress, address, h, evalExpr, evalBinOp, lt, g, fits]

theorem shuffle_exec {W n total : Nat} {order : List Nat} {t : State}
    (base : n ≤ total) (room : total + t.env gap < W) (short : order.length ≤ total)
    (valid : ∀ i ∈ order, i < total) (fits : ∀ i ∈ order, address n t.env i < W) :
    ∃ e k, Exec [] W (shuffle n total order) t {t with env := e} k ∧
      (∀ j, e (reg j) = t.env (reg j)) ∧
      e gap = t.env gap + (total - order.length) ∧
      (∀ j, ∀ h : j < order.length, e (ptr j) = address n t.env order[j]) ∧
      k ≤ 2 * order.length + 3 := by
  let P : Env → Prop := fun e => e gap = t.env gap ∧ ∀ i, e (ptr i) = t.env (ptr i)
  have keep : ∀ j v e, P e → P (e.set (tmp j) v) := by
    intro j v e he
    refine ⟨?_, fun i => ?_⟩
    · rw [Env.set_ne _ _ (show gap ≠ tmp j by change 3 ≠ 4*j+2; omega), he.1]
    · rw [Env.set_ne _ _ (show ptr i ≠ tmp j by change 4*i+1 ≠ 4*j+2; omega), he.2]
  have eval : ∀ a, ∀ h : a < order.length, ∀ e, P e →
      evalExpr W e (readAddress n order[a]) = some (address n t.env order[a]) := by
    intro a h e he
    have mem : order[a] ∈ order := List.getElem_mem h
    have lt := valid _ mem
    have addr : address n e order[a] = address n t.env order[a] := by
      simp [address, he.1, he.2]
    rw [← addr]
    apply eval_address (by omega) (by rw [he.1]; omega)
    rw [addr]
    exact fits _ mem
  obtain ⟨saved, saveRun, same, saveFrame, savedVals⟩ :=
    assignments_exec tmp tmp_injective (fun _ i => readAddress n i) (address n t.env)
      P keep 0 order t ⟨rfl, fun _ => rfl⟩ (by simpa using eval)
  let mid := {t with env := saved}
  let Q : Env → Prop := fun e => ∀ a, ∀ h : a < order.length,
    e (tmp a) = address n t.env order[a]
  have savedOK : Q mid.env := by
    simpa [Q, mid] using savedVals
  have keepQ : ∀ j v e, Q e → Q (e.set (ptr j) v) := by
    intro j v e he a h
    rw [Env.set_ne _ _ (show tmp a ≠ ptr j by change 4*a+2 ≠ 4*j+1; omega), he a h]
  have evalQ : ∀ a, ∀ h : a < order.length, ∀ e, Q e →
      evalExpr W e (.var (tmp (0+a))) = some (address n t.env order[a]) := by
    intro a h e he
    have lt := fits _ (List.getElem_mem h)
    simp [evalExpr, he a h, lt]
  obtain ⟨routed, routeRun, _, routeFrame, pointers⟩ :=
    assignments_exec ptr ptr_injective (fun j _ => .var (tmp j)) (address n t.env)
      Q keepQ 0 order mid savedOK evalQ
  have savedReg (i : Nat) : saved (reg i) = t.env (reg i) :=
    saveFrame _ (fun a _ => by change 4*i ≠ 4*(0+a)+2; omega)
  have routedReg (i : Nat) : routed (reg i) = t.env (reg i) :=
    (routeFrame _ (fun a _ => by change 4*i ≠ 4*(0+a)+1; omega)).trans (savedReg i)
  have routedGap : routed gap = t.env gap :=
    (routeFrame _ (fun a _ => by change 3 ≠ 4*(0+a)+1; omega)).trans same.1
  let last := {mid with env := routed}
  have room' : t.env gap + (total-order.length) < W := by omega
  have gapEval : evalExpr W last.env (.bin .add (.var gap) (.lit (total-order.length))) =
      some (t.env gap + (total-order.length)) := by
    have hgap : t.env gap < W := by omega
    have hchange : total-order.length < W := by omega
    simp [last, evalExpr, evalBinOp, routedGap, hgap, hchange, room']
  refine ⟨routed.set gap (t.env gap + (total-order.length)),
    (order.length+1) + ((order.length+1)+1), ?_, ?_, ?_, ?_, ?_⟩
  · exact .seq saveRun (.seq routeRun (.setVar last gapEval))
  · intro j
    rw [Env.set_ne _ _ (show reg j ≠ gap by change 4*j ≠ 3; omega), routedReg]
  · simp
  · intro j h
    rw [Env.set_ne _ _ (show ptr j ≠ gap by change 4*j+1 ≠ 3; omega)]
    simpa using pointers j h
  · omega

end MachineKit.Control.Handles
