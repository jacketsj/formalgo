import MachineKit.Interface

/-!
# The bounded-store request loop

LLM-generated; not checked by a human.

The loop consumes index-payload pairs. An in-range request updates the addressed cell and
writes its new value. An out-of-range request writes zero.
-/

namespace MachineKit

open Formalgo Formalgo.Lib.IR
open scoped Formalgo.Lib.IR

private def respond (code : Stmt) : Stmt :=
  .ifThenElse (V 2 <ₑ V 1)
    (.load 4 (V 5) (V 2) ;; code ;; .store (V 5) (V 2) (V 6) ;; .writeOut (V 6))
    (.writeOut (.lit 0))

private def loopBody (code : Stmt) : Stmt :=
  .readIn 2 ;; .readIn 3 ;; respond code ;; (0 ←ₑ V 0 - 1)

/-- Process the number of requests in slot 0 against the array identified by slot 5. -/
def loop (code : Stmt) : Stmt :=
  .whileLoop (V 0 ≠ₑ 0) (loopBody code)

theorem loop_wf (code : Stmt) (hc : code.maxVar ≤ 7 ∧ code.wfCalls []) :
    (loop code).maxVar ≤ 7 ∧ (loop code).wfCalls [] := by
  simp [loop, loopBody, respond, Stmt.maxVar, Stmt.wfCalls, Expr.maxVar,
    HSub.hSub, Sub.sub, hc.1, hc.2]

private theorem respond_run {f : Update} {code : Stmt} {K m B W : ℕ}
    (impl : Implements f code K m B W) (hw : 1 < W) (hm : m < W)
    (a : Array ℕ) (b : ℕ) (st : State) (i x : ℕ)
    (hindex : st.env 2 = i) (hpayload : st.env 3 = x)
    (hsize : st.env 1 = a.size) (hblk : st.env 5 = 0) (hheap : st.heap = [a])
    (hs : a.size ≤ m) (hi : i ≤ m) (hx : x ≤ m) (ha : Fits a b) (hcap : b + B < W) :
    ∃ a' y env' k,
      Exec [] W (respond code) st
        { st with env := env', heap := [a'], outStream := st.outStream ++ [y] } k ∧
      k ≤ K + 4 ∧ (∀ r, r ≠ 4 → r ≠ 6 → env' r = st.env r) ∧
      a'.size = a.size ∧ Fits a' (b + B) ∧
      ∀ rest, trace f a ((i, x) :: rest) = y :: trace f a' rest := by
  have hiW : i < W := hi.trans_lt hm
  have hsizeW : a.size < W := hs.trans_lt hm
  have hzero : 0 < W := by omega
  have hguard : evalExpr W st.env (V 2 <ₑ V 1) = some (if i < a.size then 1 else 0) := by
    simp [evalExpr, evalBinOp, hindex, hsize, hiW, hsizeW, hw]
  by_cases hvalid : i < a.size
  · let y := f i x a[i]
    let a' := a.set i y hvalid
    let loaded := { st with env := st.env.set 4 a[i] }
    let updated := { loaded with env := loaded.env.set 6 y }
    let stored := { updated with heap := [a'] }
    have hold := ha i hvalid
    have holdCap : a[i] + B < W := by omega
    have hreadBlock : st.heap[0]? = some a := by simp [hheap]
    have hload : Exec [] W (.load 4 (V 5) (V 2)) st loaded 1 :=
      Exec.load st (by simp [evalExpr, hblk, hzero]) (by simp [evalExpr, hindex, hiW])
        hreadBlock hvalid (by omega)
    obtain ⟨hy, k, hcode, hk⟩ := impl.step loaded i x a[i]
      (by simp [loaded, Env.set, hindex]) (by simp [loaded, Env.set, hpayload])
      (by simp [loaded]) hi hx holdCap
    have hyW : y < W := lt_of_le_of_lt hy holdCap
    have hstore : Exec [] W (.store (V 5) (V 2) (V 6)) updated stored 1 := by
      have hstore := Exec.store (procs := []) (W := W) (blkE := V 5) (idxE := V 2) (valE := V 6)
        (b := 0) (idx := i) (v := y) (a := a) updated
        (by simp [updated, loaded, evalExpr, Env.set, hblk, hzero])
        (by simp [updated, loaded, evalExpr, Env.set, hindex, hiW])
        (by simp [updated, evalExpr, hyW])
        (by exact hreadBlock) hvalid
      simpa only [stored, updated, loaded, hheap, List.set_cons_zero] using hstore
    have hwrite : Exec [] W (.writeOut (V 6)) stored
        { st with env := updated.env, heap := [a'], outStream := st.outStream ++ [y] } 1 := by
      exact Exec.writeOut stored (by simp [stored, updated, evalExpr, hyW])
    have hrun : Exec [] W (respond code) st
        { st with env := updated.env, heap := [a'], outStream := st.outStream ++ [y] }
        (1 + (k + (1 + 1)) + 1) := by
      exact Exec.ifTrue (by simpa only [if_pos hvalid] using hguard) (by decide : 1 ≠ 0)
        (Exec.seq hload (Exec.seq hcode (Exec.seq hstore hwrite)))
    refine ⟨a', y, updated.env, _, hrun, by omega, ?_, by simp [a'], ?_, ?_⟩
    · intro r h4 h6
      simp only [updated, loaded, Env.set_ne _ _ h4, Env.set_ne _ _ h6]
    · intro j hj
      have hj' : j < a.size := by simpa [a'] using hj
      by_cases hji : j = i
      · subst j
        simpa [a'] using hy.trans (Nat.add_le_add_right hold B)
      · simpa [a', Array.getElem_set, Ne.symm hji] using (ha j hj').trans (Nat.le_add_right b B)
    · intro rest
      simp only [trace, dif_pos hvalid, a', y]
  · have hwrite := Exec.writeOut (procs := []) (W := W)
      (valE := .lit 0) (v := 0) st (by simp [evalExpr, hzero])
    have hrun := Exec.ifFalse
      (c := V 2 <ₑ V 1)
      (t := .load 4 (V 5) (V 2) ;; code ;; .store (V 5) (V 2) (V 6) ;; .writeOut (V 6))
      (by simpa only [if_neg hvalid] using hguard) hwrite
    refine ⟨a, 0, st.env, 2, ?_, by omega, fun _ _ _ => rfl, rfl, ?_, ?_⟩
    · simpa only [respond, hheap] using hrun
    · intro j hj
      exact (ha j hj).trans (Nat.le_add_right b B)
    · intro rest
      simp only [trace, dif_neg hvalid]

/-- The generic loop realizes the trace of any implementation satisfying the local contract. -/
theorem loop_run {f : Update} {code : Stmt} {K m B W : ℕ}
    (impl : Implements f code K m B W) (hw : 1 < W) (hm : m < W)
    (xs : Requests) (a : Array ℕ) (b : ℕ) (st : State)
    (hin : st.inStream = xs.flatMap (fun p => [p.1, p.2]))
    (hlen : st.env 0 = xs.length) (hsize : st.env 1 = a.size) (hblk : st.env 5 = 0)
    (heap : st.heap = [a]) (hs : a.size ≤ m) (hl : xs.length ≤ m)
    (hv : ∀ p ∈ xs, p.1 ≤ m ∧ p.2 ≤ m) (ha : Fits a b)
    (hcap : b + xs.length * B < W) :
    ∃ st' k, Exec [] W (loop code) st st' k ∧ k ≤ (K + 10) * xs.length + 1 ∧
      st'.inStream = [] ∧ st'.outStream = st.outStream ++ trace f a xs := by
  have hzero : 0 < W := by omega
  induction xs generalizing a b st with
  | nil =>
    refine ⟨st, 1, ?_, by simp, hin, by simp [trace]⟩
    apply Exec.whileFalse
    simp [evalExpr, evalBinOp, hlen, hw, hzero]
  | cons p rest ih =>
    rcases p with ⟨i, x⟩
    simp only [List.length_cons] at hlen hl hcap
    rw [Nat.succ_mul] at hcap
    have hcount : rest.length + 1 < W := hl.trans_lt hm
    obtain ⟨hi, hx⟩ := hv (i, x) List.mem_cons_self
    let restInput := rest.flatMap (fun p => [p.1, p.2])
    let afterIndex := { st with env := st.env.set 2 i, inStream := x :: restInput }
    let afterPayload := { afterIndex with env := afterIndex.env.set 3 x, inStream := restInput }
    have hreadIndex : Exec [] W (.readIn 2) st afterIndex 1 :=
      Exec.readIn st hin (hi.trans_lt hm)
    have hreadPayload : Exec [] W (.readIn 3) afterIndex afterPayload 1 :=
      Exec.readIn afterIndex rfl (hx.trans_lt hm)
    obtain ⟨a', y, env', k, hrespond, hk, henv, hsize', ha', htrace⟩ :=
      respond_run impl hw hm a b afterPayload i x
        (by simp [afterPayload, afterIndex, Env.set]) (by simp [afterPayload])
        (by simp [afterPayload, afterIndex, Env.set, hsize])
        (by simp [afterPayload, afterIndex, Env.set, hblk]) heap hs hi hx ha (by omega)
    let responseState :=
      { afterPayload with env := env', heap := [a'], outStream := afterPayload.outStream ++ [y] }
    let nextState := { responseState with env := env'.set 0 rest.length }
    have hcount' : env' 0 = rest.length + 1 := by
      rw [henv 0 (by decide) (by decide)]
      simp [afterPayload, afterIndex, Env.set, hlen]
    have hdec : Exec [] W (0 ←ₑ V 0 - 1) responseState nextState 1 := by
      apply Exec.setVar
      change evalExpr W env' (.bin .sub (.var 0) (.lit 1)) = some rest.length
      simp [evalExpr, evalBinOp, hcount', hcount, hw]
    have hbody : Exec [] W (loopBody code) st nextState (1 + (1 + (k + 1))) :=
      Exec.seq hreadIndex (Exec.seq hreadPayload (Exec.seq hrespond hdec))
    have hsizeNext : nextState.env 1 = a'.size := by
      simp only [nextState, Env.set_ne _ _ (by decide : (1 : ℕ) ≠ 0)]
      rw [henv 1 (by decide) (by decide)]
      simp [afterPayload, afterIndex, Env.set, hsize, hsize']
    have hblkNext : nextState.env 5 = 0 := by
      simp only [nextState, Env.set_ne _ _ (by decide : (5 : ℕ) ≠ 0)]
      rw [henv 5 (by decide) (by decide)]
      simp [afterPayload, afterIndex, Env.set, hblk]
    obtain ⟨finalState, k', hloop, hk', hfinished, hout⟩ :=
      ih a' (b + B) nextState rfl (by simp [nextState]) hsizeNext hblkNext rfl
        (by simpa [hsize'] using hs) (by omega)
        (fun p hp => hv p (List.mem_cons_of_mem _ hp)) ha' (by omega)
    refine ⟨finalState, 1 + (1 + (1 + (k + 1))) + k', ?_, ?_, hfinished, ?_⟩
    · refine Exec.whileTrue (v := 1) ?_ (by decide) hbody hloop
      simp [evalExpr, evalBinOp, hlen, hcount, hw, hzero]
    · simp only [List.length_cons, Nat.mul_succ]
      omega
    · simpa only [nextState, responseState, afterPayload, afterIndex, htrace rest,
        List.append_assoc, List.singleton_append] using hout

end MachineKit
