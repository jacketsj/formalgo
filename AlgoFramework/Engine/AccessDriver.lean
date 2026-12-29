import Engine.AccessContract
import MachineKit.Witness

namespace Engine.Access

open Formalgo Formalgo.Lib.IR
open scoped Formalgo.Lib.IR

private def body (code : Stmt) : Stmt :=
  .readIn 2 ;; .readIn 3 ;; code ;; (0 ←ₑ V 0 - 1)

private def loop (code : Stmt) : Stmt :=
  .whileLoop (V 0 ≠ₑ 0) (body code)

/-- Read the stream header and run one local transaction per request. -/
def driver (code : Stmt) : Prog := program (MachineKit.driver (loop code)).main

private theorem trace_length (f : Request) (n : ℕ) (a : Array ℕ)
    (xs : MachineKit.Requests) : (trace f n a xs).length = xs.length := by
  induction xs generalizing a with
  | nil => rfl
  | cons q xs ih =>
    obtain ⟨i, x⟩ := q
    simp only [trace]
    split
    simp [ih]

private theorem loop_run {f : Request} {code : Stmt} {K floor m W n : ℕ}
    (h : Implements f code K floor) (hf : floor ≤ m) (hm : 1 ≤ m) (hw : m < W) (hn : n ≤ m)
    (xs : MachineKit.Requests) (a : Array ℕ) (st : State)
    (hin : st.inStream = xs.flatMap (fun p => [p.1, p.2]))
    (hlen : st.env 0 = xs.length) (hsize : st.env 1 = n)
    (heap : st.heap = [a]) (hs : a.size = n) (hl : xs.length ≤ m)
    (hv : ∀ p ∈ xs, p.1 ≤ m ∧ p.2 ≤ m) (ha : MachineKit.Fits a m) :
    ∃ st' k, Exec [] W (loop code) st st' k ∧ k ≤ (K + 4) * xs.length + 1 ∧
      st'.inStream = [] ∧ st'.outStream = st.outStream ++ trace f n a xs := by
  have hzero : 0 < W := by omega
  have hone : 1 < W := by omega
  induction xs generalizing a st with
  | nil =>
    refine ⟨st, 1, ?_, by simp, hin, by simp [trace]⟩
    apply Exec.whileFalse
    simp [evalExpr, evalBinOp, hlen, hone, hzero]
  | cons p rest ih =>
    rcases p with ⟨i, x⟩
    simp only [List.length_cons] at hlen hl
    have hcount : rest.length + 1 < W := hl.trans_lt hw
    obtain ⟨hi, hx⟩ := hv (i, x) List.mem_cons_self
    let restInput := rest.flatMap (fun p => [p.1, p.2])
    let afterIndex := { st with env := st.env.set 2 i, inStream := x :: restInput }
    let afterPayload := { afterIndex with env := afterIndex.env.set 3 x, inStream := restInput }
    have hreadIndex : Exec [] W (.readIn 2) st afterIndex 1 :=
      Exec.readIn st hin (hi.trans_lt hw)
    have hreadPayload : Exec [] W (.readIn 3) afterIndex afterPayload 1 :=
      Exec.readIn afterIndex rfl (hx.trans_lt hw)
    obtain ⟨response, k, hcode, hk, henv, hinput, hout, hheap, hsize', ha'⟩ :=
      h.step a afterPayload hf hm hw hn hi hx hs ha heap
        (by simp [afterPayload, afterIndex, Env.set, hsize])
        (by simp [afterPayload, afterIndex, Env.set]) (by simp [afterPayload])
    let nextState := { response with env := response.env.set 0 rest.length }
    have hcount' : response.env 0 = rest.length + 1 := by
      rw [henv 0 (by decide)]
      simp [afterPayload, afterIndex, Env.set, hlen]
    have hdec : Exec [] W (0 ←ₑ V 0 - 1) response nextState 1 := by
      apply Exec.setVar
      change evalExpr W response.env (.bin .sub (.var 0) (.lit 1)) = some rest.length
      simp [evalExpr, evalBinOp, hcount', hcount, hone]
    have hbody : Exec [] W (body code) st nextState (1 + (1 + (k + 1))) :=
      Exec.seq hreadIndex (Exec.seq hreadPayload (Exec.seq hcode hdec))
    have hsizeNext : nextState.env 1 = n := by
      simp only [nextState, Env.set_ne _ _ (by decide : (1 : ℕ) ≠ 0)]
      rw [henv 1 (by decide)]
      simp [afterPayload, afterIndex, Env.set, hsize]
    obtain ⟨finalState, k', hloop, hk', hfinished, hfinal⟩ :=
      ih _ nextState hinput (by simp [nextState]) hsizeNext hheap hsize' (by omega)
        (fun p hp => hv p (List.mem_cons_of_mem _ hp)) ha'
    refine ⟨finalState, 1 + (1 + (1 + (k + 1))) + k', ?_, ?_, hfinished, ?_⟩
    · refine Exec.whileTrue (v := 1) ?_ (by decide) hbody hloop
      simp [evalExpr, evalBinOp, hlen, hcount, hone, hzero]
    · simp only [List.length_cons, Nat.mul_succ]
      omega
    · rw [trace]
      cases hr : (f n i x).run a
      simpa only [nextState, hout, afterPayload, afterIndex, hr,
        List.append_assoc, List.singleton_append] using hfinal

private def limit (floor : ℕ) (p : MachineKit.Input) :=
  max floor (inputMetric p + 2) + 1

private theorem bounded (floor K : ℕ) :
    ∃ C d : ℕ, ∀ p, limit floor p + MachineKit.time K p ≤ C * (inputMetric p + 2) ^ d := by
  refine ⟨floor + 2 + (K + 10) * 2, 1, fun p => ?_⟩
  obtain ⟨hs, hl, _⟩ := MachineKit.metric p
  have hscl := Nat.mul_le_mul_left (K+10)
    (show MachineKit.length p ≤ 2 * (inputMetric p + 2) by unfold MachineKit.length; omega)
  have hfloor := Nat.le_mul_of_pos_right floor (show 0 < inputMetric p + 2 by omega)
  unfold limit MachineKit.time
  rw [pow_one, Nat.add_mul (floor + 2), Nat.add_mul floor, Nat.mul_assoc (K + 10)]
  omega

private theorem realizes {f : Request} {code : Stmt} {K floor : ℕ} (h : Implements f code K floor) :
    AlgoIR.Realizes (driver code) (spec f) (limit floor) (MachineKit.time K) := by
  intro p
  obtain ⟨hs, hl, hv⟩ := MachineKit.metric p
  have hw : inputMetric p + 2 < limit floor p := by unfold limit; omega
  let m := max floor (inputMetric p + 2)
  have hm₁ : floor ≤ m := le_max_left _ _
  have hm₂ : inputMetric p + 2 ≤ m := le_max_right _ _
  have hroom : m < limit floor p := Nat.lt_succ_self _
  obtain ⟨st, len, sz, _, heap, input, out, enter⟩ := MachineKit.start (loop code) p _ hw
  have init : MachineKit.Fits (Array.replicate p.1 0) m :=
    fun i hi => by simp
  obtain ⟨after, k, hr, hk, hi, ho⟩ :=
    loop_run h hm₁ (by omega) hroom (by omega) p.2 (Array.replicate p.1 0) st input len
      sz heap (by simp) (by omega)
      (fun q hq => by obtain ⟨_, _⟩ := hv q hq; constructor <;> omega) init
  refine ⟨run f p, after, _, enter hr, ?_, hi, ?_, rfl⟩
  · have hs' := Nat.mul_le_mul_right p.1 (show 1 ≤ K + 10 by omega)
    have hl' := Nat.mul_le_mul_right p.2.length (show K + 4 ≤ K + 10 by omega)
    unfold MachineKit.time MachineKit.length
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  · rw [ho, out]
    change _ = (run f p).length :: (run f p).flatMap (fun n => [n])
    simp [run, trace_length]

/-- A constant-cost transaction implementation gives a linear-time stream solver. -/
theorem linear {f : Request} {code : Stmt} {K floor : ℕ} (h : Implements f code K floor) :
    ∃ C : ℕ, (tdWordRAM (operations (driver code))).SolvableWithin (spec f)
      (fun p => C * MachineKit.length p) := by
  have hwf : (driver code).wf := formed (by
    simpa [MachineKit.driver, loop, body, plain] using h.plainCode)
  obtain ⟨C, hC⟩ := AlgoIR.solvableWithin_of_supported (operations (driver code)) (driver code)
    (CompilerLab.Word.supports _) hwf (spec f) (limit floor) (MachineKit.time K)
    (fun _ => by unfold limit; omega) (bounded floor K)
    (realizes h) _ (fun _ => le_rfl)
  refine ⟨C * (K + 10), ?_⟩
  simpa only [MachineKit.time, Nat.mul_assoc] using hC

/-- A constant-cost transaction implementation certifies a linear-time stream solver. -/
theorem certificate {f : Request} {code : Stmt} {K floor : ℕ} (h : Implements f code K floor) :
    MachineKit.Portable.Certificate (driver code) (spec f) MachineKit.length := by
  have hwf : (driver code).wf := formed (by
    simpa [MachineKit.driver, loop, body, plain] using h.plainCode)
  exact ⟨hwf, limit floor, MachineKit.time K, K + 10,
    (fun _ => by unfold limit; omega), bounded floor K, realizes h, fun _ => le_rfl⟩

end Engine.Access
