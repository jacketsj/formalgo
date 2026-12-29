import Engine.Metered
import Engine.AccessDriver

namespace Engine.Access.Metered

open Formalgo Formalgo.Lib.IR
open scoped Formalgo.Lib.IR

private def body (code : Stmt) : Stmt :=
  .readIn 2 ;; .readIn 3 ;; code ;; (0 ←ₑ V 0 - 1)

private def loop (code : Stmt) : Stmt :=
  .whileLoop (V 0 ≠ₑ 0) (body code)

private theorem trace_length (f : Request) (n : ℕ) (a : Array ℕ)
    (xs : MachineKit.Requests) : (trace f n a xs).length = xs.length := by
  induction xs generalizing a with
  | nil => rfl
  | cons q xs ih =>
    obtain ⟨i, x⟩ := q
    simp only [trace]
    split
    simp [ih]

private theorem loop_run {f : Request} {count : Count} {code : Stmt} {K floor m W n : ℕ}
    (h : Metered f count code K floor) (hf : floor ≤ m) (hm : 1 ≤ m) (hw : m < W) (hn : n ≤ m)
    (xs : MachineKit.Requests) (a : Array ℕ) (st : State)
    (hin : st.inStream = xs.flatMap (fun p => [p.1, p.2]))
    (hlen : st.env 0 = xs.length) (hsize : st.env 1 = n)
    (heap : st.heap = [a]) (hs : a.size = n) (hl : xs.length ≤ m)
    (hv : ∀ p ∈ xs, p.1 ≤ m ∧ p.2 ≤ m) (ha : MachineKit.Fits a m) :
    ∃ st' k, Exec [] W (loop code) st st' k ∧ k ≤ (K + 4) * (xs.length + total f count n a xs) + 1 ∧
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
    obtain ⟨response, k, hcode, hk, henv₀, henv₁, hinput, hout, hheap, hsize', ha'⟩ :=
      h.step a afterPayload hf hm hw hn hi hx hs ha heap
        (by simp [afterPayload, afterIndex, Env.set, hsize])
        (by simp [afterPayload, afterIndex, Env.set]) (by simp [afterPayload])
    let nextState := { response with env := response.env.set 0 rest.length }
    have hcount' : response.env 0 = rest.length + 1 := by
      rw [henv₀]
      simp [afterPayload, afterIndex, Env.set, hlen]
    have hdec : Exec [] W (0 ←ₑ V 0 - 1) response nextState 1 := by
      apply Exec.setVar
      change evalExpr W response.env (.bin .sub (.var 0) (.lit 1)) = some rest.length
      simp [evalExpr, evalBinOp, hcount', hcount, hone]
    have hbody : Exec [] W (body code) st nextState (1 + (1 + (k + 1))) :=
      Exec.seq hreadIndex (Exec.seq hreadPayload (Exec.seq hcode hdec))
    have hsizeNext : nextState.env 1 = n := by
      simp only [nextState, Env.set_ne _ _ (by decide : (1 : ℕ) ≠ 0)]
      rw [henv₁]
      simp [afterPayload, afterIndex, Env.set, hsize]
    obtain ⟨finalState, k', hloop, hk', hfinished, hfinal⟩ :=
      ih _ nextState hinput (by simp [nextState]) hsizeNext hheap hsize' (by omega)
        (fun p hp => hv p (List.mem_cons_of_mem _ hp)) ha'
    refine ⟨finalState, 1 + (1 + (1 + (k + 1))) + k', ?_, ?_, hfinished, ?_⟩
    · refine Exec.whileTrue (v := 1) ?_ (by decide) hbody hloop
      simp [evalExpr, evalBinOp, hlen, hcount, hone, hzero]
    · have hstep := Nat.mul_le_mul_right (count n i x a)
        (show K ≤ K + 4 by omega)
      simp only [List.length_cons, total, Nat.mul_add, Nat.mul_succ] at hk hk' hstep ⊢
      omega
    · rw [trace]
      cases hr : (f n i x).run a
      simpa only [nextState, hout, afterPayload, afterIndex, hr,
        List.append_assoc, List.singleton_append] using hfinal

private def limit (floor : ℕ) (p : MachineKit.Input) :=
  max floor (inputMetric p + 2) + 1

private def time (K : ℕ) (f : Request) (count : Count) (p : MachineKit.Input) :=
  (K + 10) * work f count p

private theorem total_le {f : Request} {count : Count}
    (bound : ∀ n i x a, count n i x a ≤ n) (n : ℕ) (a : Array ℕ)
    (xs : MachineKit.Requests) : total f count n a xs ≤ xs.length * n := by
  induction xs generalizing a with
  | nil => simp [total]
  | cons p rest ih =>
    obtain ⟨i, x⟩ := p
    simpa only [total, List.length_cons, Nat.succ_mul, Nat.add_comm] using
      Nat.add_le_add (bound n i x a) (ih ((f n i x).run a).2)

private theorem bounded {f : Request} {count : Count} (floor K : ℕ)
    (bound : ∀ n i x a, count n i x a ≤ n) :
    ∃ C d : ℕ, ∀ p, limit floor p + time K f count p ≤ C * (inputMetric p + 2) ^ d := by
  refine ⟨floor + 2 + (K + 10) * 4, 2, fun p => ?_⟩
  obtain ⟨hs, hl, _⟩ := MachineKit.metric p
  let q := inputMetric p + 2
  change limit floor p + time K f count p ≤ (floor + 2 + (K + 10) * 4) * q ^ 2
  have hq : 1 ≤ q := by dsimp [q]; omega
  have hsq : q ≤ q ^ 2 := by
    rw [pow_two]
    simpa using Nat.mul_le_mul_left q hq
  have htotal := (total_le (f := f) bound p.1 (Array.replicate p.1 0) p.2).trans
    (show p.2.length * p.1 ≤ q ^ 2 by
      rw [pow_two]
      exact Nat.mul_le_mul (by dsimp [q]; omega) (by dsimp [q]; omega))
  have hwork : work f count p ≤ 4 * q ^ 2 := by
    have hn : p.1 ≤ q := by dsimp [q]; omega
    have hx : p.2.length ≤ q := by dsimp [q]; omega
    unfold work
    omega
  have hlimit : limit floor p ≤ (floor + 2) * q ^ 2 := by
    have hf := Nat.le_mul_of_pos_right floor (show 0 < q ^ 2 by omega)
    change max floor q + 1 ≤ _
    rw [Nat.add_mul]
    omega
  unfold time
  rw [Nat.add_mul (floor + 2), Nat.mul_assoc (K + 10)]
  exact Nat.add_le_add hlimit (Nat.mul_le_mul_left _ hwork)

private theorem realizes {f : Request} {count : Count} {code : Stmt} {K floor : ℕ} (h : Metered f count code K floor) :
    AlgoIR.Realizes (driver code) (spec f) (limit floor) (time K f count) := by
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
    have hl' := Nat.mul_le_mul_right
      (p.2.length + total f count p.1 (Array.replicate p.1 0) p.2)
      (show K + 4 ≤ K + 10 by omega)
    unfold time work
    simp only [Nat.mul_add, Nat.mul_one, Nat.one_mul] at hs' hl' hk ⊢
    omega
  · rw [ho, out]
    change _ = (run f p).length :: (run f p).flatMap (fun n => [n])
    simp [run, trace_length]

/-- A metered implementation gives a stream solver bounded by the actual work. -/
theorem compileWithin {f : Request} {count : Count} {code : Stmt} {K floor : ℕ} (h : Metered f count code K floor)
    (bound : ∀ n i x a, count n i x a ≤ n)
    (budget : MachineKit.Input → ℕ) (hle : ∀ q, work f count q ≤ budget q) :
    ∃ C : ℕ, (tdWordRAM (operations (driver code))).SolvableWithin (spec f)
      (fun p => C * budget p) := by
  have hwf : (driver code).wf := formed (by
    change plain (MachineKit.driver (loop code)).main = true
    simpa [MachineKit.driver, loop, body, plain] using h.plainCode)
  obtain ⟨C, hC⟩ := AlgoIR.solvableWithin_of_supported (operations (driver code)) (driver code)
    (CompilerLab.Word.supports _) hwf (spec f) (limit floor) (time K f count)
    (fun _ => by unfold limit; omega) (bounded floor K bound)
    (realizes h) (fun q => (K + 10) * budget q) (fun q => Nat.mul_le_mul_left _ (hle q))
  refine ⟨C * (K + 10), ?_⟩
  simpa only [Nat.mul_assoc] using hC

/-- A metered implementation certifies a stream solver bounded by the actual work. -/
theorem certificateWithin {f : Request} {count : Count} {code : Stmt} {K floor : ℕ}
    (h : Metered f count code K floor) (bound : ∀ n i x a, count n i x a ≤ n)
    (budget : MachineKit.Input → ℕ) (hle : ∀ q, work f count q ≤ budget q) :
    MachineKit.Portable.Certificate (driver code) (spec f) budget := by
  have hwf : (driver code).wf := formed (by
    change plain (MachineKit.driver (loop code)).main = true
    simpa [MachineKit.driver, loop, body, plain] using h.plainCode)
  exact ⟨hwf, limit floor, time K f count, K + 10,
    (fun _ => by unfold limit; omega), bounded floor K bound, realizes h,
    fun q => Nat.mul_le_mul_left _ (hle q)⟩

theorem certificate {f : Request} {count : Count} {code : Stmt} {K floor : ℕ}
    (h : Metered f count code K floor) (bound : ∀ n i x a, count n i x a ≤ n) :
    MachineKit.Portable.Certificate (driver code) (spec f) (work f count) :=
  h.certificateWithin bound _ (fun _ => le_rfl)

theorem compile {f : Request} {count : Count} {code : Stmt} {K floor : ℕ} (h : Metered f count code K floor)
    (bound : ∀ n i x a, count n i x a ≤ n) :
    ∃ C : ℕ, (tdWordRAM (operations (driver code))).SolvableWithin (spec f)
      (fun p => C * work f count p) := by
  exact h.compileWithin bound _ (fun _ => le_rfl)

end Engine.Access.Metered
