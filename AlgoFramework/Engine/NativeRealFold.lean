import Engine.NativeRealFoldStep
import Engine.CodeFragmentSolvable

/-! A complete native-real machine for the indexed right-fold layout.
Correctness and instruction count hold for dynamic sizes, repeated and
arbitrarily ordered indices, and all empty dimensions. This is a unit-cost
mathematical real RAM theorem, including its native division instruction. -/

namespace Engine.NativeReal.FoldLayout
open Formalgo

variable (l : FoldLayout)

/-- The already consumed suffix of the input index list. -/
noncomputable def suffixValue (e : Expr) (x : l.Input) (remaining : Nat) : ℝ :=
  (x.order.drop remaining).foldr (fun i s => e.eval fun a =>
    (l.arguments x i s).getD a 0) x.initial

def scanCode (e : Expr) : Code := .loop (equal l.flag l.one) (l.step e)

def loopWork (e : Expr) (remaining : Nat) : Nat :=
  remaining * (l.stepWork e + 1) + 1

theorem scan_runs (e : Expr) (hread : e.maxRead ≤ l.args)
    (hscratch : e.scratchWords ≤ l.scratchWords)
    (x : l.Input) (t : Memory) (m : Nat) (hm : m ≤ x.order.length)
    (h : l.Scan x t m (l.suffixValue e x m)) :
    ∃ u, (l.scanCode e).Runs sem t u (l.loopWork e m) ∧
      l.Stable x u ∧ u.read 0 = l.evaluate e x := by
  induction m generalizing t with
  | zero =>
    have ht : sem.exec (equal l.flag l.one) t = (some false, t) := by
      apply equal_false
      rw [h.2.2.2, h.1.one]
      simp
    refine ⟨t, ?_, h.1, h.2.1⟩
    simpa [scanCode, loopWork] using CodeFragment.loop_stop (body := l.step e) ht
  | succ m ih =>
    have ht : sem.exec (equal l.flag l.one) t = (some true, t) := by
      apply equal_true
      rw [h.2.2.2, h.1.one]
      simp
    let j : Fin x.order.length := ⟨m, by omega⟩
    obtain ⟨u, hu, hs⟩ := l.step_runs e hread hscratch x j t _ h
    have hv : l.suffixValue e x m = e.eval (fun a =>
        (l.arguments x x.order[j] (l.suffixValue e x (m + 1))).getD a 0) := by
      rw [suffixValue, List.drop_eq_getElem_cons j.isLt, List.foldr_cons]
      rfl
    have hs' : l.Scan x u m (l.suffixValue e x m) := by rw [hv]; exact hs
    obtain ⟨v, hrun, hstable, hout⟩ := ih u (by omega) hs'
    refine ⟨v, ?_, hstable, hout⟩
    rw [show l.loopWork e (m + 1) = l.stepWork e + l.loopWork e m + 1 by
      unfold loopWork
      rw [Nat.succ_mul]
      omega]
    exact CodeFragment.loop_step ht hu hrun

/-- Execute the reduction and write its result after the immutable input
payload. The header retains the dimensions needed by the output decoder. -/
def foldCode (e : Expr) : Code := (l.scanCode e).thenDo (store l.finish 0)

def work (e : Expr) (x : l.Input) : Nat := l.loopWork e x.order.length + 2

private theorem readEncoded (xs : List ℝ) (a i : Nat) (ha : a ≤ i) :
    ((xs.zipIdx a).foldr (fun (v, j) t => t.write j v)
      (⟨fun _ => 0⟩ : Memory)).read i = xs.getD (i - a) 0 := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.zipIdx_cons, List.foldr_cons]
    by_cases h : i = a
    · subst i
      simp [Tape.write]
    · simp only [Tape.write, if_neg h, show i - a = i - (a + 1) + 1 by omega,
        List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
      simpa only [List.getD_eq_getElem?_getD, Tape.write] using ih (a + 1) (by omega)

noncomputable def tapeCoding : TapeCoding l.Input ℝ Nat ℝ :=
  letI := l.coding
  .standard

theorem initialTape_read (x : l.Input) (a : Nat) :
    (l.tapeCoding.encode x).read a = (l.words x).getD a 0 := by
  change ((l.words x).zipIdx.foldr (fun (v, j) t => t.write j v)
      (⟨fun _ => 0⟩ : Memory)).read a = _
  simpa using readEncoded (l.words x) 0 a (Nat.zero_le a)

theorem initial_scan (e : Expr) (x : l.Input) :
    l.Scan x (l.tapeCoding.encode x) x.order.length (l.suffixValue e x x.order.length) := by
  refine ⟨fun a _ => l.initialTape_read x a, ?_, ?_, ?_⟩
  · rw [l.initialTape_read, l.initial_read, suffixValue, List.drop_length]
    rfl
  · rw [l.initialTape_read, l.ptr_read, orderEnd]
  · rw [l.initialTape_read, l.flag_read]
    simp

theorem fold_run (e : Expr) (hread : e.maxRead ≤ l.args)
    (hscratch : e.scratchWords ≤ l.scratchWords) (x : l.Input) :
    ∃ u, (l.foldCode e).Runs sem (l.tapeCoding.encode x) u (l.work e x - 1) ∧
      l.tapeCoding.decode u = l.evaluate e x := by
  obtain ⟨t, hr, hs, hv⟩ :=
    l.scan_runs e hread hscratch x (l.tapeCoding.encode x) x.order.length
      (Nat.le_refl _) (l.initial_scan e x)
  let u := t.write (l.endAddr x) (t.read 0)
  have hstore : (store l.finish 0).Runs sem t u 1 := store_runs t _ _ _ hs.finish
  refine ⟨u, ?_, ?_⟩
  · rw [show l.work e x - 1 = l.loopWork e x.order.length + 1 by unfold work; omega]
    exact hr.thenDo hstore
  · have hsize : u.read l.size = (x.n : ℝ) := by
      have hne : l.size ≠ l.endAddr x := by
        unfold size endAddr orderEnd orderStart rowOffset base scratch; omega
      simpa [u, Tape.write, hne] using hs.size
    have hcount : u.read l.count = (x.order.length : ℝ) := by
      have hne : l.count ≠ l.endAddr x := by
        unfold count endAddr orderEnd orderStart rowOffset base scratch; omega
      simpa [u, Tape.write, hne] using hs.count
    have hretained : u.read l.retainedCount = (x.retained.length : ℝ) := by
      have hne : l.retainedCount ≠ l.endAddr x := by
        unfold retainedCount endAddr orderEnd orderStart rowOffset base scratch; omega
      simpa [u, Tape.write, hne] using hs.retainedCount
    change (l.coding.decode u.read).2 0 = _
    rw [l.decode_tail x u.read hsize hcount hretained]
    simp [u, Tape.write, hv]

/-- The generated instruction graph solves the exact mathematical fold in
the stated number of native real RAM instructions, including halt. -/
theorem solvable (e : Expr) (hread : e.maxRead ≤ l.args)
    (hscratch : e.scratchWords ≤ l.scratchWords)
    (spec : IOSpec l.Input ℝ) (correct : ∀ x, spec.valid x (l.evaluate e x)) :
    letI := l.coding
    sem.SolvableWithin spec (l.work e) := by
  letI := l.coding
  apply CodeFragment.solvableWithin (l.foldCode e) sem .halt (fun _ => rfl)
  intro x
  obtain ⟨u, hu, hout⟩ := l.fold_run e hread hscratch x
  refine ⟨u, l.work e x - 1, hu, ?_, by unfold work; omega⟩
  change spec.valid x (l.tapeCoding.decode u)
  rw [hout]
  exact correct x

end Engine.NativeReal.FoldLayout
