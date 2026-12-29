import Engine.CodeFragment
import Formalgo.Core.RealRAM

/-! Straight-line scalar expressions on actual real-valued RAM cells. The
compiler uses the native real operation set, including field division. This
is independent of the natural-valued portable IR and has no word-width
interpretation. -/

namespace Engine.NativeReal

open Formalgo

abbrev Op := {op : RealRAM.Operation // op ∈ [.less, .add, .sub, .mul, .div]}
abbrev Instruction := RAM.Instruction Nat ℝ (RAM.Arithmetic Nat Op)
abbrev Code := CodeFragment Instruction
abbrev Memory := Tape Nat ℝ

noncomputable abbrev machine := RealRAM.withDivision
noncomputable abbrev sem := machine.semantics

noncomputable def evalOp (op : RealRAM.Operation) (a b : ℝ) : ℝ :=
  match op with
  | .less => if a < b then 1 else 0
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .div => a / b

def operation (op : RealRAM.Operation) : Op := ⟨op, by cases op <;> simp⟩

def constant (dst : Nat) (v : ℝ) : Code := .single (.const dst v)
def copy (dst src : Nat) : Code := .single (.copy dst src)
def binary (op : RealRAM.Operation) (dst l r : Nat) : Code :=
  .single (.extension (.apply (operation op) dst l r))
def load (dst pointer : Nat) : Code := .single (.load dst pointer)
def store (pointer src : Nat) : Code := .single (.store pointer src)
def equal (l r : Nat) : Instruction := .extension (.equal l r)

theorem constant_runs (t : Memory) (dst : Nat) (v : ℝ) :
    (constant dst v).Runs sem t (t.write dst v) 1 := CodeFragment.runs_single rfl

theorem copy_runs (t : Memory) (dst src : Nat) :
    (copy dst src).Runs sem t (t.write dst (t.read src)) 1 := CodeFragment.runs_single rfl

theorem binary_runs (t : Memory) (op : RealRAM.Operation) (dst l r : Nat) :
    (binary op dst l r).Runs sem t (t.write dst (evalOp op (t.read l) (t.read r))) 1 := by
  apply CodeFragment.runs_single (b := true)
  cases op <;> rfl

/-- Addresses are exact naturals in real cells. These laws explicitly require
such a value in the pointer cell before a load or store can run. -/
theorem address (i : Nat) : machine.toAddress? (i : ℝ) = some i := by
  simp [RealRAM.withDivision, realRAM]

theorem load_runs (t : Memory) (dst pointer i : Nat) (h : t.read pointer = (i : ℝ)) :
    (load dst pointer).Runs sem t (t.write dst (t.read i)) 1 := by
  apply CodeFragment.runs_single (b := true)
  simp [RAM.semantics, h, address]

theorem store_runs (t : Memory) (pointer src i : Nat) (h : t.read pointer = (i : ℝ)) :
    (store pointer src).Runs sem t (t.write i (t.read src)) 1 := by
  apply CodeFragment.runs_single (b := true)
  simp [RAM.semantics, h, address]

theorem equal_true (t : Memory) (l r : Nat) (h : t.read l = t.read r) :
    sem.exec (equal l r) t = (some true, t) := by
  simp [equal, RAM.semantics, RealRAM.withDivision, realRAM, RAM.arithmetic, h]

theorem equal_false (t : Memory) (l r : Nat) (h : t.read l ≠ t.read r) :
    sem.exec (equal l r) t = (some false, t) := by
  simp [equal, RAM.semantics, RealRAM.withDivision, realRAM, RAM.arithmetic, h]

/-- A native real expression reading a fixed set of scalar cells. -/
inductive Expr where
  | lit (v : ℝ)
  | slot (i : Nat)
  | app (op : RealRAM.Operation) (a b : Expr)

namespace Expr

noncomputable def eval (read : Nat → ℝ) : Expr → ℝ
  | .lit v => v
  | .slot i => read i
  | .app op a b => evalOp op (eval read a) (eval read b)

def maxRead : Expr → Nat
  | .lit _ => 0
  | .slot i => i + 1
  | .app _ a b => max a.maxRead b.maxRead

/-- Number of scratch cells reserved above the base of expression storage. -/
def scratchWords : Expr → Nat
  | .lit _ | .slot _ => 0
  | .app _ a b => 2 + max a.scratchWords b.scratchWords

def work : Expr → Nat
  | .lit _ | .slot _ => 1
  | .app _ a b => a.work + b.work + 1

theorem eval_congr (e : Expr) (x y : Nat → ℝ)
    (h : ∀ i < e.maxRead, x i = y i) : e.eval x = e.eval y := by
  induction e with
  | lit _ => rfl
  | slot i => exact h i (Nat.lt_succ_self _)
  | app op a b ia ib =>
    simp only [eval]
    rw [ia (fun i hi => h i (hi.trans_le (le_max_left _ _))),
      ib (fun i hi => h i (hi.trans_le (le_max_right _ _)))]

/-- Binary expressions share a scratch range between children. The target
may be an input cell because the expression's reads complete before the
final arithmetic operation writes it. -/
def compile : Expr → Nat → Nat → Code
  | .lit v, dst, _ => constant dst v
  | .slot i, dst, _ => copy dst i
  | .app op a b, dst, scratch =>
    ((compile a scratch (scratch + 2)).thenDo
      (compile b (scratch + 1) (scratch + 2))).thenDo
        (binary op dst scratch (scratch + 1))

/-- The generated expression code preserves all unrelated input and scratch
cells below the allocated scratch range, and uses one instruction per node. -/
theorem compile_runs (e : Expr) (t : Memory) (dst scratch : Nat)
    (hread : e.maxRead ≤ scratch) (hdst : dst < scratch) :
    ∃ u, (e.compile dst scratch).Runs sem t u e.work ∧
      u.read dst = e.eval t.read ∧
      ∀ i, i ≠ dst → i < scratch ∨ scratch + e.scratchWords ≤ i → u.read i = t.read i := by
  induction e generalizing t dst scratch with
  | lit v =>
    exact ⟨_, constant_runs t dst v, by simp [Tape.write, eval],
      fun i h _ => by simp [Tape.write, h]⟩
  | slot i =>
    exact ⟨_, copy_runs t dst i, by simp [Tape.write, eval],
      fun j h _ => by simp [Tape.write, h]⟩
  | app op a b ia ib =>
    have ha : a.maxRead ≤ scratch := (le_max_left _ _).trans hread
    have hb : b.maxRead ≤ scratch := (le_max_right _ _).trans hread
    obtain ⟨t₁, hr₁, out₁, keep₁⟩ := ia t scratch (scratch + 2) (by omega) (by omega)
    obtain ⟨t₂, hr₂, out₂, keep₂⟩ := ib t₁ (scratch + 1) (scratch + 2) (by omega) (by omega)
    have hleft : t₂.read scratch = a.eval t.read :=
      (keep₂ scratch (by omega) (.inl (by omega))).trans out₁
    have hright : t₂.read (scratch + 1) = b.eval t.read := out₂.trans
      (eval_congr b t₁.read t.read (fun i hi => keep₁ i (by omega) (.inl (by omega))))
    let out := t₂.write dst (evalOp op (t₂.read scratch) (t₂.read (scratch + 1)))
    refine ⟨out, (hr₁.thenDo hr₂).thenDo (binary_runs t₂ op dst scratch (scratch + 1)), ?_, ?_⟩
    · simp [out, Tape.write, eval, hleft, hright]
    · intro i hne hi
      simp only [out, Tape.write, if_neg hne]
      rcases hi with hi | hi
      · exact (keep₂ i (by omega) (.inl (by omega))).trans
          (keep₁ i (by omega) (.inl (by omega)))
      · change scratch + (2 + max a.scratchWords b.scratchWords) ≤ i at hi
        have hia : scratch + 2 + a.scratchWords ≤ i := by omega
        have hib : scratch + 2 + b.scratchWords ≤ i := by omega
        exact (keep₂ i (by omega) (.inr hib)).trans (keep₁ i (by omega) (.inr hia))

end Expr
end Engine.NativeReal
