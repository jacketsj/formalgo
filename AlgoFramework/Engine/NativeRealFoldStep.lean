import Engine.NativeRealFoldRead

/-! One iteration of the indexed fold. The scan cursor descends through
the index list, loads that row, executes a compiled scalar update, and
refreshes the loop guard. All pointer operations are verified on natural
addresses embedded in real cells. -/

namespace Engine.NativeReal.FoldLayout
open Formalgo

variable (l : FoldLayout)

def Scan (x : l.Input) (t : Memory) (remaining : Nat) (s : ℝ) : Prop :=
  l.Stable x t ∧ t.read 0 = s ∧
    t.read l.ptr = ((l.orderStart x + remaining : Nat) : ℝ) ∧
    t.read l.flag = (if remaining = 0 then 0 else 1)

/-- Seek backwards by one position and compute the address of the selected row. -/
def seekRow : Code :=
  (((binary .sub l.ptr l.ptr l.one).thenDo (load l.index l.ptr)).thenDo
    (binary .mul l.rowPtr l.index l.stride)).thenDo
      (binary .add l.rowPtr l.rowPtr l.dataStart)

theorem seekRow_runs (x : l.Input) (k : Fin x.order.length) (t : Memory) (s : ℝ)
    (h : l.Scan x t (k.val + 1) s) :
    ∃ u, l.seekRow.Runs sem t u 4 ∧ l.Stable x u ∧ u.read 0 = s ∧
      u.read l.ptr = ((l.orderStart x + k.val : Nat) : ℝ) ∧
      u.read l.rowPtr = (l.rowAddr x.order[k].val 0 : ℝ) := by
  rcases h with ⟨hs, ha, hp, _⟩
  let address := l.orderStart x + k.val
  let i := x.order[k]
  let t₁ := t.write l.ptr (address : ℝ)
  have hsub : evalOp .sub (t.read l.ptr) (t.read l.one) = (address : ℝ) := by
    rw [hp, hs.one]
    simp [evalOp, address, Nat.cast_add]
    ring
  have hr₁ : (binary .sub l.ptr l.ptr l.one).Runs sem t t₁ 1 := by
    simpa only [t₁, hsub] using binary_runs t .sub l.ptr l.ptr l.one
  have hs₁ : l.Stable x t₁ := hs.write _ _ l.not_fixed_ptr
  have hp₁ : t₁.read l.ptr = (address : ℝ) := by simp [t₁, Tape.write]
  let t₂ := t₁.write l.index (i.val : ℝ)
  have hr₂ : (load l.index l.ptr).Runs sem t₁ t₂ 1 := by
    have hv : t₁.read address = (i.val : ℝ) := hs₁.order k
    simpa only [t₂, hv] using load_runs t₁ l.index l.ptr address hp₁
  have hs₂ : l.Stable x t₂ := hs₁.write _ _ l.not_fixed_index
  let offset := i.val * l.width
  let t₃ := t₂.write l.rowPtr (offset : ℝ)
  have hmul : evalOp .mul (t₂.read l.index) (t₂.read l.stride) = (offset : ℝ) := by
    rw [hs₂.stride]
    simp [t₂, Tape.write, evalOp, offset]
  have hr₃ : (binary .mul l.rowPtr l.index l.stride).Runs sem t₂ t₃ 1 := by
    simpa only [t₃, hmul] using binary_runs t₂ .mul l.rowPtr l.index l.stride
  have hs₃ : l.Stable x t₃ := hs₂.write _ _ l.not_fixed_rowPtr
  let t₄ := t₃.write l.rowPtr (l.rowAddr i.val 0 : ℝ)
  have hadd : evalOp .add (t₃.read l.rowPtr) (t₃.read l.dataStart) =
      (l.rowAddr i.val 0 : ℝ) := by
    rw [hs₃.dataStart]
    simp [t₃, Tape.write, evalOp, rowAddr, rowOffset, offset, add_comm]
  have hr₄ : (binary .add l.rowPtr l.rowPtr l.dataStart).Runs sem t₃ t₄ 1 := by
    simpa only [t₄, hadd] using binary_runs t₃ .add l.rowPtr l.rowPtr l.dataStart
  refine ⟨t₄, ((hr₁.thenDo hr₂).thenDo hr₃).thenDo hr₄,
    hs₃.write _ _ l.not_fixed_rowPtr, ?_, ?_, ?_⟩
  · have hne : 0 ≠ l.ptr := by unfold ptr args; omega
    have hne' : 0 ≠ l.rowPtr := by unfold rowPtr; omega
    have hne'' : 0 ≠ l.index := by unfold index; omega
    simpa [t₄, t₃, t₂, t₁, Tape.write, hne, hne', hne''] using ha
  · have hne : l.ptr ≠ l.rowPtr := by unfold ptr rowPtr; omega
    have hne' : l.ptr ≠ l.index := by unfold ptr index; omega
    simpa [t₄, t₃, t₂, Tape.write, hne, hne', address] using hp₁
  · simp [t₄, Tape.write, i]

/-- The argument registers hold precisely the mathematical accumulator,
parameters and currently selected row. -/
theorem argument_read (x : l.Input) (i : Fin x.n) (s : ℝ) (t : Memory)
    (hs : l.Stable x t) (ha : t.read 0 = s)
    (hr : ∀ j : Fin l.width, t.read (l.rowCell j) = x.rows i j)
    (a : Nat) (h : a < l.args) : t.read a = (l.arguments x i s).getD a 0 := by
  by_cases hzero : a = 0
  · subst a
    rw [ha, l.arguments_acc]
  by_cases hparam : a < 1 + l.params
  · let j : Fin l.params := ⟨a - 1, by omega⟩
    have he : l.paramCell j = a := by unfold paramCell j; simp; omega
    rw [← he, hs.param, l.arguments_param]
  · let j : Fin l.width := ⟨a - (1 + l.params), by unfold args at h; omega⟩
    have he : l.rowCell j = a := by unfold rowCell j; simp; omega
    rw [← he, hr, l.arguments_row]

def step (e : Expr) : Code :=
  ((l.seekRow.thenDo (l.loadRows 0 l.width)).thenDo
    (e.compile 0 l.scratch)).thenDo (binary .less l.flag l.start l.ptr)

def stepWork (e : Expr) : Nat := 5 + 2 * l.width + e.work

theorem step_runs (e : Expr) (hread : e.maxRead ≤ l.args)
    (hscratch : e.scratchWords ≤ l.scratchWords)
    (x : l.Input) (k : Fin x.order.length) (t : Memory) (s : ℝ)
    (h : l.Scan x t (k.val + 1) s) :
    ∃ u, (l.step e).Runs sem t u (l.stepWork e) ∧
      l.Scan x u k.val (e.eval fun a => (l.arguments x x.order[k] s).getD a 0) := by
  obtain ⟨t₁, h₁, hs₁, ha₁, hp₁, rowPtr₁⟩ := l.seekRow_runs x k t s h
  obtain ⟨t₂, h₂, hs₂, _, rows, frame⟩ :=
    l.loadRows_runs x x.order[k] t₁ 0 l.width (by omega) hs₁ rowPtr₁
  have ha₂ : t₂.read 0 = s := by
    rw [frame 0 (by unfold rowPtr args; omega) (.inl (by omega)), ha₁]
  have hp₂ : t₂.read l.ptr = ((l.orderStart x + k.val : Nat) : ℝ) := by
    rw [frame l.ptr (by unfold ptr rowPtr; omega) (.inr (by unfold ptr args; omega)), hp₁]
  obtain ⟨t₃, h₃, ha₃, frame₃⟩ :=
    e.compile_runs t₂ 0 l.scratch (by unfold scratch; omega) (by unfold scratch args; omega)
  have hs₃ : l.Stable x t₃ := by
    intro a hf
    obtain ⟨hne, hrange⟩ := hf.safe
    rw [frame₃ a hne (hrange.imp id (by unfold base; omega)), hs₂ a hf]
  have ha₃' : t₃.read 0 = e.eval (fun a => (l.arguments x x.order[k] s).getD a 0) := by
    rw [ha₃]
    apply e.eval_congr
    intro a ha
    exact l.argument_read x x.order[k] s t₂ hs₂ ha₂
      (fun j => rows j (Nat.zero_le _) (by simp [j.isLt])) a (ha.trans_le hread)
  have hp₃ : t₃.read l.ptr = ((l.orderStart x + k.val : Nat) : ℝ) := by
    rw [frame₃ _ (by unfold ptr args; omega) (.inl (by unfold scratch ptr; omega)), hp₂]
  let v : ℝ := if k.val = 0 then 0 else 1
  have he : evalOp .less (t₃.read l.start) (t₃.read l.ptr) = v := by
    rw [hs₃.start, hp₃]
    simp [evalOp, v, Nat.pos_iff_ne_zero]
  let u := t₃.write l.flag v
  have h₄ : (binary .less l.flag l.start l.ptr).Runs sem t₃ u 1 := by
    simpa only [u, he] using binary_runs t₃ .less l.flag l.start l.ptr
  refine ⟨u, ?_, hs₃.write _ _ l.not_fixed_flag, ?_, ?_, ?_⟩
  · rw [show l.stepWork e = 4 + 2 * l.width + e.work + 1 by unfold stepWork; omega]
    exact ((h₁.thenDo h₂).thenDo h₃).thenDo h₄
  · simpa [u, Tape.write, flag, args] using ha₃'
  · simpa [u, Tape.write, flag, ptr] using hp₃
  · simp [u, Tape.write, v]

end Engine.NativeReal.FoldLayout
