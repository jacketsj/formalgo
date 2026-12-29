import Engine.NativeRealFoldLayout

/-! The row-loading component of the native indexed backend. It is proved
independently of the reduction expression and scan order. Read-only
parameters, layout metadata and table payload are preserved. -/

namespace Engine.NativeReal.FoldLayout
open Formalgo

variable (l : FoldLayout)

/-- Locations that must retain their original input word throughout a fold. -/
def Fixed (a : Nat) : Prop :=
  (0 < a ∧ a < 1 + l.params) ∨
    a = l.start ∨ a = l.finish ∨ a = l.size ∨ a = l.count ∨
    a = l.one ∨ a = l.stride ∨ a = l.dataStart ∨ a = l.seed ∨
    a = l.retainedCount ∨ l.base ≤ a

def Stable (x : l.Input) (t : Memory) : Prop :=
  ∀ a, l.Fixed a → t.read a = (l.words x).getD a 0

namespace Fixed

variable {l : FoldLayout} {a : Nat}

theorem safe (h : l.Fixed a) : a ≠ 0 ∧ (a < l.scratch ∨ l.base ≤ a) := by
  unfold Fixed at h
  simp only [start, finish, size, count, one, stride, dataStart, seed,
    retainedCount, base, scratch, args] at *
  omega

theorem rowFrame (h : l.Fixed a) (j k : Nat) (hk : j + k ≤ l.width) :
    a ≠ l.rowPtr ∧ (a < 1 + l.params + j ∨ 1 + l.params + j + k ≤ a) := by
  unfold Fixed at h
  simp only [start, finish, size, count, one, stride, dataStart, seed, retainedCount, rowPtr,
    base, scratch, args] at *
  omega

end Fixed

private theorem fixed_param (j : Fin l.params) : l.Fixed (l.paramCell j) := by
  left
  unfold paramCell
  omega

private theorem fixed_payload {a : Nat} (ha : l.base ≤ a) : l.Fixed a := by
  unfold Fixed
  tauto

theorem not_fixed_acc : ¬ l.Fixed 0 := by
  simp [Fixed, start, finish, size, count, one, stride, dataStart, seed,
    retainedCount, base, scratch, args]

theorem not_fixed_ptr : ¬ l.Fixed l.ptr := by
  simp [Fixed, ptr, start, finish, size, count, one, stride, dataStart, seed,
    retainedCount, base, scratch, args]
  omega

theorem not_fixed_flag : ¬ l.Fixed l.flag := by
  simp [Fixed, flag, start, finish, size, count, one, stride, dataStart, seed,
    retainedCount, base, scratch, args]
  omega

theorem not_fixed_index : ¬ l.Fixed l.index := by
  simp [Fixed, index, start, finish, size, count, one, stride, dataStart, seed,
    retainedCount, base, scratch, args]
  omega

theorem not_fixed_rowPtr : ¬ l.Fixed l.rowPtr := by
  simp [Fixed, rowPtr, start, finish, size, count, one, stride, dataStart, seed,
    retainedCount, base, scratch, args]
  omega

namespace Stable

variable {l : FoldLayout} {x : l.Input} {t : Memory}

theorem write (h : l.Stable x t) (a : Nat) (v : ℝ) (ha : ¬ l.Fixed a) :
    l.Stable x (t.write a v) := by
  intro b hb
  have hn : b ≠ a := by rintro rfl; exact ha hb
  simpa [Tape.write, hn] using h b hb

theorem param (h : l.Stable x t) (j : Fin l.params) :
    t.read (l.paramCell j) = x.parameters j :=
  (h _ (l.fixed_param j)).trans (l.param_read x j)

theorem start (h : l.Stable x t) : t.read l.start = l.orderStart x := by
  rw [h _ (by simp [Fixed]), l.start_read]

theorem finish (h : l.Stable x t) : t.read l.finish = l.endAddr x := by
  rw [h _ (by simp [Fixed]), l.finish_read]

theorem size (h : l.Stable x t) : t.read l.size = x.n := by
  rw [h _ (by simp [Fixed]), l.size_read]

theorem count (h : l.Stable x t) : t.read l.count = x.order.length := by
  rw [h _ (by simp [Fixed]), l.count_read]

theorem retainedCount (h : l.Stable x t) : t.read l.retainedCount = x.retained.length := by
  rw [h _ (by simp [Fixed]), l.retainedCount_read]

theorem one (h : l.Stable x t) : t.read l.one = 1 := by
  rw [h _ (by simp [Fixed]), l.one_read]

theorem stride (h : l.Stable x t) : t.read l.stride = l.width := by
  rw [h _ (by simp [Fixed]), l.stride_read]

theorem dataStart (h : l.Stable x t) : t.read l.dataStart = l.base := by
  rw [h _ (by simp [Fixed]), l.dataStart_read]

theorem row (h : l.Stable x t) (i : Fin x.n) (j : Fin l.width) :
    t.read (l.rowAddr i.val j.val) = x.rows i j := by
  rw [h _ (l.fixed_payload (by unfold rowAddr rowOffset; omega)), l.row_read]

theorem order (h : l.Stable x t) (j : Fin x.order.length) :
    t.read (l.orderStart x + j.val) = (x.order[j].val : ℝ) := by
  rw [h _ (l.fixed_payload (by unfold orderStart rowOffset; omega)), l.order_read]

end Stable

/-- Load a fixed-width consecutive slice of a row, starting at a natural
address in the row pointer register. -/
def loadRows (j : Nat) : Nat → Code
  | 0 => .skip Instruction
  | n + 1 =>
    ((load (1 + l.params + j) l.rowPtr).thenDo (binary .add l.rowPtr l.rowPtr l.one)).thenDo
      (loadRows (j + 1) n)

/-- The slice is loaded using two instructions per coordinate. The input
table is immutable and every address outside the row-register slice and
row pointer is preserved. -/
theorem loadRows_runs (x : l.Input) (i : Fin x.n) (t : Memory) (j n : Nat)
    (hn : j + n ≤ l.width) (h : l.Stable x t) (hp : t.read l.rowPtr = l.rowAddr i.val j) :
    ∃ u, (l.loadRows j n).Runs sem t u (2 * n) ∧ l.Stable x u ∧
      u.read l.rowPtr = l.rowAddr i.val (j + n) ∧
      (∀ k : Fin l.width, j ≤ k.val → k.val < j + n → u.read (l.rowCell k) = x.rows i k) ∧
      ∀ a, a ≠ l.rowPtr → a < 1 + l.params + j ∨ 1 + l.params + j + n ≤ a →
        u.read a = t.read a := by
  induction n generalizing j t with
  | zero =>
    exact ⟨t, CodeFragment.runs_skip sem t, h, hp, fun k h₁ h₂ => by omega, fun _ _ _ => rfl⟩
  | succ n ih =>
    let c := 1 + l.params + j
    let k : Fin l.width := ⟨j, by omega⟩
    let t₁ := t.write c (x.rows i k)
    have hr₁ : (load c l.rowPtr).Runs sem t t₁ 1 := by
      have he : t.read (l.rowAddr i.val j) = x.rows i k := h.row i k
      simpa only [t₁, he] using load_runs t c l.rowPtr (l.rowAddr i.val j) hp
    have hfixed : ¬ l.Fixed c := by
      intro hc
      have := hc.rowFrame j (n + 1) hn
      unfold c at this
      omega
    have h₁ : l.Stable x t₁ := h.write c _ hfixed
    have hp₁ : t₁.read l.rowPtr = l.rowAddr i.val j := by
      have hne : l.rowPtr ≠ c := by unfold c rowPtr args; omega
      simp [t₁, Tape.write, hne, hp]
    let t₂ := t₁.write l.rowPtr (l.rowAddr i.val (j + 1) : ℝ)
    have hr₂ : (binary .add l.rowPtr l.rowPtr l.one).Runs sem t₁ t₂ 1 := by
      have he : evalOp .add (t₁.read l.rowPtr) (t₁.read l.one) =
          (l.rowAddr i.val (j + 1) : ℝ) := by
        rw [hp₁, h₁.one]
        simp [evalOp, rowAddr, Nat.cast_add]
        ring
      simpa only [t₂, he] using binary_runs t₁ .add l.rowPtr l.rowPtr l.one
    have h₂ : l.Stable x t₂ := h₁.write _ _ l.not_fixed_rowPtr
    have hp₂ : t₂.read l.rowPtr = l.rowAddr i.val (j + 1) := by simp [t₂, Tape.write]
    obtain ⟨u, hu, hs, hp', rows, frame⟩ := ih t₂ (j + 1) (by omega) h₂ hp₂
    refine ⟨u, ?_, hs, by simpa [Nat.add_assoc, Nat.add_comm 1 n] using hp', ?_, ?_⟩
    · rw [show 2 * (n + 1) = 1 + 1 + 2 * n by omega]
      exact (hr₁.thenDo hr₂).thenDo hu
    · intro a ha ha'
      by_cases hj : a.val = j
      · have hc : l.rowCell a = c := by unfold rowCell c; rw [hj]
        have hne : l.rowCell a ≠ l.rowPtr := by unfold rowCell rowPtr args; omega
        rw [frame _ hne (.inl (by unfold c at hc; omega))]
        have hk : a = k := Fin.ext hj
        rw [show t₂.read (l.rowCell a) = x.rows i k by
          have hne' : c ≠ l.rowPtr := hc ▸ hne
          simp [t₂, t₁, Tape.write, hc, hne'], hk]
      · exact rows a (by omega) (by omega)
    · intro a hne hspan
      have hc : a ≠ c := by unfold c; omega
      rw [frame _ hne (by omega)]
      simp [t₂, t₁, Tape.write, hne, hc]

end Engine.NativeReal.FoldLayout
