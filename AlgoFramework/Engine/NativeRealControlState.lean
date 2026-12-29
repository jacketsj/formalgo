import Engine.NativeRealFold

/-! A native indexed fold can be called repeatedly while scalar
parameters change. The row table, list of indices, dimensions and
retained source payload stay immutable. These lemmas separate that
dataset from the changing scalar register state. -/

namespace Engine.NativeReal
open Formalgo

structure Registers (params : Nat) where
  acc : ℝ
  paramsValue : Fin params → ℝ

namespace Registers

variable {p : Nat}

def read (s : Registers p) (a : Nat) : ℝ :=
  (s.acc :: List.ofFn s.paramsValue).getD a 0

def setAcc (s : Registers p) (v : ℝ) : Registers p := { s with acc := v }

noncomputable def setParam (s : Registers p) (j : Fin p) (v : ℝ) : Registers p :=
  { s with paramsValue := Function.update s.paramsValue j v }

@[simp] theorem read_acc (s : Registers p) : s.read 0 = s.acc := rfl

theorem read_param (s : Registers p) (j : Fin p) :
    s.read (1 + j.val) = s.paramsValue j := by
  unfold read
  rw [show 1 + j.val = j.val + 1 by omega]
  rw [List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
    List.getElem?_eq_getElem (by simp [j.isLt]), List.getElem_ofFn, Option.getD_some]

end Registers

namespace FoldLayout
variable (l : FoldLayout)

/-- Change the scalar state used by one fold invocation, keeping all row
and source data intact. -/
def withRegisters (x : l.Input) (s : Registers l.params) : l.Input :=
  { x with parameters := s.paramsValue, initial := s.acc }

def initialRegisters (x : l.Input) : Registers l.params := ⟨x.initial, x.parameters⟩

/-- Cells belonging to the dataset, excluding all mutable registers and
the seed installed before an individual scan. -/
def Immutable (a : Nat) : Prop :=
  a = l.start ∨ a = l.finish ∨ a = l.size ∨ a = l.count ∨
  a = l.one ∨ a = l.stride ∨ a = l.dataStart ∨ a = l.retainedCount ∨ l.base ≤ a

def Dataset (x : l.Input) (t : Memory) : Prop :=
  ∀ a, l.Immutable a → t.read a = (l.words x).getD a 0

def Holds (x : l.Input) (t : Memory) (s : Registers l.params) : Prop :=
  l.Dataset x t ∧ t.read 0 = s.acc ∧ ∀ j, t.read (l.paramCell j) = s.paramsValue j

theorem immutable_fixed {a : Nat} (h : l.Immutable a) : l.Fixed a := by
  unfold Immutable at h
  unfold Fixed
  tauto

theorem immutable_safe {a : Nat} (h : l.Immutable a) :
    a ≠ 0 ∧ a ≠ l.seed ∧ (a < l.scratch ∨ l.base ≤ a) := by
  simp only [Immutable, start, finish, size, count, one, stride, dataStart, retainedCount,
    seed, scratch, base, args] at *
  omega

theorem immutable_param_ne {a : Nat} (h : l.Immutable a) (j : Fin l.params) :
    a ≠ l.paramCell j := by
  simp only [Immutable, start, finish, size, count, one, stride, dataStart, retainedCount,
    paramCell, scratch, base, args] at *
  omega

-- Reuse the private layout implementation only at this representation lemma.
-- Callers can use the public immutable-cell law below.
open private FoldLayout.registerWords FoldLayout.prefix_length from Engine.NativeRealFoldLayout

private theorem payload_congr (x : l.Input) (s : Registers l.params) (a : Nat)
    (h : l.base ≤ a) :
    (l.words (l.withRegisters x s)).getD a 0 = (l.words x).getD a 0 := by
  simp only [words, List.append_assoc, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (l₁ := FoldLayout.registerWords l (l.withRegisters x s))
      (by simpa using h),
    List.getElem?_append_right (l₁ := FoldLayout.registerWords l x) (by simpa using h)]
  simp only [FoldLayout.prefix_length]
  rfl

/-- Every fixed data cell has the same value when the scalar parameters
and initial accumulator change. -/
theorem words_immutable (x : l.Input) (s : Registers l.params) (a : Nat)
    (h : l.Immutable a) :
    (l.words (l.withRegisters x s)).getD a 0 = (l.words x).getD a 0 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  · rw [l.start_read, l.start_read]; rfl
  · rw [l.finish_read, l.finish_read]; rfl
  · rw [l.size_read, l.size_read]; rfl
  · rw [l.count_read, l.count_read]; rfl
  · rw [l.one_read, l.one_read]
  · rw [l.stride_read, l.stride_read]
  · rw [l.dataStart_read, l.dataStart_read]
  · rw [l.retainedCount_read, l.retainedCount_read]; rfl
  · exact l.payload_congr x s a h

namespace Dataset

variable {l : FoldLayout} {x : l.Input} {t u : Memory}

theorem ofStable (h : l.Stable x t) : l.Dataset x t :=
  fun a ha => h a (l.immutable_fixed ha)

theorem transfer (h : l.Dataset x t) (s : Registers l.params) :
    l.Dataset (l.withRegisters x s) t :=
  fun a ha => (h a ha).trans (l.words_immutable x s a ha).symm

theorem untransfer (s : Registers l.params) (h : l.Dataset (l.withRegisters x s) t) :
    l.Dataset x t := fun a ha => (h a ha).trans (l.words_immutable x s a ha)

theorem frame (h : l.Dataset x t) (keep : ∀ a, l.Immutable a → u.read a = t.read a) :
    l.Dataset x u := fun a ha => (keep a ha).trans (h a ha)

theorem write (h : l.Dataset x t) (a : Nat) (v : ℝ) (ha : ¬ l.Immutable a) :
    l.Dataset x (t.write a v) := by
  apply h.frame
  intro b hb
  have hne : b ≠ a := by rintro rfl; exact ha hb
  simp [Tape.write, hne]

theorem start (h : l.Dataset x t) : t.read l.start = l.orderStart x :=
  (h _ (by simp [Immutable])).trans (l.start_read x)
theorem finish (h : l.Dataset x t) : t.read l.finish = l.endAddr x :=
  (h _ (by simp [Immutable])).trans (l.finish_read x)
theorem count (h : l.Dataset x t) : t.read l.count = x.order.length :=
  (h _ (by simp [Immutable])).trans (l.count_read x)
theorem one (h : l.Dataset x t) : t.read l.one = 1 :=
  (h _ (by simp [Immutable])).trans (l.one_read x)

theorem stable (h : l.Dataset x t) (s : Registers l.params)
    (hp : ∀ j, t.read (l.paramCell j) = s.paramsValue j)
    (hs : t.read l.seed = s.acc) : l.Stable (l.withRegisters x s) t := by
  intro a ha
  have hcases : (0 < a ∧ a < 1 + l.params) ∨ a = l.seed ∨ l.Immutable a := by
    unfold Fixed at ha
    unfold Immutable
    tauto
  rcases hcases with hpar | rfl | hdata
  · let j : Fin l.params := ⟨a-1, by omega⟩
    have hj : l.paramCell j = a := by unfold paramCell j; simp; omega
    rw [← hj, hp, l.param_read]
    rfl
  · rw [hs, l.seed_read]
    rfl
  · exact h.transfer s a hdata

end Dataset

namespace Holds

variable {l : FoldLayout} {x : l.Input} {t : Memory} {s : Registers l.params}

theorem read (h : l.Holds x t s) (a : Nat) (ha : a < 1 + l.params) :
    t.read a = s.read a := by
  by_cases hzero : a = 0
  · subst a
    rw [h.2.1, Registers.read_acc]
  · let j : Fin l.params := ⟨a-1, by omega⟩
    have he : l.paramCell j = a := by unfold paramCell j; simp; omega
    rw [← he, h.2.2]
    exact (Registers.read_param s j).symm

theorem setAcc (h : l.Holds x t s) (v : ℝ) :
    l.Holds x (t.write 0 v) (s.setAcc v) := by
  refine ⟨h.1.write _ _ (fun hf => (l.immutable_safe hf).1 rfl), ?_, ?_⟩
  · simp [Tape.write, Registers.setAcc]
  · intro j
    have hn : l.paramCell j ≠ 0 := by unfold paramCell; omega
    simpa [Tape.write, hn, Registers.setAcc] using h.2.2 j

theorem setParam (h : l.Holds x t s) (j : Fin l.params) (v : ℝ) :
    l.Holds x (t.write (l.paramCell j) v) (s.setParam j v) := by
  refine ⟨h.1.write _ _ (fun hf => l.immutable_param_ne hf j rfl), ?_, ?_⟩
  · have hn : 0 ≠ l.paramCell j := by unfold paramCell; omega
    simpa [Tape.write, hn, Registers.setParam] using h.2.1
  · intro k
    have he : l.paramCell k = l.paramCell j ↔ k = j := by
      simp [paramCell, Fin.ext_iff]
    simp [Tape.write, he, Registers.setParam, Function.update, h.2.2]

end Holds

/-- Every input starts with its declared scalar register values installed. -/
theorem initial_holds (x : l.Input) :
    l.Holds x (l.tapeCoding.encode x) (l.initialRegisters x) := by
  refine ⟨fun a _ => l.initialTape_read x a, ?_, ?_⟩
  · rw [l.initialTape_read, l.initial_read]; rfl
  · intro j
    rw [l.initialTape_read, l.param_read]; rfl

end FoldLayout
end Engine.NativeReal
