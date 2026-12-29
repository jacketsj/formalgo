import Engine.NativeRealScalar
import Formalgo.Core.Code.Real
import Mathlib.Tactic

/-! Input convention for a native-real indexed reduction. The dimension is
a run-time natural number. A list of valid indices selects rows of a finite
real table; ordinary scalar parameters and an initial accumulator are stored
in fixed cells. The tape code includes a fixed-size register/scratch prefix,
then a row-major table and the index list. Every address used by the loop is
an exact natural-valued real. -/

namespace Engine.NativeReal
open Formalgo

structure IndexedInput (width params : Nat) where
  n : Nat
  rows : Fin n → Fin width → ℝ
  order : List (Fin n)
  parameters : Fin params → ℝ
  initial : ℝ
  /-- Unused original input words, retained for faithful source coding. -/
  retained : List ℝ

structure FoldLayout where
  width : Nat
  params : Nat
  scratchWords : Nat

namespace FoldLayout

variable (l : FoldLayout)

abbrev Input := IndexedInput l.width l.params

def args : Nat := 1 + l.params + l.width

def paramCell (j : Fin l.params) : Nat := 1 + j.val

def rowCell (j : Fin l.width) : Nat := 1 + l.params + j.val

def ptr : Nat := l.args
def start : Nat := l.args + 1
def finish : Nat := l.args + 2
def size : Nat := l.args + 3
def count : Nat := l.args + 4
def flag : Nat := l.args + 5
def one : Nat := l.args + 6
def stride : Nat := l.args + 7
def dataStart : Nat := l.args + 8
def rowPtr : Nat := l.args + 9
def index : Nat := l.args + 10
def seed : Nat := l.args + 11
def retainedCount : Nat := l.args + 12
def scratch : Nat := l.args + 13
def base : Nat := l.scratch + l.scratchWords

def rowOffset (i : Nat) : Nat := l.base + i * l.width

def rowAddr (i j : Nat) : Nat := l.rowOffset i + j

def orderStart (x : l.Input) : Nat := l.rowOffset x.n

def orderEnd (x : l.Input) : Nat := l.orderStart x + x.order.length
def endAddr (x : l.Input) : Nat := l.orderEnd x + x.retained.length

def forExpr (width params : Nat) (e : Expr) : FoldLayout := ⟨width, params, e.scratchWords⟩

/-- Mathematical view of the scalar registers consumed by an update. -/
noncomputable def arguments (x : l.Input) (i : Fin x.n) (s : ℝ) : List ℝ :=
  s :: (List.ofFn x.parameters ++ List.ofFn (x.rows i))

/-- The mathematical indexed right fold computed by the native backend. -/
noncomputable def evaluate (e : Expr) (x : l.Input) : ℝ :=
  x.order.foldr (fun i s => e.eval fun j => (l.arguments x i s).getD j 0) x.initial

private def initialArgs (x : l.Input) : List ℝ :=
  x.initial :: (List.ofFn x.parameters ++ List.replicate l.width 0)

/-- Register initialization is part of the explicit input encoding. It stores
the table offsets and original dimensions, plus the initial scan pointer.
The latter points one past the last index so the scan goes right to left. -/
private noncomputable def controls (x : l.Input) : List ℝ :=
  [l.orderEnd x, l.orderStart x, l.endAddr x, x.n, x.order.length,
    if x.order.isEmpty then 0 else 1, 1, l.width, l.base, 0, 0, x.initial, x.retained.length]

private noncomputable def registerWords (x : l.Input) : List ℝ :=
  l.initialArgs x ++ l.controls x ++ List.replicate l.scratchWords 0

/-- The row-major table. The index bounds provide the nonzero width if the
table has at least one flattened entry. -/
private def dataWords (x : l.Input) : List ℝ :=
  List.ofFn (n := x.n * l.width) fun i =>
    have hw : 0 < l.width := Nat.pos_of_ne_zero (by
      intro h
      have hi := i.isLt
      simp [h] at hi)
    x.rows ⟨i.val / l.width, (Nat.div_lt_iff_lt_mul hw).mpr i.isLt⟩
      ⟨i.val % l.width, Nat.mod_lt _ hw⟩

noncomputable def words (x : l.Input) : List ℝ :=
  l.registerWords x ++ l.dataWords x ++ x.order.map (fun i => (i.val : ℝ)) ++ x.retained

@[simp] private theorem initialArgs_length (x : l.Input) :
    (l.initialArgs x).length = l.args := by simp [initialArgs, args]; omega
@[simp] private theorem controls_length (x : l.Input) : (l.controls x).length = 13 := rfl
@[simp] private theorem prefix_length (x : l.Input) : (l.registerWords x).length = l.base := by
  simp [registerWords, base, scratch, Nat.add_assoc]
@[simp] private theorem dataWords_length (x : l.Input) :
    (l.dataWords x).length = x.n * l.width := List.length_ofFn

theorem words_length (x : l.Input) : (l.words x).length = l.endAddr x := by
  simp [words, endAddr, orderEnd, orderStart, rowOffset, Nat.add_assoc]

private theorem getD_append_left {α : Type} (xs ys : List α) (z : α) {i : Nat}
    (h : i < xs.length) : (xs ++ ys).getD i z = xs.getD i z := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem getD_append_right {α : Type} (xs ys : List α) (z : α) {i : Nat}
    (h : xs.length ≤ i) : (xs ++ ys).getD i z = ys.getD (i - xs.length) z := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right h]

@[simp] theorem arguments_length (x : l.Input) (i : Fin x.n) (s : ℝ) :
    (l.arguments x i s).length = l.args := by simp [arguments, args]; omega

@[simp] theorem arguments_acc (x : l.Input) (i : Fin x.n) (s : ℝ) :
    (l.arguments x i s).getD 0 0 = s := rfl

theorem arguments_param (x : l.Input) (i : Fin x.n) (s : ℝ) (j : Fin l.params) :
    (l.arguments x i s).getD (l.paramCell j) 0 = x.parameters j := by
  unfold arguments paramCell
  simp only [List.getD_eq_getElem?_getD, Nat.add_comm 1 j.val, List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by simp [j.isLt]), List.getElem?_eq_getElem (by simp [j.isLt]),
    List.getElem_ofFn, Option.getD_some]

theorem arguments_row (x : l.Input) (i : Fin x.n) (s : ℝ) (j : Fin l.width) :
    (l.arguments x i s).getD (l.rowCell j) 0 = x.rows i j := by
  unfold arguments rowCell
  rw [show 1 + l.params + j.val = l.params + j.val + 1 by omega]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by simp), List.length_ofFn, Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem (by simp [j.isLt]), List.getElem_ofFn, Option.getD_some]

/-- Reading any initial scalar argument has its encoded value. -/
private theorem words_arg (x : l.Input) {j : Nat} (hj : j < l.args) :
    (l.words x).getD j 0 = (l.initialArgs x).getD j 0 := by
  unfold words registerWords
  repeat rw [getD_append_left]
  all_goals simp [args] at *; omega

theorem initial_read (x : l.Input) : (l.words x).getD 0 0 = x.initial := by
  rw [l.words_arg x (by unfold args; omega)]
  rfl

theorem param_read (x : l.Input) (j : Fin l.params) :
    (l.words x).getD (l.paramCell j) 0 = x.parameters j := by
  rw [l.words_arg x (by unfold paramCell args; omega)]
  unfold initialArgs paramCell
  simp only [List.getD_eq_getElem?_getD, Nat.add_comm 1 j.val, List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by simp [j.isLt]), List.getElem?_eq_getElem (by simp [j.isLt]),
    List.getElem_ofFn, Option.getD_some]

private theorem words_control (x : l.Input) (j : Fin 13) :
    (l.words x).getD (l.args + j.val) 0 = (l.controls x).getD j.val 0 := by
  unfold words registerWords
  rw [getD_append_left, getD_append_left, getD_append_left, getD_append_left, getD_append_right]
  · simp
  all_goals simp [args] at * <;> omega

theorem ptr_read (x : l.Input) : (l.words x).getD l.ptr 0 = l.orderEnd x := by
  exact l.words_control x ⟨0, by decide⟩
theorem start_read (x : l.Input) : (l.words x).getD l.start 0 = l.orderStart x := by
  exact l.words_control x ⟨1, by decide⟩
theorem finish_read (x : l.Input) : (l.words x).getD l.finish 0 = l.endAddr x := by
  exact l.words_control x ⟨2, by decide⟩
theorem size_read (x : l.Input) : (l.words x).getD l.size 0 = x.n := by
  exact l.words_control x ⟨3, by decide⟩
theorem count_read (x : l.Input) : (l.words x).getD l.count 0 = x.order.length := by
  exact l.words_control x ⟨4, by decide⟩
theorem flag_read (x : l.Input) : (l.words x).getD l.flag 0 =
    (if x.order.isEmpty then 0 else 1) := by
  exact l.words_control x ⟨5, by decide⟩
theorem one_read (x : l.Input) : (l.words x).getD l.one 0 = 1 := by
  exact l.words_control x ⟨6, by decide⟩
theorem stride_read (x : l.Input) : (l.words x).getD l.stride 0 = l.width := by
  exact l.words_control x ⟨7, by decide⟩
theorem dataStart_read (x : l.Input) : (l.words x).getD l.dataStart 0 = l.base := by
  exact l.words_control x ⟨8, by decide⟩
theorem seed_read (x : l.Input) : (l.words x).getD l.seed 0 = x.initial := by
  exact l.words_control x ⟨11, by decide⟩
theorem retainedCount_read (x : l.Input) :
    (l.words x).getD l.retainedCount 0 = x.retained.length := by
  exact l.words_control x ⟨12, by decide⟩

private theorem row_index_lt (x : l.Input) (i : Fin x.n) (j : Fin l.width) :
    i.val * l.width + j.val < x.n * l.width := calc
  _ < (i.val + 1) * l.width := by rw [Nat.add_mul, Nat.one_mul]; omega
  _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)

/-- Every row entry is at its natural address, and no real arithmetic is
used to compute the value of the stored entry. -/
theorem row_read (x : l.Input) (i : Fin x.n) (j : Fin l.width) :
    (l.words x).getD (l.rowAddr i.val j.val) 0 = x.rows i j := by
  have hi := l.row_index_lt x i j
  rw [words, getD_append_left, getD_append_left, getD_append_right]
  · rw [prefix_length]
    have he : l.rowAddr i.val j.val - l.base = i.val * l.width + j.val := by
      unfold rowAddr rowOffset; omega
    rw [he, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi)]
    simp only [dataWords, List.getElem_ofFn, Option.getD_some]
    congr 1
    · apply Fin.ext
      change (i.val * l.width + j.val) / l.width = i.val
      rw [Nat.mul_comm i.val, Nat.mul_add_div (Nat.zero_lt_of_lt j.isLt),
        Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    · apply Fin.ext
      change (i.val * l.width + j.val) % l.width = j.val
      rw [Nat.mul_comm i.val, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  all_goals simp [rowAddr, rowOffset]; omega

/-- The selected index is itself a natural-valued real. -/
theorem order_read (x : l.Input) (j : Fin x.order.length) :
    (l.words x).getD (l.orderStart x + j.val) 0 = (x.order[j].val : ℝ) := by
  rw [words, getD_append_left, getD_append_right]
  · simp only [List.length_append, prefix_length, dataWords_length, orderStart, rowOffset,
      Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem j.isLt, Option.map_some, Option.getD_some]
    rfl
  · simp [orderStart, rowOffset]
  · simp [orderStart, rowOffset]
    omega

theorem retained_read (x : l.Input) (j : Fin x.retained.length) :
    (l.words x).getD (l.orderEnd x + j.val) 0 = x.retained[j] := by
  rw [words, getD_append_right]
  · simp only [List.length_append, prefix_length, dataWords_length, List.length_map,
      orderEnd, orderStart, rowOffset, Nat.add_sub_cancel_left,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt, Option.getD_some]
    rfl
  · simp [orderEnd, orderStart, rowOffset]
    omega

/-- Reconstruct fields after reading the three natural-valued dimensions. -/
noncomputable def decodeFields (n m r : Nat) (stream : Nat → ℝ) : l.Input :=
  let order : List (Fin n) := if hn : 0 < n then
    List.ofFn (n := m) (fun j => ⟨⌊stream (l.rowOffset n + j.val)⌋₊ % n, Nat.mod_lt _ hn⟩)
    else []
  ⟨n, fun i j => stream (l.rowAddr i.val j.val), order,
    fun j => stream (l.paramCell j), stream l.seed,
    List.ofFn (n := r) (fun j => stream (l.rowOffset n + m + j.val))⟩

/-- The original dimensions are retained in the header. The decoder reads
all values from their declared addresses, and the output starts exactly
after the complete input payload. -/
@[implicit_reducible] noncomputable def coding : Formalgo.Code l.Input ℝ where
  encode := l.words
  decode stream :=
    let n := ⌊stream l.size⌋₊
    let m := ⌊stream l.count⌋₊
    let r := ⌊stream l.retainedCount⌋₊
    (l.decodeFields n m r stream, fun j => stream (l.rowOffset n + m + r + j))

/-- Only the immutable dimension cells are needed to locate the output
on a returned tape. -/
theorem decode_tail (x : l.Input) (read : Nat → ℝ)
    (hs : read l.size = (x.n : ℝ)) (hc : read l.count = (x.order.length : ℝ))
    (hr : read l.retainedCount = (x.retained.length : ℝ)) :
    (l.coding.decode read).2 = fun j => read (l.endAddr x + j) := by
  change (fun j => read
    (l.rowOffset ⌊read l.size⌋₊ + ⌊read l.count⌋₊ + ⌊read l.retainedCount⌋₊ + j)) = _
  simp [hs, hc, hr, endAddr, orderEnd, orderStart]

end FoldLayout
end Engine.NativeReal
