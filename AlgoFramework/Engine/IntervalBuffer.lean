import Mathlib.Data.List.Basic

/-! A logical interval in a backing list, with separately reserved
capacity at both ends. The representation retains the inactive cells
when either endpoint moves. -/

namespace Engine.IntervalBuffer
variable {A : Type}

/-- Left endpoint, exclusive right endpoint, and backing list. -/
abbrev Store (A : Type) := Nat × Nat × List A

def Fits (n : Nat) (xs : List A) (s : Store A) : Prop :=
  n ≤ s.1 ∧ s.1 ≤ s.2.1 ∧ s.2.1 + n ≤ s.2.2.length ∧
    xs = (s.2.2.drop s.1).take (s.2.1 - s.1)

def size (s : Store A) : Nat := s.2.1 - s.1

def read (s : Store A) (i : Nat) (fallback : A) : A :=
  if i < size s then (s.2.2[s.1 + i]?).getD fallback else fallback

def empty [Inhabited A] (n : Nat) : Store A :=
  (n, n, List.replicate (n + n) default)

def pushLeft (s : Store A) (v : A) : Store A :=
  (s.1 - 1, s.2.1, s.2.2.set (s.1 - 1) v)

def pushRight (s : Store A) (v : A) : Store A :=
  (s.1, s.2.1 + 1, s.2.2.set s.2.1 v)

def dropLeft (s : Store A) : Store A :=
  if s.1 < s.2.1 then (s.1 + 1, s.2.1, s.2.2) else s

def dropRight (s : Store A) : Store A :=
  if s.1 < s.2.1 then (s.1, s.2.1 - 1, s.2.2) else s

def write (s : Store A) (i : Nat) (v : A) : Store A :=
  if i < size s then (s.1, s.2.1, s.2.2.set (s.1 + i) v) else s

namespace Fits
variable {n m : Nat} {xs : List A} {s : Store A}

theorem mono (h : Fits n xs s) (le : m ≤ n) : Fits m xs s :=
  ⟨Nat.le_trans le h.1, h.2.1, Nat.le_trans (Nat.add_le_add_left le _) h.2.2.1, h.2.2.2⟩

theorem length (h : Fits n xs s) : size s = xs.length := by
  have hl := h.2.1
  have hr := h.2.2.1
  unfold size
  rw [h.2.2.2, List.length_take, List.length_drop]
  exact (Nat.min_eq_left (by omega)).symm

theorem getD (h : Fits n xs s) (i : Nat) (fallback : A) :
    read s i fallback = xs.getD i fallback := by
  rw [h.2.2.2, List.getD_eq_getElem?_getD]
  unfold read size
  by_cases hi : i < s.2.1 - s.1
  · rw [if_pos hi, List.getElem?_take_of_lt hi, List.getElem?_drop]
  · rw [if_neg hi, List.getElem?_take_eq_none (Nat.le_of_not_gt hi)]
    rfl

/-- Any explicit prefix and suffix with enough spare cells give a valid
interval. -/
theorem ofSplit {pre xs post : List A} (hl : n ≤ pre.length) (hr : n ≤ post.length) :
    Fits n xs (pre.length, pre.length + xs.length, pre ++ xs ++ post) := by
  refine ⟨hl, Nat.le_add_right _ _, ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · change xs = ((pre ++ xs ++ post).drop pre.length).take
      (pre.length + xs.length - pre.length)
    rw [Nat.add_sub_cancel_left, List.append_assoc,
      List.drop_append_length, List.take_append_length]

/-- Extract the inactive prefix and suffix without imposing any
condition on their cell values. -/
theorem split (h : Fits n xs s) : ∃ pre post : List A,
    n ≤ pre.length ∧ n ≤ post.length ∧
    s = (pre.length, pre.length + xs.length, pre ++ xs ++ post) := by
  let pre := s.2.2.take s.1
  let post := (s.2.2.drop s.1).drop (size s)
  have hl := h.1
  have hlr := h.2.1
  have hr := h.2.2.1
  have hp : pre.length = s.1 := List.length_take_of_le (by omega)
  have hs : xs.length = size s := h.length.symm
  have hpost : post.length = s.2.2.length - s.2.1 := by
    simp only [post, List.length_drop, size]
    omega
  have hb : s.2.2 = pre ++ xs ++ post := by
    rw [h.2.2.2, List.append_assoc]
    change s.2.2 = s.2.2.take s.1 ++
      ((s.2.2.drop s.1).take (size s) ++ (s.2.2.drop s.1).drop (size s))
    rw [List.take_append_drop, List.take_append_drop]
  refine ⟨pre, post, by omega, by omega, Prod.ext hp.symm (Prod.ext ?_ hb)⟩
  change s.2.1 = pre.length + xs.length
  rw [hp, hs]
  unfold size
  omega

theorem pushLeft (h : Fits (n + 1) xs s) (v : A) :
    Fits n (v :: xs) (IntervalBuffer.pushLeft s v) := by
  obtain ⟨pre, post, hl, hr, rfl⟩ := h.split
  have hp : pre ≠ [] := by intro he; simp [he] at hl
  let pre' := pre.dropLast
  have hlen : pre'.length + 1 = pre.length := by
    simp only [pre', List.length_dropLast]
    omega
  have hpre : pre = pre' ++ [pre.getLast hp] := (List.dropLast_concat_getLast hp).symm
  have hset : (pre ++ xs ++ post).set (pre.length - 1) v = pre' ++ (v :: xs) ++ post := by
    rw [show pre.length - 1 = pre'.length by omega, hpre]
    simp [List.append_assoc, List.set_append_right]
  have he : IntervalBuffer.pushLeft (pre.length, pre.length + xs.length, pre ++ xs ++ post) v =
      (pre'.length, pre'.length + (v :: xs).length, pre' ++ (v :: xs) ++ post) := by
    refine Prod.ext (by change pre.length - 1 = pre'.length; omega) (Prod.ext ?_ hset)
    change pre.length + xs.length = pre'.length + (v :: xs).length
    simp only [List.length_cons]
    omega
  rw [he]
  exact ofSplit (by omega) (by omega)

theorem pushRight (h : Fits (n + 1) xs s) (v : A) :
    Fits n (xs ++ [v]) (IntervalBuffer.pushRight s v) := by
  obtain ⟨pre, post, hl, hr, rfl⟩ := h.split
  cases post with
  | nil => simp at hr
  | cons old tail =>
    have hset : (pre ++ xs ++ old :: tail).set (pre.length + xs.length) v =
        pre ++ (xs ++ [v]) ++ tail := by
      rw [List.set_append_right _ _ (by simp)]
      simp [List.append_assoc]
    have he : IntervalBuffer.pushRight
        (pre.length, pre.length + xs.length, pre ++ xs ++ old :: tail) v =
        (pre.length, pre.length + (xs ++ [v]).length, pre ++ (xs ++ [v]) ++ tail) := by
      refine Prod.ext rfl (Prod.ext ?_ hset)
      change pre.length + xs.length + 1 = pre.length + (xs ++ [v]).length
      simp [Nat.add_assoc]
    rw [he]
    exact ofSplit (by omega) (by simp at hr; omega)

theorem dropLeft (h : Fits n xs s) : Fits n xs.tail (IntervalBuffer.dropLeft s) := by
  obtain ⟨pre, post, hl, hr, rfl⟩ := h.split
  cases xs with
  | nil => simpa [IntervalBuffer.dropLeft] using
      (ofSplit (xs := []) hl hr)
  | cons v xs =>
    have he : IntervalBuffer.dropLeft (pre.length, pre.length + (v :: xs).length,
        pre ++ (v :: xs) ++ post) =
        ((pre ++ [v]).length, (pre ++ [v]).length + xs.length, (pre ++ [v]) ++ xs ++ post) := by
      simp [IntervalBuffer.dropLeft, List.append_assoc]
      omega
    rw [he]
    exact ofSplit (by simp; omega) hr

theorem dropRight (h : Fits n xs s) : Fits n xs.dropLast (IntervalBuffer.dropRight s) := by
  obtain ⟨pre, post, hl, hr, rfl⟩ := h.split
  by_cases hn : xs = []
  · subst xs
    simpa [IntervalBuffer.dropRight] using (ofSplit (xs := []) hl hr)
  · have hpos : 0 < xs.length := List.length_pos_of_ne_nil hn
    have hlen : xs.dropLast.length + 1 = xs.length := by simp only [List.length_dropLast]; omega
    have hb : pre ++ xs ++ post = pre ++ xs.dropLast ++ xs.getLast hn :: post := by
      conv => lhs; rw [← List.dropLast_concat_getLast hn]
      simp [List.append_assoc]
    have htest : pre.length < pre.length + xs.length := by omega
    have he : IntervalBuffer.dropRight (pre.length, pre.length + xs.length, pre ++ xs ++ post) =
        (pre.length, pre.length + xs.dropLast.length,
          pre ++ xs.dropLast ++ xs.getLast hn :: post) := by
      simp only [IntervalBuffer.dropRight, htest, if_true]
      refine Prod.ext rfl (Prod.ext ?_ hb)
      change pre.length + xs.length - 1 = pre.length + xs.dropLast.length
      omega
    rw [he]
    exact ofSplit hl (by simp; omega)

theorem write (h : Fits n xs s) (i : Nat) (v : A) :
    Fits n (xs.set i v) (IntervalBuffer.write s i v) := by
  obtain ⟨pre, post, hl, hr, rfl⟩ := h.split
  by_cases hi : i < xs.length
  · have hset : (pre ++ xs ++ post).set (pre.length + i) v = pre ++ xs.set i v ++ post := by
      rw [List.set_append_left _ _ (by simp; omega), List.set_append_right _ _ (by simp)]
      simp
    have he : IntervalBuffer.write (pre.length, pre.length + xs.length, pre ++ xs ++ post) i v =
        (pre.length, pre.length + (xs.set i v).length, pre ++ xs.set i v ++ post) := by
      simp only [IntervalBuffer.write, size, Nat.add_sub_cancel_left, hi, if_true, List.length_set]
      exact Prod.ext rfl (Prod.ext rfl hset)
    rw [he]
    exact ofSplit hl hr
  · simpa [IntervalBuffer.write, size, hi, List.set_eq_of_length_le (Nat.le_of_not_gt hi)] using
      (ofSplit (xs := xs) hl hr)

end Fits

theorem empty_fits [Inhabited A] (n : Nat) : Fits n ([] : List A) (empty n) := by
  simpa [empty] using
    (Fits.ofSplit (n := n) (pre := List.replicate n (default : A))
      (xs := []) (post := List.replicate n default) (by simp) (by simp))

end Engine.IntervalBuffer
