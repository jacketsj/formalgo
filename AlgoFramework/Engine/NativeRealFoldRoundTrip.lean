import Engine.NativeRealFold
import Engine.NativeRealInputCode

/-! The full prefix round trip for the indexed native-real tape layout.
It also recovers the original parameters, seed, and unused retained words
after any suffix has been appended to the input. -/

namespace Engine.NativeReal.FoldLayout

variable (l : FoldLayout)

theorem prefix_read (x : l.Input) (tail : Nat → ℝ) (a : Nat) (h : a < l.endAddr x) :
    prepend (l.words x) tail a = (l.words x).getD a 0 := by
  have ha : a < (l.words x).length := by rwa [l.words_length]
  rw [prepend, dif_pos ha, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]
  rfl

theorem header_lt (x : l.Input) {a : Nat} (h : a < l.base) : a < l.endAddr x := by
  unfold endAddr orderEnd orderStart rowOffset
  omega

theorem row_addr_lt (x : l.Input) (i : Fin x.n) (j : Fin l.width) :
    l.rowAddr i.val j.val < l.endAddr x := by
  have hp : (i.val + 1) * l.width ≤ x.n * l.width := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at hp
  unfold rowAddr endAddr orderEnd orderStart rowOffset
  omega

/-- The input decoder recovers all fields, including the original seed,
the dynamic natural dimension, and the retained input prefix. -/
theorem coding_roundTrip (x : l.Input) (tail : Nat → ℝ) :
    l.coding.decode (prepend (l.words x) tail) = (x, tail) := by
  let r := prepend (l.words x) tail
  have pref (a : Nat) (h : a < l.endAddr x) : r a = (l.words x).getD a 0 :=
    l.prefix_read x tail a h
  have hs : r l.size = (x.n : ℝ) :=
    (pref _ (l.header_lt x (by unfold size base scratch; omega))).trans (l.size_read x)
  have hc : r l.count = (x.order.length : ℝ) :=
    (pref _ (l.header_lt x (by unfold count base scratch; omega))).trans (l.count_read x)
  have he : r l.retainedCount = (x.retained.length : ℝ) :=
    (pref _ (l.header_lt x (by unfold retainedCount base scratch; omega))).trans
      (l.retainedCount_read x)
  apply Prod.ext
  · change (l.coding.decode r).1 = x
    change l.decodeFields ⌊r l.size⌋₊ ⌊r l.count⌋₊ ⌊r l.retainedCount⌋₊ r = x
    rw [hs, hc, he, Nat.floor_natCast, Nat.floor_natCast, Nat.floor_natCast]
    unfold decodeFields
    have hrows : (fun (i : Fin x.n) (j : Fin l.width) => r (l.rowAddr i.val j.val)) = x.rows := by
      funext i j
      exact (pref _ (l.row_addr_lt x i j)).trans (l.row_read x i j)
    have hparams : (fun j : Fin l.params => r (l.paramCell j)) = x.parameters := by
      funext j
      exact (pref _ (l.header_lt x (by unfold paramCell base scratch args; omega))).trans
        (l.param_read x j)
    have hseed : r l.seed = x.initial :=
      (pref _ (l.header_lt x (by unfold seed base scratch; omega))).trans (l.seed_read x)
    have horder : (if hn : 0 < x.n then List.ofFn (n := x.order.length) (fun j =>
        (⟨⌊r (l.rowOffset x.n + j.val)⌋₊ % x.n, Nat.mod_lt _ hn⟩ : Fin x.n))
        else []) = x.order := by
      by_cases hn : 0 < x.n
      · rw [dif_pos hn]
        have hfun : (fun j : Fin x.order.length =>
            (⟨⌊r (l.rowOffset x.n + j.val)⌋₊ % x.n, Nat.mod_lt _ hn⟩ : Fin x.n)) =
            x.order.get := by
          funext j
          apply Fin.ext
          have hread : r (l.rowOffset x.n + j.val) = (x.order[j].val : ℝ) :=
            (pref _ (by unfold endAddr orderEnd orderStart; omega)).trans (l.order_read x j)
          simp only [hread, Nat.floor_natCast]
          exact Nat.mod_eq_of_lt (x.order.get j).isLt
        rw [hfun, List.ofFn_get]
      · rw [dif_neg hn]
        cases ho : x.order with
        | nil => rfl
        | cons i is => have hi := i.isLt; omega
    have hretained : List.ofFn (n := x.retained.length)
        (fun j => r (l.rowOffset x.n + x.order.length + j.val)) = x.retained := by
      have hfun : (fun j : Fin x.retained.length =>
          r (l.rowOffset x.n + x.order.length + j.val)) = x.retained.get := by
        funext j
        exact (pref _ (by unfold endAddr orderEnd orderStart; omega)).trans (l.retained_read x j)
      rw [hfun, List.ofFn_get]
    rw [hrows, hparams, hseed, horder, hretained]
  · change (l.coding.decode r).2 = tail
    rw [l.decode_tail x r hs hc he]
    funext i
    simp [r, prepend, l.words_length]

theorem faithfulCoding :
    letI := l.coding
    RoundTrip l.Input := by
  letI := l.coding
  exact ⟨l.coding_roundTrip⟩

end Engine.NativeReal.FoldLayout
