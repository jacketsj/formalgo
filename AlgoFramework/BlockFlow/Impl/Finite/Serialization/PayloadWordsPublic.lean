import BlockFlow.Impl.Finite.Serialization.PayloadWordsBounds
import BlockFlow.Gen.RationalWidth

/-! Transfer public rational bit bounds to the packed payload.
This includes all length tables, index words, duplicated prefix
endpoints and the three uncombined barrier coefficient fields. -/

namespace BlockFlow.Impl.Finite.Serialization.PayloadWords
open Engine BlockFlow.Gen Formalgo.Lib.IR

private theorem ofRat_fits {r : ℚ} {w : Nat} (h : RatWidth w r) :
    WordMetric.Fits (2 ^ w) (ofRat r) := by
  have hn := Int.toNat_add_toNat_neg_eq_natAbs r.num
  apply WordMetric.prod
  · apply WordMetric.prod
    · exact WordMetric.nat (show r.num.toNat ≤ 2 ^ w by have := h.1; omega)
    · exact WordMetric.nat (show (-r.num).toNat ≤ 2 ^ w by have := h.1; omega)
  · exact WordMetric.nat h.2.le

private theorem ofFn_fits {A : Type} [Formalgo.Code A Nat] {n cap : Nat}
    (f : Fin n → A) (hn : n ≤ cap) (h : ∀ i, WordMetric.Fits cap (f i)) :
    WordMetric.Fits cap (List.ofFn f) := by
  apply WordMetric.list (by simpa using hn)
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact h i

private theorem flatOfFn_fits {A : Type} [Formalgo.Code A Nat] {n cap : Nat}
    {len : Fin n → Nat} (f : (i : Fin n) → Fin (len i) → A)
    (hlen : (List.ofFn fun i => List.ofFn (f i)).flatten.length ≤ cap)
    (h : ∀ i j, WordMetric.Fits cap (f i j)) :
    WordMetric.Fits cap (List.ofFn fun i => List.ofFn (f i)).flatten := by
  apply WordMetric.list hlen
  intro a ha
  obtain ⟨l, hl, ha⟩ := List.mem_flatten.mp ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
  exact h i j

variable {N p q : Nat}

structure PackWidth (d : SysData ℚ N p q) (f : FCoefs ℚ N) (S w : Nat) : Prop where
  scale : S ≤ 2 ^ w
  coordinates : N ≤ 2 ^ w
  prices : p ≤ 2 ^ w
  blocks : q ≤ 2 ^ w
  columns : columnCells d ≤ 2 ^ w
  rows : rowCells d ≤ 2 ^ w
  entries : ∀ c i, RatWidth w (d.rowVal c i)
  prefixes : ∀ j i, RatWidth w (d.colPre j i)
  offsets : ∀ j, RatWidth w (d.g j)
  coeffs : ∀ c, RatWidth w (f.1 c) ∧ RatWidth w (f.2.1 c) ∧ RatWidth w (f.2.2 c)

theorem pack_fits {d : SysData ℚ N p q} {f : FCoefs ℚ N} {S w : Nat}
    (h : PackWidth d f S w) : WordMetric.Fits (2 ^ w) (S, pack d f) := by
  have hc : ∀ j, d.colLen j ≤ 2 ^ w := fun j =>
    (List.le_sum_of_mem (List.mem_ofFn.mpr ⟨j, rfl⟩)).trans h.columns
  have hr : ∀ i, d.rowLen (d.coord i) ≤ 2 ^ w := fun i =>
    (List.le_sum_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩)).trans h.rows
  have hk := flatOfFn_fits (fun j i => (d.colBlk j i).val)
    ((keys_length d f).trans_le h.columns)
    (fun _ i => WordMetric.nat ((d.colBlk _ i).isLt.le.trans h.blocks))
  have hp := flatOfFn_fits (prefixPair d)
    ((prefixes_length d f).trans_le h.columns)
    (fun j i => WordMetric.prod (ofRat_fits (h.prefixes j i.succ))
      (ofRat_fits (h.prefixes j i.castSucc)))
  have he := flatOfFn_fits
    (fun i l => ((d.rowCol (d.coord i) l).val, ofRat (d.rowVal (d.coord i) l)))
    ((entries_length d f).trans_le h.rows)
    (fun i l => WordMetric.prod (WordMetric.nat ((d.rowCol (d.coord i) l).isLt.le.trans h.prices))
      (ofRat_fits (h.entries (d.coord i) l)))
  have hm := ofFn_fits (blockRaw d f) h.blocks (fun i =>
    WordMetric.prod (WordMetric.nat ((d.coord i).isLt.le.trans h.coordinates))
      (WordMetric.prod (ofRat_fits (h.coeffs (d.coord i)).1)
        (WordMetric.prod (ofRat_fits (h.coeffs (d.coord i)).2.1)
          (ofRat_fits (h.coeffs (d.coord i)).2.2))))
  have hcounts : WordMetric.Fits (2 ^ w) ((List.ofFn (rowRaw d)).map List.length) := by
    rw [List.map_ofFn]
    exact ofFn_fits _ h.blocks (fun i => WordMetric.nat (by simpa [rowRaw] using hr i))
  exact WordMetric.prod (WordMetric.nat h.scale)
    (WordMetric.prod (WordMetric.prod (WordMetric.nat h.blocks)
      (WordMetric.prod (ofFn_fits d.colLen h.prices (fun j => WordMetric.nat (hc j)))
        (WordMetric.prod hk hp)))
      (WordMetric.prod (ofFn_fits _ h.prices (fun j => ofRat_fits (h.offsets j)))
        (WordMetric.prod (WordMetric.prod hcounts he) hm)))

theorem pack_count (d : SysData ℚ N p q) (f : FCoefs ℚ N) (S : Nat) :
    count (S, pack d f) = columnCells d + p + rowCells d + q := by
  unfold count
  rw [prefixes_length, entries_length]
  simp [pack]

/-- A constant number of added bits covers the complete encoded
payload length as well as every individual raw field. -/
theorem pack_metric_le {d : SysData ℚ N p q} {f : FCoefs ℚ N} {S w : Nat}
    (h : PackWidth d f S w) : inputMetric (S, pack d f) ≤ 2 ^ (w + 6) := by
  have hlen := pack_words_length d f S
  apply WordMetric.metric_le
  · intro a ha
    exact (pack_fits h a ha).trans (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [hlen, Nat.pow_add]
    have h₁ := h.prices
    have h₂ := h.blocks
    have h₃ := h.columns
    have h₄ := h.rows
    have hp : 1 ≤ 2 ^ w := Nat.one_le_pow _ _ (by decide)
    omega

theorem pack_work_le {d : SysData ℚ N p q} {f : FCoefs ℚ N} {S w : Nat}
    (h : PackWidth d f S w) :
    work (S, pack d f) ≤
      (columnCells d + p + rowCells d + q) * (64 * (w + 9) + 3) + 2 * (w + 6) + 18 := by
  have hm := Nat.log_mono_right (b := 2) (pack_metric_le h)
  rw [← Nat.log2_eq_log_two, ← Nat.log2_eq_log_two, Nat.log2_two_pow] at hm
  unfold work
  rw [pack_count]
  have h' := Nat.mul_le_mul_left (columnCells d + p + rowCells d + q)
    (show 64 * ((inputMetric (S, pack d f)).log2 + 3) + 3 ≤ 64 * (w+9)+3 by omega)
  omega

end BlockFlow.Impl.Finite.Serialization.PayloadWords
