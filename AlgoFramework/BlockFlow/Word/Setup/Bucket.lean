import BlockFlow.Word.Exit.Passes
import BlockFlow.Word.Trial.Copy
import Engine.SegmentView
import Engine.SegmentPackingBounds

/-! # Linear-time stable bucketing into `Segments` form

Two generic primitives, both compiled as `VerifiedRegion`s in `O(len + B)` time:
1. `bucketIndices (B, keys)` groups `0 .. keys.length - 1` by `keys[i] < B`, returning
   `(counts, ends, flat, ranks)` where `Segments.slice (ends, flat) b` lists all `i` with
   `keys[i] = b` in strictly ascending order and `ranks[i]` is the position of `i` in its bucket.
2. `bucketEntries (B, xs)` groups `xs : List (ℕ × (ℕ × Parts))` by `x.1 < B`, returning
   `(counts, ends, flat)` where `Segments.slice (ends, flat) b` lists all `x.2` with `x.1 = b`
   in their original order. -/

set_option autoImplicit false

namespace BlockFlow.Word.Setup.Bucket

open Engine Engine.FixedGrid Engine.Coordinates Engine.Segments
open MachineKit.Control Formalgo Formalgo.Lib.IR
open BlockFlow.Word.Exit.Pass BlockFlow.Word.Trial.HeadCopy

set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096

abbrev Entry := ℕ × Parts
abbrev Tagged := ℕ × Entry

/-! ## Prefix sums: counts → (starts, ends) -/

def prefixStep (counts : List ℕ) (st : List ℕ × List ℕ × ℕ) (b : ℕ) :
    List ℕ × List ℕ × ℕ :=
  let c := Coordinates.read counts b
  let e := st.2.2 + c
  (st.1.set b st.2.2, st.2.1.set b e, e)

def prefixStartsEnds (counts : List ℕ) : List ℕ × List ℕ :=
  let z := (List.range counts.length).map fun _ => (0 : ℕ)
  let out := (List.range counts.length).foldl (prefixStep counts) (z, z, 0)
  (out.1, out.2.1)

private theorem prefixStep_foldl (counts : List ℕ) (k : ℕ) (hk : k ≤ counts.length) :
    let z := (List.range counts.length).map fun _ => (0 : ℕ)
    let st := (List.range k).foldl (prefixStep counts) (z, z, 0)
    st.1.length = counts.length ∧ st.2.1.length = counts.length ∧
    st.2.2 = (counts.take k).sum ∧
    (∀ b < k, Coordinates.read st.1 b = (counts.take b).sum) ∧
    (∀ b < k, Coordinates.read st.2.1 b = (counts.take (b + 1)).sum) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hk' : k < counts.length := Nat.lt_of_succ_le hk
    obtain ⟨hl1, hl2, hsum, hs, he⟩ := ih hk'.le
    dsimp only
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set z := (List.range counts.length).map fun _ => (0 : ℕ)
    set st := (List.range k).foldl (prefixStep counts) (z, z, 0)
    have hread : Coordinates.read counts k = counts[k]'hk' := by
      simp [Coordinates.read, List.getElem?_eq_getElem hk']
    have htake : (counts.take (k + 1)).sum = (counts.take k).sum + counts[k]'hk' := by
      rw [List.take_succ_eq_append_getElem hk', List.sum_append, List.sum_singleton]
    unfold prefixStep
    dsimp only
    refine ⟨by simp [hl1], by simp [hl2], by rw [hsum, hread, htake], ?_, ?_⟩
    · intro b hb
      by_cases hbk : b = k
      · subst hbk
        simp [Coordinates.read, List.getElem?_set_self (hl1.symm ▸ hk'), hsum]
      · have hlt : b < k := by omega
        have hne : k ≠ b := by omega
        simp only [Coordinates.read, List.getElem?_set_ne hne]
        exact hs b hlt
    · intro b hb
      by_cases hbk : b = k
      · subst hbk
        have hr0 : counts[b]?.getD 0 = counts[b]'hk' := by
          rw [List.getElem?_eq_getElem hk', Option.getD_some]
        simp [Coordinates.read, List.getElem?_set_self (hl2.symm ▸ hk'), hsum, htake, hr0]
      · have hlt : b < k := by omega
        have hne : k ≠ b := by omega
        simp only [Coordinates.read, List.getElem?_set_ne hne]
        exact he b hlt

theorem prefixStartsEnds_spec (counts : List ℕ) :
    let out := prefixStartsEnds counts
    out.1.length = counts.length ∧ out.2.length = counts.length ∧
    (∀ b < counts.length, Coordinates.read out.1 b = (counts.take b).sum) ∧
    (∀ b < counts.length, Coordinates.read out.2 b = (counts.take (b + 1)).sum) ∧
    out.2 = Segments.prefixEnds 0 counts := by
  have h := prefixStep_foldl counts counts.length le_rfl
  refine ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2, ?_⟩
  unfold prefixStartsEnds
  dsimp only
  apply List.ext_getElem
  · rw [h.2.1, Segments.prefixEnds_length]
  · intro b hb1 hb2
    have hb : b < counts.length := h.2.1 ▸ hb1
    have h1 := h.2.2.2.2 b hb
    have h2 : Coordinates.read
        ((List.range counts.length).foldl (prefixStep counts)
          ((List.range counts.length).map fun _ => 0,
            (List.range counts.length).map fun _ => 0, 0)).2.1 b =
        ((List.range counts.length).foldl (prefixStep counts)
          ((List.range counts.length).map fun _ => 0,
            (List.range counts.length).map fun _ => 0, 0)).2.1[b]'hb1 := by
      rw [Coordinates.read, List.getElem?_eq_getElem hb1, Option.getD_some]
    rw [← h2, h1]
    have h3 : (Segments.prefixEnds 0 counts)[b]'hb2 = (counts.take (b + 1)).sum := by
      have aux : ∀ (l : List ℕ) (acc i : ℕ) (hi : i < l.length),
          (Segments.prefixEnds acc l)[i]'(by simpa [Segments.prefixEnds_length] using hi) =
            acc + (l.take (i + 1)).sum := by
        intro l
        induction l with
        | nil => intro _ _ hi; simp at hi
        | cons a l ih =>
          intro acc i hi
          cases i with
          | zero =>
            simp [Segments.prefixEnds, Kernel.scanResult]
          | succ i =>
            have hcons : Segments.prefixEnds acc (a :: l) =
                (acc + a) :: Segments.prefixEnds (acc + a) l := by
              simp [Segments.prefixEnds, Kernel.scanResult]
            simp only [hcons, List.getElem_cons_succ, List.take_succ_cons, List.sum_cons]
            rw [ih (acc + a) i (by simpa using hi)]
            omega
      simpa using aux counts 0 b hb
    exact h3.symm

/-! ## Generic bucketing of `0 .. keys.length - 1` -/

def countKeysStep (keys : List ℕ) (counts : List ℕ) (i : ℕ) : List ℕ :=
  let b := Coordinates.read keys i
  counts.set b (Coordinates.read counts b + 1)

def countKeys (B : ℕ) (keys : List ℕ) : List ℕ :=
  (List.range keys.length).foldl (countKeysStep keys) ((List.range B).map fun _ => 0)

def scatterIdxStep (keys : List ℕ) (st : List ℕ × List ℕ × List ℕ) (i : ℕ) :
    List ℕ × List ℕ × List ℕ :=
  let b := Coordinates.read keys i
  let pos := Coordinates.read st.1 b
  (st.1.set b (pos + 1), st.2.1.set pos i, st.2.2.set i pos)

/-- `(counts, ends, flat, ranks)` for keys in `[0, B)`. -/
def bucketIndices (B : ℕ) (keys : List ℕ) : List ℕ × List ℕ × List ℕ × List ℕ :=
  let counts := countKeys B keys
  let se := prefixStartsEnds counts
  let z := (List.range keys.length).map fun _ => (0 : ℕ)
  let out := (List.range keys.length).foldl (scatterIdxStep keys) (se.1, z, z)
  let ranks := (List.range keys.length).map fun i =>
    Coordinates.read out.2.2 i - Coordinates.read se.1 (Coordinates.read keys i)
  (counts, se.2, out.2.1, ranks)

private theorem countKeys_foldl (B : ℕ) (keys : List ℕ) (k : ℕ) (hk : k ≤ keys.length) :
    let counts := (List.range k).foldl (countKeysStep keys) ((List.range B).map fun _ => 0)
    counts.length = B ∧
    ∀ b < B, Coordinates.read counts b =
      ((List.range k).filter fun i => decide (Coordinates.read keys i = b)).length := by
  induction k with
  | zero =>
    simp [Coordinates.read]
  | succ k ih =>
    have hk' : k < keys.length := Nat.lt_of_succ_le hk
    obtain ⟨hl, hc⟩ := ih hk'.le
    dsimp only
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set cs := (List.range k).foldl (countKeysStep keys) ((List.range B).map fun _ => 0)
    unfold countKeysStep
    dsimp only
    refine ⟨by simp [hl], fun b hb => ?_⟩
    rw [List.filter_append, List.length_append]
    by_cases hbk : Coordinates.read keys k = b
    · have hlt : b < cs.length := hl.symm ▸ hb
      have hdec : decide (Coordinates.read keys k = b) = true := decide_eq_true hbk
      rw [List.filter_cons, hdec, List.filter_nil, if_pos rfl, List.length_singleton, hbk]
      simp only [Coordinates.read, List.getElem?_set_self hlt, Option.getD_some]
      have hcb := hc b hb
      simp only [Coordinates.read] at hcb
      rw [hcb]
    · have hne : Coordinates.read keys k ≠ b := hbk
      have hdec : decide (Coordinates.read keys k = b) = false := decide_eq_false hne
      rw [List.filter_cons, hdec]
      simp only [List.filter_nil, List.length_nil, Nat.add_zero]
      have hne' : keys[k]?.getD default ≠ b := hne
      change (cs.set (keys[k]?.getD default) _)[b]?.getD default = _
      rw [List.getElem?_set_ne hne']
      exact hc b hb

theorem countKeys_spec (B : ℕ) (keys : List ℕ) (hB : ∀ i < keys.length, Coordinates.read keys i < B) :
    let counts := countKeys B keys
    counts.length = B ∧
    (∀ b < B, Coordinates.read counts b =
      ((List.range keys.length).filter fun i => decide (Coordinates.read keys i = b)).length) ∧
    counts.sum = keys.length := by
  have h := countKeys_foldl B keys keys.length le_rfl
  refine ⟨h.1, h.2, ?_⟩
  have hsum : ∀ k ≤ keys.length,
      ((List.range k).foldl (countKeysStep keys) ((List.range B).map fun _ => 0)).sum = k := by
    intro k hk
    induction k with
    | zero =>
      simp
    | succ k ih =>
      have hk' : k < keys.length := Nat.lt_of_succ_le hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set cs := (List.range k).foldl (countKeysStep keys) ((List.range B).map fun _ => 0)
      have hlen : cs.length = B := (countKeys_foldl B keys k hk'.le).1
      have hlt : Coordinates.read keys k < cs.length := hlen.symm ▸ hB k hk'
      unfold countKeysStep
      have hset : ∀ (l : List ℕ) (j : ℕ) (hj : j < l.length),
          (l.set j (Coordinates.read l j + 1)).sum = l.sum + 1 := by
        intro l
        induction l with
        | nil => intro _ hj; simp at hj
        | cons a l ih' =>
          intro j hj
          cases j with
          | zero => simp [Coordinates.read]; omega
          | succ j =>
            simp only [List.set_cons_succ, List.sum_cons]
            have h1 := ih' j (by simpa using hj)
            have hr : Coordinates.read (a :: l) (j + 1) = Coordinates.read l j := rfl
            rw [hr, h1]
            omega
      rw [hset cs _ hlt, ih hk'.le]
  exact hsum keys.length le_rfl

private theorem bucketIndices_scatter (B : ℕ) (keys : List ℕ)
    (hB : ∀ i < keys.length, Coordinates.read keys i < B) :
    let counts := countKeys B keys
    let se := prefixStartsEnds counts
    let z := (List.range keys.length).map fun _ => (0 : ℕ)
    ∀ k ≤ keys.length,
      let st := (List.range k).foldl (scatterIdxStep keys) (se.1, z, z)
      st.1.length = B ∧ st.2.1.length = keys.length ∧ st.2.2.length = keys.length ∧
      (∀ b < B, Coordinates.read st.1 b =
        Coordinates.read se.1 b +
          ((List.range k).filter fun i => decide (Coordinates.read keys i = b)).length) ∧
      (∀ b < B, ∀ r < ((List.range k).filter fun i => decide (Coordinates.read keys i = b)).length,
        Coordinates.read st.2.1 (Coordinates.read se.1 b + r) =
          (((List.range k).filter fun i => decide (Coordinates.read keys i = b)).getD r 0)) ∧
      (∀ i < k, Coordinates.read st.2.2 i =
        Coordinates.read se.1 (Coordinates.read keys i) +
          ((List.range i).filter fun j =>
            decide (Coordinates.read keys j = Coordinates.read keys i)).length) := by
  intro counts se z
  obtain ⟨hcntLen, hcntRead, hcntSum⟩ := countKeys_spec B keys hB
  obtain ⟨hse1, hse2, hseStart, hseEnd, _⟩ := prefixStartsEnds_spec counts
  have hstart_add : ∀ b < B,
      Coordinates.read se.1 b + Coordinates.read counts b ≤ keys.length := by
    intro b hb
    have hb' : b < counts.length := hcntLen.symm ▸ hb
    rw [hseStart b hb', ← hcntSum]
    have h1 : (counts.take b).sum + Coordinates.read counts b = (counts.take (b + 1)).sum := by
      rw [List.take_succ_eq_append_getElem hb', List.sum_append, List.sum_singleton]
      simp [Coordinates.read, List.getElem?_eq_getElem hb']
    rw [h1]
    obtain ⟨t, ht⟩ := List.take_prefix (b + 1) counts
    have hsum_eq : counts.sum = (counts.take (b + 1)).sum + t.sum := by
      conv_lhs => rw [← ht]
      rw [List.sum_append]
    show (counts.take (b + 1)).sum ≤ counts.sum
    omega
  have hdisj : ∀ b1 < B, ∀ b2 < B, b1 ≠ b2 → ∀ r1 < Coordinates.read counts b1,
      ∀ r2 < Coordinates.read counts b2,
      Coordinates.read se.1 b1 + r1 ≠ Coordinates.read se.1 b2 + r2 := by
    intro b1 hb1 b2 hb2 hne r1 hr1 r2 hr2
    have aux : ∀ a c, a < c → c < B →
        Coordinates.read se.1 a + Coordinates.read counts a ≤ Coordinates.read se.1 c := by
      intro a c hac hc
      have ha' : a < counts.length := hcntLen.symm ▸ (hac.trans hc)
      have hc' : c < counts.length := hcntLen.symm ▸ hc
      rw [hseStart a ha', hseStart c hc']
      have h1 : (counts.take a).sum + Coordinates.read counts a = (counts.take (a + 1)).sum := by
        rw [List.take_succ_eq_append_getElem ha', List.sum_append, List.sum_singleton]
        simp [Coordinates.read, List.getElem?_eq_getElem ha']
      rw [h1]
      have hpre : counts.take (a + 1) <+: counts.take c := by
        have ht := List.take_prefix (a + 1) (counts.take c)
        rwa [List.take_take, Nat.min_eq_left (by omega)] at ht
      obtain ⟨t, ht⟩ := hpre
      rw [← ht, List.sum_append]
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := aux b1 b2 hlt hb2; omega
    · have := aux b2 b1 hgt hb1; omega
  intro k hk
  induction k with
  | zero =>
    refine ⟨hse1.trans hcntLen, by simp [z], by simp [z], ?_, ?_, ?_⟩
    · intro b _; simp
    · intro b _ r hr; simp at hr
    · intro i hi; omega
  | succ k ih =>
    have hk' : k < keys.length := Nat.lt_of_succ_le hk
    obtain ⟨hl1, hl2, hl3, hcur, hflat, hpos⟩ := ih hk'.le
    dsimp only
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := (List.range k).foldl (scatterIdxStep keys) (se.1, z, z)
    set bk := Coordinates.read keys k
    have hbk : bk < B := hB k hk'
    set fk := (List.range k).filter fun i => decide (Coordinates.read keys i = bk)
    have hfk_lt : fk.length < Coordinates.read counts bk := by
      rw [hcntRead bk hbk]
      have hpre : List.range (k + 1) <+: List.range keys.length := by
        have := List.take_prefix (k + 1) (List.range keys.length)
        rwa [List.take_range, Nat.min_eq_left hk] at this
      obtain ⟨t, ht⟩ := hpre
      have : (List.range keys.length).filter (fun i => decide (Coordinates.read keys i = bk)) =
          ((List.range (k + 1)).filter (fun i => decide (Coordinates.read keys i = bk))) ++
            t.filter (fun i => decide (Coordinates.read keys i = bk)) := by
        conv_lhs => rw [← ht]; rw [List.filter_append]
      rw [this, List.length_append, List.range_succ, List.filter_append, List.length_append,
        List.filter_cons, List.filter_nil]
      have hdec : decide (Coordinates.read keys k = bk) = true := decide_eq_true rfl
      rw [hdec]
      change fk.length < fk.length + 1 + _
      omega
    have hpos_val : Coordinates.read st.1 bk = Coordinates.read se.1 bk + fk.length :=
      hcur bk hbk
    have hpos_lt : Coordinates.read st.1 bk < st.2.1.length := by
      rw [hpos_val, hl2]
      have := hstart_add bk hbk
      omega
    have hbk_eq : Coordinates.read keys k = bk := rfl
    unfold scatterIdxStep
    dsimp only
    rw [hbk_eq]
    refine ⟨by simp [hl1], by simp [hl2], by simp [hl3], ?_, ?_, ?_⟩
    · intro b hb
      rw [List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
      by_cases hbb : b = bk
      · rw [hbb]
        have hlt : bk < st.1.length := hl1.symm ▸ hbk
        have hdec : decide (Coordinates.read keys k = bk) = true := decide_eq_true rfl
        rw [if_pos hdec, List.length_singleton]
        rw [Coordinates.read, List.getElem?_set_self hlt, Option.getD_some]
        have := hcur bk hbk
        omega
      · have hne : bk ≠ b := Ne.symm hbb
        have hdec : decide (Coordinates.read keys k = b) = false := decide_eq_false hne
        rw [if_neg (by simp [hdec]), List.length_nil, Nat.add_zero]
        rw [Coordinates.read, List.getElem?_set_ne hne]
        exact hcur b hb
    · intro b hb r hr
      rw [List.filter_append, List.filter_cons, List.filter_nil] at hr ⊢
      by_cases hbb : b = bk
      · rw [hbb] at hr ⊢
        have hdec : decide (Coordinates.read keys k = bk) = true := decide_eq_true rfl
        rw [if_pos hdec] at hr ⊢
        simp only [List.length_append, List.length_singleton] at hr
        by_cases hrf : r = fk.length
        · subst hrf
          rw [← hpos_val]
          have hset : (st.2.1.set (Coordinates.read st.1 bk) k)[Coordinates.read st.1 bk]?.getD default = k := by
            rw [List.getElem?_set_self hpos_lt, Option.getD_some]
          rw [Coordinates.read, hset, List.getD_eq_getElem?_getD,
            List.getElem?_append_right le_rfl, Nat.sub_self]
          rfl
        · have hrlt : r < fk.length := by
            change r < fk.length + 1 at hr
            omega
          have hne : Coordinates.read st.1 bk ≠ Coordinates.read se.1 bk + r := by omega
          rw [Coordinates.read, List.getElem?_set_ne hne, List.getD_eq_getElem?_getD,
            List.getElem?_append_left hrlt]
          have hf := hflat bk hbk r hrlt
          rw [List.getD_eq_getElem?_getD] at hf
          exact hf
      · have hne_b : bk ≠ b := Ne.symm hbb
        have hdec : decide (Coordinates.read keys k = b) = false := decide_eq_false hne_b
        rw [if_neg (by simp [hdec])] at hr ⊢
        simp only [List.append_nil] at hr ⊢
        have hr_le : r < Coordinates.read counts b := by
          rw [hcntRead b hb]
          have hpre : List.range k <+: List.range keys.length := by
            have := List.take_prefix k (List.range keys.length)
            rwa [List.take_range, Nat.min_eq_left hk'.le] at this
          obtain ⟨t, ht⟩ := hpre
          have : (List.range keys.length).filter (fun i => decide (Coordinates.read keys i = b)) =
              ((List.range k).filter (fun i => decide (Coordinates.read keys i = b))) ++
                t.filter (fun i => decide (Coordinates.read keys i = b)) := by
            conv_lhs => rw [← ht]; rw [List.filter_append]
          rw [this, List.length_append]
          omega
        have hne : Coordinates.read st.1 bk ≠ Coordinates.read se.1 b + r := by
          rw [hpos_val]
          exact hdisj bk hbk b hb hne_b fk.length hfk_lt r hr_le
        rw [Coordinates.read, List.getElem?_set_ne hne]
        exact hflat b hb r hr
    · intro i hi
      by_cases hik : i = k
      · subst hik
        have hlt : i < st.2.2.length := hl3.symm ▸ hk'
        change (st.2.2.set i (Coordinates.read st.1 bk))[i]?.getD default = _
        rw [List.getElem?_set_self hlt, Option.getD_some]
        exact hpos_val
      · have hilt : i < k := by omega
        have hne : k ≠ i := by omega
        change (st.2.2.set k (Coordinates.read st.1 bk))[i]?.getD default = _
        rw [List.getElem?_set_ne hne]
        exact hpos i hilt

theorem bucketIndices_spec (B : ℕ) (keys : List ℕ)
    (hB : ∀ i < keys.length, Coordinates.read keys i < B) :
    let out := bucketIndices B keys
    out.1.length = B ∧ out.2.1.length = B ∧ out.2.2.1.length = keys.length ∧
    out.2.2.2.length = keys.length ∧
    (∀ b < B, Coordinates.read out.1 b =
      ((List.range keys.length).filter fun i => decide (Coordinates.read keys i = b)).length) ∧
    (∀ b < B, Segments.slice (out.2.1, out.2.2.1) b =
      (List.range keys.length).filter fun i => decide (Coordinates.read keys i = b)) ∧
    (∀ i < keys.length, Coordinates.read out.2.2.2 i =
      ((List.range i).filter fun j =>
        decide (Coordinates.read keys j = Coordinates.read keys i)).length) := by
  obtain ⟨hcntLen, hcntRead, hcntSum⟩ := countKeys_spec B keys hB
  obtain ⟨hse1, hse2, hseStart, hseEnd, hseEq⟩ := prefixStartsEnds_spec (countKeys B keys)
  obtain ⟨hl1, hl2, hl3, -, hflat, hpos⟩ :=
    bucketIndices_scatter B keys hB keys.length le_rfl
  refine ⟨hcntLen, hse2.trans hcntLen, hl2, by simp [bucketIndices], hcntRead, ?_, ?_⟩
  · intro b hb
    have hb' : b < (countKeys B keys).length := hcntLen.symm ▸ hb
    have hstop : Segments.stop (A := ℕ) ((prefixStartsEnds (countKeys B keys)).2,
        ((List.range keys.length).foldl (scatterIdxStep keys)
          ((prefixStartsEnds (countKeys B keys)).1,
            (List.range keys.length).map fun _ => 0,
            (List.range keys.length).map fun _ => 0)).2.1) b =
        ((countKeys B keys).take (b + 1)).sum := by
      unfold Segments.stop
      exact hseEnd b hb'
    have hstart : Segments.start (A := ℕ) ((prefixStartsEnds (countKeys B keys)).2,
        ((List.range keys.length).foldl (scatterIdxStep keys)
          ((prefixStartsEnds (countKeys B keys)).1,
            (List.range keys.length).map fun _ => 0,
            (List.range keys.length).map fun _ => 0)).2.1) b =
        ((countKeys B keys).take b).sum := by
      unfold Segments.start
      cases b with
      | zero => simp
      | succ b => exact hseEnd b (by omega)
    have hlen_eq : ((countKeys B keys).take (b + 1)).sum - ((countKeys B keys).take b).sum =
        ((List.range keys.length).filter fun i => decide (Coordinates.read keys i = b)).length := by
      rw [List.take_succ_eq_append_getElem hb', List.sum_append, List.sum_singleton,
        Nat.add_sub_cancel_left]
      have hr : Coordinates.read (countKeys B keys) b = (countKeys B keys)[b]'hb' := by
        simp [Coordinates.read, List.getElem?_eq_getElem hb']
      rw [← hr, hcntRead b hb]
    have hle_tot : ((countKeys B keys).take (b + 1)).sum ≤ keys.length := by
      rw [← hcntSum]
      obtain ⟨t, ht⟩ := List.take_prefix (b + 1) (countKeys B keys)
      conv_rhs => rw [← ht]
      rw [List.sum_append]
      omega
    have hrl : Segments.rowLength ((prefixStartsEnds (countKeys B keys)).2,
        ((List.range keys.length).foldl (scatterIdxStep keys)
          ((prefixStartsEnds (countKeys B keys)).1,
            (List.range keys.length).map fun _ => 0,
            (List.range keys.length).map fun _ => 0)).2.1) b =
        ((List.range keys.length).filter fun i => decide (Coordinates.read keys i = b)).length := by
      unfold Segments.rowLength Segments.size
      rw [hstop, hstart, hl2]
      rw [Nat.min_eq_left (by omega)]
      exact hlen_eq
    unfold bucketIndices
    dsimp only
    rw [Segments.slice_eq_items]
    apply List.ext_getElem
    · simp only [IndexView.length_items, Segments.rowView_length]
      exact hrl
    · intro r hr1 hr2
      rw [IndexView.getElem_items]
      simp only [Segments.rowView_get, Segments.entry]
      have hr' : r < Segments.rowLength ((prefixStartsEnds (countKeys B keys)).2,
          ((List.range keys.length).foldl (scatterIdxStep keys)
            ((prefixStartsEnds (countKeys B keys)).1,
              (List.range keys.length).map fun _ => 0,
              (List.range keys.length).map fun _ => 0)).2.1) b := hrl ▸ hr2
      rw [if_pos hr', hstart, ← hseStart b hb']
      have hf := hflat b hb r hr2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr2, Option.getD_some] at hf
      exact hf
  · intro i hi
    unfold bucketIndices
    dsimp only
    simp only [Coordinates.read, List.getElem?_map, List.getElem?_range hi, Option.map_some,
      Option.getD_some]
    have hp := hpos i hi
    simp only [Coordinates.read] at hp ⊢
    rw [hp, Nat.add_sub_cancel_left]

/-! ## Compiled region for `bucketIndices` -/

def zeroNatWork (n : ℕ) : ℕ := 3 * n + 4
instance : Growth zeroNatWork := by unfold zeroNatWork; infer_instance

noncomputable def zeroNatRegion :
    VerifiedRegion (fun n : ℕ => (n, (List.range n).map fun _ => (0 : ℕ))) :=
  verified_bounded(Algorithm.fillRows (fun n : ℕ => n) (fun _ _ => (0 : ℕ)),
    zeroNatWork, fill_cost (fun n : ℕ => n) (fun _ _ => (0 : ℕ)))

def countKeysWork (x : List ℕ × List ℕ) : ℕ := 4 * x.1.length + 3
instance : Growth countKeysWork := by unfold countKeysWork; infer_instance

noncomputable def countKeysFoldRegion :
    VerifiedRegion (fun x : List ℕ × List ℕ =>
      (x.1, (List.range x.1.length).foldl (countKeysStep x.1) x.2)) :=
  verified_bounded(foldPlan (fun x : List ℕ => x.length) countKeysStep,
    countKeysWork, foldPlan_cost (fun x : List ℕ => x.length) countKeysStep)

def prefixWork (x : List ℕ × (List ℕ × List ℕ × ℕ)) : ℕ := 4 * x.1.length + 3
instance : Growth prefixWork := by unfold prefixWork; infer_instance

noncomputable def prefixFoldRegion :
    VerifiedRegion (fun x : List ℕ × (List ℕ × List ℕ × ℕ) =>
      (x.1, (List.range x.1.length).foldl (prefixStep x.1) x.2)) :=
  verified_bounded(foldPlan (fun x : List ℕ => x.length) prefixStep,
    prefixWork, foldPlan_cost (fun x : List ℕ => x.length) prefixStep)

def scatterIdxWork (x : List ℕ × (List ℕ × List ℕ × List ℕ)) : ℕ := 4 * x.1.length + 3
instance : Growth scatterIdxWork := by unfold scatterIdxWork; infer_instance

noncomputable def scatterIdxFoldRegion :
    VerifiedRegion (fun x : List ℕ × (List ℕ × List ℕ × List ℕ) =>
      (x.1, (List.range x.1.length).foldl (scatterIdxStep x.1) x.2)) :=
  verified_bounded(foldPlan (fun x : List ℕ => x.length) scatterIdxStep,
    scatterIdxWork, foldPlan_cost (fun x : List ℕ => x.length) scatterIdxStep)

def rankFillEntry (x : List ℕ × List ℕ × List ℕ) (i : ℕ) : ℕ :=
  Coordinates.read x.2.2 i - Coordinates.read x.2.1 (Coordinates.read x.1 i)

def rankFillWork (x : List ℕ × List ℕ × List ℕ) : ℕ := 3 * x.1.length + 4
instance : Growth rankFillWork := by unfold rankFillWork; infer_instance

noncomputable def rankFillRegion :
    VerifiedRegion (fun x : List ℕ × List ℕ × List ℕ =>
      (x, (List.range x.1.length).map (rankFillEntry x))) :=
  verified_bounded(Algorithm.fillRows (fun x : List ℕ × List ℕ × List ℕ => x.1.length) rankFillEntry,
    rankFillWork, fill_cost (fun x : List ℕ × List ℕ × List ℕ => x.1.length) rankFillEntry)

noncomputable def prefixRegion :
    VerifiedRegion (fun counts : List ℕ => (counts, prefixStartsEnds counts)) :=
  let s1 := (verified_action(fun c : List ℕ => (c.length, c))).thenDo (zeroNatRegion.first (List ℕ))
  let s2 := s1.thenDo (verified_action(fun y : (ℕ × List ℕ) × List ℕ => (y.1.1, (y.1.2, y.2))))
  let s3 := s2.thenDo (zeroNatRegion.first (List ℕ × List ℕ))
  let s4 := s3.thenDo (verified_action(fun y : (ℕ × List ℕ) × (List ℕ × List ℕ) =>
    (y.2.2, (y.2.1, y.1.2, 0))))
  let s5 := s4.thenDo prefixFoldRegion
  (s5.thenDo (verified_action(fun y : List ℕ × (List ℕ × List ℕ × ℕ) =>
    (y.1, (y.2.1, y.2.2.1))))).congr (fun _ => rfl)

theorem prefixRegion_cost (counts : List ℕ) :
    prefixRegion.plan.cost counts ≤ 10 * counts.length + 15 := by
  change 1 + (3 * counts.length + 4) + 1 + (3 * counts.length + 4) + 1 +
    (4 * counts.length + 3) + 1 ≤ _
  omega

noncomputable def bucketIndicesRegion :
    VerifiedRegion (fun x : ℕ × List ℕ => (x, bucketIndices x.1 x.2)) :=
  let s1 := zeroNatRegion.first (List ℕ)
  let s2 := s1.thenDo (verified_action(fun y : (ℕ × List ℕ) × List ℕ =>
    ((y.2, y.1.2), y.1.1)))
  let s3 := s2.thenDo (countKeysFoldRegion.first ℕ)
  let s4 := s3.thenDo (verified_action(fun y : (List ℕ × List ℕ) × ℕ =>
    (y.1.2, (y.2, y.1.1))))
  let s5 := s4.thenDo (prefixRegion.first (ℕ × List ℕ))
  let s6 := s5.thenDo (verified_action(fun y : (List ℕ × (List ℕ × List ℕ)) × (ℕ × List ℕ) =>
    (y.1.2.1, (y.2, y.1.1, y.1.2.2))))
  let s7 := s6.thenDo (natList.first ((ℕ × List ℕ) × List ℕ × List ℕ))
  let s8 := s7.thenDo (verified_action(fun y : (List ℕ × List ℕ) × ((ℕ × List ℕ) × List ℕ × List ℕ) =>
    (y.2.1.2.length, (y.1.1, y.1.2, y.2))))
  let s9 := s8.thenDo (zeroNatRegion.first (List ℕ × List ℕ × (ℕ × List ℕ) × List ℕ × List ℕ))
  let s10 := s9.thenDo (verified_action(fun y : (ℕ × List ℕ) ×
      (List ℕ × List ℕ × (ℕ × List ℕ) × List ℕ × List ℕ) =>
    (y.1.1, (y.1.2, y.2))))
  let s11 := s10.thenDo (zeroNatRegion.first
    (List ℕ × List ℕ × List ℕ × (ℕ × List ℕ) × List ℕ × List ℕ))
  let s12 := s11.thenDo (verified_action(fun y : (ℕ × List ℕ) ×
      (List ℕ × List ℕ × List ℕ × (ℕ × List ℕ) × List ℕ × List ℕ) =>
    ((y.2.2.2.2.1.2, (y.2.2.1, y.2.1, y.1.2)),
      (y.2.2.2.2.1.1, y.2.2.2.1, y.2.2.2.2.2.1, y.2.2.2.2.2.2))))
  let s13 := s12.thenDo (scatterIdxFoldRegion.first (ℕ × List ℕ × List ℕ × List ℕ))
  let s14 := s13.thenDo (verified_action(fun y : (List ℕ × (List ℕ × List ℕ × List ℕ)) ×
      (ℕ × List ℕ × List ℕ × List ℕ) =>
    ((y.1.1, y.2.2.1, y.1.2.2.2), (y.2.1, y.2.2.2.1, y.2.2.2.2, y.1.2.2.1))))
  let s15 := s14.thenDo (rankFillRegion.first (ℕ × List ℕ × List ℕ × List ℕ))
  (s15.thenDo (verified_action(fun y : ((List ℕ × List ℕ × List ℕ) × List ℕ) ×
      (ℕ × List ℕ × List ℕ × List ℕ) =>
    ((y.2.1, y.1.1.1), (y.2.2.1, y.2.2.2.1, y.2.2.2.2, y.1.2))))).congr (fun _ => rfl)

theorem bucketIndicesRegion_cost (B : ℕ) (keys : List ℕ) :
    bucketIndicesRegion.plan.cost (B, keys) ≤ 17 * keys.length + 16 * B + 50 := by
  have hlen : (countKeys B keys).length = B := (countKeys_foldl B keys keys.length le_rfl).1
  have hse1 : (prefixStartsEnds (countKeys B keys)).1.length = B :=
    (prefixStartsEnds_spec (countKeys B keys)).1.trans hlen
  have hp : prefixRegion.plan.cost (countKeys B keys) ≤ 10 * B + 15 := by
    simpa [hlen] using prefixRegion_cost (countKeys B keys)
  change (3 * B + 4) + 1 + (4 * keys.length + 3) + 1 +
    prefixRegion.plan.cost (countKeys B keys) + 1 +
    (3 * (prefixStartsEnds (countKeys B keys)).1.length + 4) + 1 +
    (3 * keys.length + 4) + 1 + (3 * keys.length + 4) + 1 +
    (4 * keys.length + 3) + 1 + (3 * keys.length + 4) + 1 ≤ _
  rw [hse1]
  omega

/-! ## Generic bucketing of `List (ℕ × Entry)` -/

def countTagStep (xs : List Tagged) (counts : List ℕ) (i : ℕ) : List ℕ :=
  let b := (Coordinates.read xs i).1
  counts.set b (Coordinates.read counts b + 1)

def countTag (B : ℕ) (xs : List Tagged) : List ℕ :=
  (List.range xs.length).foldl (countTagStep xs) ((List.range B).map fun _ => 0)

def scatterTagStep (xs : List Tagged) (st : List ℕ × List Entry) (i : ℕ) :
    List ℕ × List Entry :=
  let e := Coordinates.read xs i
  let pos := Coordinates.read st.1 e.1
  (st.1.set e.1 (pos + 1), st.2.set pos e.2)

/-- `(counts, ends, flat)` for tagged entries with keys in `[0, B)`. -/
def bucketEntries (B : ℕ) (xs : List Tagged) : List ℕ × List ℕ × List Entry :=
  let counts := countTag B xs
  let se := prefixStartsEnds counts
  let z := (List.range xs.length).map fun _ => ((0, (0, 0)) : Entry)
  let out := (List.range xs.length).foldl (scatterTagStep xs) (se.1, z)
  (counts, se.2, out.2)

private theorem countTag_eq_countKeys (B : ℕ) (xs : List Tagged) :
    countTag B xs = countKeys B (xs.map Prod.fst) := by
  unfold countTag countKeys
  rw [List.length_map]
  have aux : ∀ k ≤ xs.length,
      (List.range k).foldl (countTagStep xs) ((List.range B).map fun _ => 0) =
      (List.range k).foldl (countKeysStep (xs.map Prod.fst)) ((List.range B).map fun _ => 0) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk' : k < xs.length := Nat.lt_of_succ_le hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil, ih hk'.le]
      unfold countTagStep countKeysStep
      have hr : Coordinates.read (xs.map Prod.fst) k = (Coordinates.read xs k).1 := by
        simp [Coordinates.read, List.getElem?_eq_getElem hk']
      rw [hr]
  exact aux xs.length le_rfl

private theorem bucketEntries_scatter (B : ℕ) (xs : List Tagged)
    (hB : ∀ e ∈ xs, e.1 < B) :
    let keys := xs.map Prod.fst
    let counts := countTag B xs
    let se := prefixStartsEnds counts
    let z := (List.range xs.length).map fun _ => ((0, (0, 0)) : Entry)
    ∀ k ≤ xs.length,
      let st := (List.range k).foldl (scatterTagStep xs) (se.1, z)
      st.1.length = B ∧ st.2.length = xs.length ∧
      (∀ b < B, Coordinates.read st.1 b =
        Coordinates.read se.1 b + ((xs.take k).filter fun e => decide (e.1 = b)).length) ∧
      (∀ b < B, ∀ r < ((xs.take k).filter fun e => decide (e.1 = b)).length,
        Coordinates.read st.2 (Coordinates.read se.1 b + r) =
          (((xs.take k).filter fun e => decide (e.1 = b)).map Prod.snd).getD r default) := by
  intro keys counts se z
  have hkeysB : ∀ i < keys.length, Coordinates.read keys i < B := by
    intro i hi
    have hi' : i < xs.length := by simpa [keys] using hi
    have hr : Coordinates.read keys i = (xs[i]'hi').1 := by
      simp [keys, Coordinates.read, List.getElem?_eq_getElem hi']
    rw [hr]
    exact hB _ (List.getElem_mem hi')
  have hcntEq : counts = countKeys B keys := countTag_eq_countKeys B xs
  obtain ⟨hcntLen, hcntRead, hcntSum⟩ := countKeys_spec B keys hkeysB
  rw [← hcntEq] at hcntLen hcntRead hcntSum
  have hcntSum' : counts.sum = xs.length := by simpa [keys] using hcntSum
  have hfilt_eq : ∀ b k, k ≤ xs.length →
      ((List.range k).filter fun i => decide (Coordinates.read keys i = b)).length =
        ((xs.take k).filter fun e => decide (e.1 = b)).length := by
    intro b k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k < xs.length := Nat.lt_of_succ_le hk
      rw [List.range_succ, List.filter_append, List.length_append,
        List.take_succ_eq_append_getElem hk', List.filter_append, List.length_append,
        ih hk'.le]
      have hr : Coordinates.read keys k = (xs[k]'hk').1 := by
        simp [keys, Coordinates.read, List.getElem?_eq_getElem hk']
      simp only [List.filter_cons, List.filter_nil, hr]
      split_ifs <;> rfl
  have hcntRead' : ∀ b < B, Coordinates.read counts b =
      (xs.filter fun e => decide (e.1 = b)).length := by
    intro b hb
    rw [hcntRead b hb, List.length_map, hfilt_eq b xs.length le_rfl, List.take_length]
  obtain ⟨hse1, hse2, hseStart, hseEnd, _⟩ := prefixStartsEnds_spec counts
  have hstart_add : ∀ b < B,
      Coordinates.read se.1 b + Coordinates.read counts b ≤ xs.length := by
    intro b hb
    have hb' : b < counts.length := hcntLen.symm ▸ hb
    rw [hseStart b hb', ← hcntSum']
    have h1 : (counts.take b).sum + Coordinates.read counts b = (counts.take (b + 1)).sum := by
      rw [List.take_succ_eq_append_getElem hb', List.sum_append, List.sum_singleton]
      simp [Coordinates.read, List.getElem?_eq_getElem hb']
    rw [h1]
    obtain ⟨t, ht⟩ := List.take_prefix (b + 1) counts
    have hsum_eq : counts.sum = (counts.take (b + 1)).sum + t.sum := by
      conv_lhs => rw [← ht]
      rw [List.sum_append]
    show (counts.take (b + 1)).sum ≤ counts.sum
    omega
  have hdisj : ∀ b1 < B, ∀ b2 < B, b1 ≠ b2 → ∀ r1 < Coordinates.read counts b1,
      ∀ r2 < Coordinates.read counts b2,
      Coordinates.read se.1 b1 + r1 ≠ Coordinates.read se.1 b2 + r2 := by
    intro b1 hb1 b2 hb2 hne r1 hr1 r2 hr2
    have aux : ∀ a c, a < c → c < B →
        Coordinates.read se.1 a + Coordinates.read counts a ≤ Coordinates.read se.1 c := by
      intro a c hac hc
      have ha' : a < counts.length := hcntLen.symm ▸ (hac.trans hc)
      have hc' : c < counts.length := hcntLen.symm ▸ hc
      rw [hseStart a ha', hseStart c hc']
      have h1 : (counts.take a).sum + Coordinates.read counts a = (counts.take (a + 1)).sum := by
        rw [List.take_succ_eq_append_getElem ha', List.sum_append, List.sum_singleton]
        simp [Coordinates.read, List.getElem?_eq_getElem ha']
      rw [h1]
      have hpre : counts.take (a + 1) <+: counts.take c := by
        have ht := List.take_prefix (a + 1) (counts.take c)
        rwa [List.take_take, Nat.min_eq_left (by omega)] at ht
      obtain ⟨t, ht⟩ := hpre
      rw [← ht, List.sum_append]
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := aux b1 b2 hlt hb2; omega
    · have := aux b2 b1 hgt hb1; omega
  intro k hk
  induction k with
  | zero =>
    refine ⟨hse1.trans hcntLen, by simp [z], ?_, ?_⟩
    · intro b _; simp
    · intro b _ r hr; simp at hr
  | succ k ih =>
    have hk' : k < xs.length := Nat.lt_of_succ_le hk
    obtain ⟨hl1, hl2, hcur, hflat⟩ := ih hk'.le
    dsimp only
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := (List.range k).foldl (scatterTagStep xs) (se.1, z)
    have hread : Coordinates.read xs k = xs[k]'hk' := by
      simp [Coordinates.read, List.getElem?_eq_getElem hk']
    set bk := (xs[k]'hk').1
    have hbk : bk < B := hB _ (List.getElem_mem hk')
    set fk := (xs.take k).filter fun e => decide (e.1 = bk)
    have htake1 : xs.take (k + 1) = xs.take k ++ [xs[k]'hk'] :=
      List.take_succ_eq_append_getElem hk'
    have hfk_lt : fk.length < Coordinates.read counts bk := by
      rw [hcntRead' bk hbk]
      obtain ⟨t, ht⟩ := List.take_prefix (k + 1) xs
      have : xs.filter (fun e => decide (e.1 = bk)) =
          (xs.take (k + 1)).filter (fun e => decide (e.1 = bk)) ++
            t.filter (fun e => decide (e.1 = bk)) := by
        conv_lhs => rw [← ht]; rw [List.filter_append]
      rw [this, List.length_append, htake1, List.filter_append, List.length_append]
      simp only [List.filter_cons, List.filter_nil]
      have hdec : decide ((xs[k]'hk').1 = bk) = true := decide_eq_true rfl
      rw [if_pos hdec, List.length_singleton]
      change fk.length < fk.length + 1 + _
      omega
    have hpos_val : Coordinates.read st.1 bk = Coordinates.read se.1 bk + fk.length :=
      hcur bk hbk
    have hpos_lt : Coordinates.read st.1 bk < st.2.length := by
      rw [hpos_val, hl2]
      have := hstart_add bk hbk
      omega
    have hbk_eq : (xs[k]'hk').1 = bk := rfl
    unfold scatterTagStep
    dsimp only
    rw [hread]
    refine ⟨by simp [hl1], by simp [hl2], ?_, ?_⟩
    · intro b hb
      rw [htake1, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
      by_cases hbb : b = bk
      · rw [hbb, hbk_eq]
        have hlt : bk < st.1.length := hl1.symm ▸ hbk
        have hdec : decide (bk = bk) = true := decide_eq_true rfl
        rw [if_pos hdec, List.length_singleton]
        simp only [Coordinates.read, List.getElem?_set_self hlt, Option.getD_some]
        have := hcur bk hbk
        simp only [Coordinates.read] at this
        omega
      · have hne : bk ≠ b := Ne.symm hbb
        rw [hbk_eq]
        have hdec : decide (bk = b) = false := decide_eq_false hne
        rw [if_neg (by simp [hdec]), List.length_nil, Nat.add_zero]
        simp only [Coordinates.read, List.getElem?_set_ne hne]
        exact hcur b hb
    · intro b hb r hr
      rw [htake1, List.filter_append, List.filter_cons, List.filter_nil] at hr ⊢
      by_cases hbb : b = bk
      · rw [hbb, hbk_eq] at hr ⊢
        have hdec : decide (bk = bk) = true := decide_eq_true rfl
        rw [if_pos hdec] at hr ⊢
        simp only [List.length_append, List.length_singleton, List.map_append, List.map_cons,
          List.map_nil] at hr ⊢
        by_cases hrf : r = fk.length
        · subst hrf
          rw [← hpos_val]
          have hset : (st.2.set (Coordinates.read st.1 bk) (xs[k]'hk').2)[Coordinates.read st.1 bk]?.getD default =
              (xs[k]'hk').2 := by
            rw [List.getElem?_set_self hpos_lt, Option.getD_some]
          rw [Coordinates.read, hset, List.getD_eq_getElem?_getD]
          have hml : (fk.map Prod.snd).length = fk.length := List.length_map Prod.snd
          rw [List.getElem?_append_right hml.le, hml, Nat.sub_self]
          rfl
        · have hrlt : r < fk.length := by
            change r < fk.length + 1 at hr
            omega
          have hne : Coordinates.read st.1 bk ≠ Coordinates.read se.1 bk + r := by omega
          have hml : r < (fk.map Prod.snd).length := by simpa using hrlt
          rw [Coordinates.read, List.getElem?_set_ne hne,
            List.getD_eq_getElem?_getD, List.getElem?_append_left hml]
          simpa [Coordinates.read, List.getD_eq_getElem?_getD] using hflat bk hbk r hrlt
      · have hne_b : bk ≠ b := Ne.symm hbb
        rw [hbk_eq] at hr ⊢
        have hdec : decide (bk = b) = false := decide_eq_false hne_b
        rw [if_neg (by simp [hdec]), List.append_nil] at hr ⊢
        have hr_le : r < Coordinates.read counts b := by
          rw [hcntRead' b hb]
          obtain ⟨t, ht⟩ := List.take_prefix k xs
          have : xs.filter (fun e => decide (e.1 = b)) =
              (xs.take k).filter (fun e => decide (e.1 = b)) ++
                t.filter (fun e => decide (e.1 = b)) := by
            conv_lhs => rw [← ht]; rw [List.filter_append]
          rw [this, List.length_append]
          omega
        have hne : Coordinates.read st.1 bk ≠ Coordinates.read se.1 b + r := by
          rw [hpos_val]
          exact hdisj bk hbk b hb hne_b fk.length hfk_lt r hr_le
        rw [Coordinates.read, List.getElem?_set_ne hne]
        exact hflat b hb r hr

theorem bucketEntries_spec (B : ℕ) (xs : List Tagged) (hB : ∀ e ∈ xs, e.1 < B) :
    let out := bucketEntries B xs
    out.1.length = B ∧ out.2.1.length = B ∧ out.2.2.length = xs.length ∧
    (∀ b < B, Coordinates.read out.1 b = (xs.filter fun e => decide (e.1 = b)).length) ∧
    out.2.1 = Segments.prefixEnds 0 out.1 ∧
    (∀ b < B, Segments.slice (out.2.1, out.2.2) b =
      (xs.filter fun e => decide (e.1 = b)).map Prod.snd) := by
  have hkeysB : ∀ i < (xs.map Prod.fst).length, Coordinates.read (xs.map Prod.fst) i < B := by
    intro i hi
    have hi' : i < xs.length := by simpa using hi
    have hr : Coordinates.read (xs.map Prod.fst) i = (xs[i]'hi').1 := by
      simp [Coordinates.read, List.getElem?_eq_getElem hi']
    rw [hr]
    exact hB _ (List.getElem_mem hi')
  have hcntEq : countTag B xs = countKeys B (xs.map Prod.fst) := countTag_eq_countKeys B xs
  obtain ⟨hcntLen, hcntRead, hcntSum⟩ := countKeys_spec B (xs.map Prod.fst) hkeysB
  rw [← hcntEq] at hcntLen hcntRead hcntSum
  have hcntSum' : (countTag B xs).sum = xs.length := by simpa using hcntSum
  have hcntRead' : ∀ b < B, Coordinates.read (countTag B xs) b =
      (xs.filter fun e => decide (e.1 = b)).length := by
    intro b hb
    rw [hcntRead b hb, List.length_map]
    have aux : ∀ k ≤ xs.length,
        ((List.range k).filter fun i => decide (Coordinates.read (xs.map Prod.fst) i = b)).length =
          ((xs.take k).filter fun e => decide (e.1 = b)).length := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk' : k < xs.length := Nat.lt_of_succ_le hk
        rw [List.range_succ, List.filter_append, List.length_append,
          List.take_succ_eq_append_getElem hk', List.filter_append, List.length_append, ih hk'.le]
        have hr : Coordinates.read (xs.map Prod.fst) k = (xs[k]'hk').1 := by
          simp [Coordinates.read, List.getElem?_eq_getElem hk']
        simp only [List.filter_cons, List.filter_nil, hr]
        split_ifs <;> rfl
    simpa using aux xs.length le_rfl
  obtain ⟨hse1, hse2, hseStart, hseEnd, hseEq⟩ := prefixStartsEnds_spec (countTag B xs)
  obtain ⟨-, hl2, -, hflat⟩ := bucketEntries_scatter B xs hB xs.length le_rfl
  simp only [List.take_length] at hflat
  refine ⟨hcntLen, hse2.trans hcntLen, hl2, hcntRead', hseEq, fun b hb => ?_⟩
  have hb' : b < (countTag B xs).length := hcntLen.symm ▸ hb
  set flat := ((List.range xs.length).foldl (scatterTagStep xs)
    ((prefixStartsEnds (countTag B xs)).1, (List.range xs.length).map fun _ => (0, (0, 0)))).2
  have hstop : Segments.stop (A := Entry) ((prefixStartsEnds (countTag B xs)).2, flat) b =
      ((countTag B xs).take (b + 1)).sum := hseEnd b hb'
  have hstart : Segments.start (A := Entry) ((prefixStartsEnds (countTag B xs)).2, flat) b =
      ((countTag B xs).take b).sum := by
    unfold Segments.start
    cases b with
    | zero => simp
    | succ b => exact hseEnd b (by omega)
  have hlen_eq : ((countTag B xs).take (b + 1)).sum - ((countTag B xs).take b).sum =
      (xs.filter fun e => decide (e.1 = b)).length := by
    rw [List.take_succ_eq_append_getElem hb', List.sum_append, List.sum_singleton,
      Nat.add_sub_cancel_left]
    have hr : Coordinates.read (countTag B xs) b = (countTag B xs)[b]'hb' := by
      simp [Coordinates.read, List.getElem?_eq_getElem hb']
    rw [← hr, hcntRead' b hb]
  have hle_tot : ((countTag B xs).take (b + 1)).sum ≤ xs.length := by
    rw [← hcntSum']
    obtain ⟨t, ht⟩ := List.take_prefix (b + 1) (countTag B xs)
    conv_rhs => rw [← ht]
    rw [List.sum_append]
    omega
  have hrl : Segments.rowLength ((prefixStartsEnds (countTag B xs)).2, flat) b =
      (xs.filter fun e => decide (e.1 = b)).length := by
    unfold Segments.rowLength Segments.size
    rw [hstop, hstart, hl2, Nat.min_eq_left (by omega)]
    exact hlen_eq
  unfold bucketEntries
  dsimp only
  rw [Segments.slice_eq_items]
  apply List.ext_getElem
  · simp only [IndexView.length_items, Segments.rowView_length, List.length_map]
    exact hrl
  · intro r hr1 hr2
    rw [IndexView.getElem_items]
    simp only [Segments.rowView_get, Segments.entry]
    have hr2' : r < (xs.filter fun e => decide (e.1 = b)).length := by simpa using hr2
    have hr' : r < Segments.rowLength ((prefixStartsEnds (countTag B xs)).2, flat) b :=
      hrl ▸ hr2'
    rw [if_pos hr', hstart, ← hseStart b hb']
    have hf := hflat b hb r hr2'
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr2, Option.getD_some] at hf
    exact hf

/-! ## Compiled region for `bucketEntries` -/

def countTagWork (x : List Tagged × List ℕ) : ℕ := 4 * x.1.length + 3
instance : Growth countTagWork := by unfold countTagWork; infer_instance

noncomputable def countTagFoldRegion :
    VerifiedRegion (fun x : List Tagged × List ℕ =>
      (x.1, (List.range x.1.length).foldl (countTagStep x.1) x.2)) :=
  verified_bounded(foldPlan (fun x : List Tagged => x.length) countTagStep,
    countTagWork, foldPlan_cost (fun x : List Tagged => x.length) countTagStep)

def zeroEntryWork (n : ℕ) : ℕ := 3 * n + 4
instance : Growth zeroEntryWork := by unfold zeroEntryWork; infer_instance

noncomputable def zeroEntryRegion :
    VerifiedRegion (fun n : ℕ =>
      (n, (List.range n).map fun _ => ((0, (0, 0)) : Entry))) :=
  verified_bounded(Algorithm.fillRows (fun n : ℕ => n) (fun _ _ => ((0, (0, 0)) : Entry)),
    zeroEntryWork, fill_cost (fun n : ℕ => n) (fun _ _ => ((0, (0, 0)) : Entry)))

def scatterTagWork (x : List Tagged × (List ℕ × List Entry)) : ℕ := 4 * x.1.length + 3
instance : Growth scatterTagWork := by unfold scatterTagWork; infer_instance

noncomputable def scatterTagFoldRegion :
    VerifiedRegion (fun x : List Tagged × (List ℕ × List Entry) =>
      (x.1, (List.range x.1.length).foldl (scatterTagStep x.1) x.2)) :=
  verified_bounded(foldPlan (fun x : List Tagged => x.length) scatterTagStep,
    scatterTagWork, foldPlan_cost (fun x : List Tagged => x.length) scatterTagStep)

noncomputable def bucketEntriesRegion :
    VerifiedRegion (fun x : ℕ × List Tagged => (x, bucketEntries x.1 x.2)) :=
  let s1 := zeroNatRegion.first (List Tagged)
  let s2 := s1.thenDo (verified_action(fun y : (ℕ × List ℕ) × List Tagged =>
    ((y.2, y.1.2), y.1.1)))
  let s3 := s2.thenDo (countTagFoldRegion.first ℕ)
  let s4 := s3.thenDo (verified_action(fun y : (List Tagged × List ℕ) × ℕ =>
    (y.1.2, (y.2, y.1.1))))
  let s5 := s4.thenDo (prefixRegion.first (ℕ × List Tagged))
  let s6 := s5.thenDo (verified_action(fun y : (List ℕ × (List ℕ × List ℕ)) × (ℕ × List Tagged) =>
    (y.2.2.length, (y.2, y.1))))
  let s7 := s6.thenDo (zeroEntryRegion.first ((ℕ × List Tagged) × List ℕ × (List ℕ × List ℕ)))
  let s8 := s7.thenDo (verified_action(fun y : (ℕ × List Entry) ×
      ((ℕ × List Tagged) × List ℕ × (List ℕ × List ℕ)) =>
    ((y.2.1.2, (y.2.2.2.1, y.1.2)), (y.2.1.1, y.2.2.1, y.2.2.2.2))))
  let s9 := s8.thenDo (scatterTagFoldRegion.first (ℕ × List ℕ × List ℕ))
  (s9.thenDo (verified_action(fun y : (List Tagged × (List ℕ × List Entry)) ×
      (ℕ × List ℕ × List ℕ) =>
    ((y.2.1, y.1.1), (y.2.2.1, y.2.2.2, y.1.2.2))))).congr (fun _ => rfl)

theorem bucketEntriesRegion_cost (B : ℕ) (xs : List Tagged) :
    bucketEntriesRegion.plan.cost (B, xs) ≤ 11 * xs.length + 13 * B + 34 := by
  have hlen : (countTag B xs).length = B := by
    rw [countTag_eq_countKeys]
    exact (countKeys_foldl B (xs.map Prod.fst) (xs.map Prod.fst).length le_rfl).1
  have hp : prefixRegion.plan.cost (countTag B xs) ≤ 10 * B + 15 := by
    simpa [hlen] using prefixRegion_cost (countTag B xs)
  change (3 * B + 4) + 1 + (4 * xs.length + 3) + 1 +
    prefixRegion.plan.cost (countTag B xs) + 1 +
    (3 * xs.length + 4) + 1 + (4 * xs.length + 3) + 1 ≤ _
  omega

end BlockFlow.Word.Setup.Bucket
