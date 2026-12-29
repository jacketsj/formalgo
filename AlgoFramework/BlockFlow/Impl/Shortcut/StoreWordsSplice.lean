import BlockFlow.Impl.Shortcut.StoreWordsErase
import BlockFlow.Gen.Shortcut.Store.Pair

/-! Physical common-grid splicing uses natural comparison
and subtraction. The representation proof preserves both
newest-first occurrence order and exact real arc amounts. -/

namespace BlockFlow.Impl.Shortcut.StoreWords

open Engine Engine.Library.ShortcutStoreWords BlockFlow.Gen.Shortcut

variable {V : Type*} [DecidableEq V] {k : Nat}

-- Sketch: A common positive denominator preserves the
-- ordering of the two nonnegative integer numerators.
theorem amount_le_iff {D : Nat} (hD : 0 < D) {idx : V ↪ Fin k} {r u : Record} {a b : Arc V}
    (ha : ArcRep D idx r a) (hb : ArcRep D idx u b) : amount r ≤ amount u ↔ a.amount ≤ b.amount := by
  rw [← ha.2.2,← hb.2.2,div_le_div_iff_of_pos_right (by exact_mod_cast hD : (0:ℝ)<D)]
  exact_mod_cast (Iff.rfl : amount r ≤ amount u ↔ amount r ≤ amount u)

-- Sketch: The unused positive residual is exact natural
-- subtraction on the common grid; the endpoints are retained.
theorem leftover_rep {D : Nat} (hD : 0 < D) {idx : V ↪ Fin k} {r u : Record} {a b : Arc V}
    (ha : ArcRep D idx r a) (hb : ArcRep D idx u b) (h : amount u ≤ amount r) :
    ArcRep D idx (tail r,head r,amount r-amount u) {a with amount := a.amount-b.amount} := by
  refine ⟨ha.1,ha.2.1,?_⟩
  change ((amount r-amount u : Nat):ℝ)/(D:ℝ) = _
  rw [Nat.cast_sub h,sub_div,ha.2.2,hb.2.2]

-- Sketch: The joined arc is omitted precisely when the
-- outer endpoints coincide. Otherwise it occupies the next
-- unused slot, carrying the smaller common-grid numerator.
theorem join_rep {D : Nat} {idx : V ↪ Fin k} {s : Store} {t : ArcStore V} {r u : Record} {a b : Arc V}
    (h : Rep D idx s t) (ha : ArcRep D idx r a) (hb : ArcRep D idx u b)
    (q : Nat) (z : ℝ) (hq : (q:ℝ)/D = z) (hr : used s < (slots s).length) :
    Rep D idx (insertJoin s r u q) (ArcStore.insertAll (a.joined b z) t) := by
  have he : tail r = head u ↔ a.tail = b.head := by
    rw [ha.1,hb.2.1,Fin.val_inj,idx.injective.eq_iff]
  unfold insertJoin Arc.joined
  by_cases he' : tail r = head u
  · rw [if_pos he',if_pos (he.mp he')]; exact h
  · rw [if_neg he',if_neg (fun hn => he' (he.mpr hn))]
    exact insert_rep h ⟨ha.1,hb.2.1,hq⟩ hr

-- Sketch: In the two numerator order cases, match the two
-- selected amounts exactly. Erase both original occurrences,
-- then insert the join before the optional residual, which
-- is the original reverse insertion order.
theorem splice_rep {D : Nat} (hD : 0 < D) {idx : V ↪ Fin k} {s : Store} {t : ArcStore V}
    (h : Rep D idx s t) {i j : Nat} {a b : Arc V} (hi : i < t.slots.next) (hj : j < t.slots.next)
    (hne : j ≠ i) (ha : t.slots.get i = some a) (hb : t.slots.get j = some b)
    (hroom : used s+2 ≤ (slots s).length) :
    Rep D idx (splice s (i+1) (j+1)) (t.spliceAt i j a b) := by
  let r := (slot s (i+1)).2.1
  let u := (slot s (j+1)).2.1
  let s' := Engine.Library.ShortcutStoreWords.erase (Engine.Library.ShortcutStoreWords.erase s (i+1)) (j+1)
  let t' := (t.erase i a).erase j b
  have hr := (h.live hi ha).2
  have hu := (h.live hj hb).2
  have hs' : Rep D idx s' t' := erase_rep (erase_rep h hi ha) hj ((t.slots.get_erase_other hne).trans hb)
  have huse : used s' = used s := by unfold s'; rw [erase_used,erase_used]
  have hlen : (slots s').length = (slots s).length := (erase_lengths _ _).1.trans (erase_lengths _ _).1
  have hcap : used s' < (slots s').length := by omega
  change Rep D idx (if amount r ≤ amount u then
    let w := insertJoin s' r u (amount r)
    if amount u ≤ amount r then w else Engine.Library.ShortcutStoreWords.insert w (tail u,head u,amount u-amount r)
    else Engine.Library.ShortcutStoreWords.insert (insertJoin s' r u (amount u)) (tail r,head r,amount r-amount u))
    (ArcStore.insertAll (a.splice b) t')
  have hle := amount_le_iff hD hr hu
  have hge := amount_le_iff hD hu hr
  by_cases hru : amount r ≤ amount u
  · have hab := hle.mp hru
    have hjoin := join_rep hs' hr hu (amount r) a.amount hr.2.2 hcap
    have hh : used (insertJoin s' r u (amount r)) < (slots (insertJoin s' r u (amount r))).length := by
      have hused := join_used s' r u (amount r)
      have hlen' : (slots (insertJoin s' r u (amount r))).length = (slots s').length := by
        unfold insertJoin; split; rfl; exact (insert_lengths _ _).1
      omega
    rw [if_pos hru]
    by_cases hur : amount u ≤ amount r
    · have hba := hge.mp hur
      simp [hur,Arc.splice,Arc.taken,min_eq_left hab,Arc.leftover,not_lt.mpr hba]
      exact hjoin
    · have hab' : a.amount < b.amount := lt_of_not_ge (fun h => hur (hge.mpr h))
      simp only [if_neg hur,Arc.splice,Arc.taken,min_eq_left hab,Arc.leftover,lt_irrefl,if_false,if_pos hab',List.nil_append,List.singleton_append,ArcStore.insertAll,List.foldr_cons]
      exact insert_rep hjoin (leftover_rep hD hu hr hru) hh
  · have hba := le_of_not_ge (fun h => hru (hle.mpr h))
    have hba' : b.amount < a.amount := lt_of_not_ge (fun h => hru (hle.mpr h))
    have hjoin := join_rep hs' hr hu (amount u) b.amount hu.2.2 hcap
    have hh : used (insertJoin s' r u (amount u)) < (slots (insertJoin s' r u (amount u))).length := by
      have hused := join_used s' r u (amount u)
      have hlen' : (slots (insertJoin s' r u (amount u))).length = (slots s').length := by
        unfold insertJoin; split; rfl; exact (insert_lengths _ _).1
      omega
    simp only [if_neg hru,Arc.splice,Arc.taken,min_eq_right hba,Arc.leftover,lt_irrefl,if_false,if_pos hba',List.append_nil,List.singleton_append,ArcStore.insertAll,List.foldr_cons]
    exact insert_rep hjoin (leftover_rep hD hr hu (le_of_not_ge hru)) hh

end BlockFlow.Impl.Shortcut.StoreWords
