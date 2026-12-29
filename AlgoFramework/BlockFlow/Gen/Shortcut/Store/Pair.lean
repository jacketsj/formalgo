import BlockFlow.Gen.Shortcut.Store.Work
import BlockFlow.Gen.Shortcut.Local

/-!
# Indexed implementation of one local shortcut pairing

Clean the incoming and outgoing stacks of the chosen balanced vertex,
select their live heads, erase both handles, and allocate the replacement
records. The resulting logical view is exactly an admissible local
pairing. Each pairing allocates at most two handles, touches only the
other two endpoints' degrees besides the chosen vertex, and accounts
for the exact number of stale stack entries skipped.
-/

namespace BlockFlow.Gen.Shortcut.ArcStore

variable {V : Type*} [DecidableEq V]

/-- Erase the selected handles and allocate their shortcut/remainder records. -/
noncomputable def spliceAt (s : ArcStore V) (i j : ℕ) (a b : Arc V) : ArcStore V :=
  insertAll (a.splice b) ((s.erase i a).erase j b)

-- Sketch: The second selected handle is distinct from the first, so it remains
-- live after the first erasure. Each erasure and insertion preserves validity.
theorem valid_spliceAt {s : ArcStore V} (h : s.Valid) {i j : ℕ} {a b : Arc V}
    (hi : i < s.slots.next) (hj : j < s.slots.next) (hne : j ≠ i)
    (ha : s.slots.get i = some a) (hb : s.slots.get j = some b) : (s.spliceAt i j a b).Valid := by
  have hget : (s.erase i a).slots.get j = some b := (s.slots.get_erase_other hne).trans hb
  exact valid_insertAll _ (valid_erase (valid_erase h hi ha) hj hget)

-- Sketch: The logical view of the two erasures is exactly the original list
-- minus the selected occurrences, up to list permutation. Prefixing the
-- splice records implements the certified `LocalPair.next` view.
theorem spliceAt_localPair {s : ArcStore V} {i j : ℕ} {a b : Arc V} {v : V}
    (hi : i < s.slots.next) (hj : j < s.slots.next) (hne : j ≠ i)
    (ha : s.slots.get i = some a) (hb : s.slots.get j = some b)
    (hav : a.Valid) (hbv : b.Valid) (hhead : a.head = v) (htail : b.tail = v) :
    ∃ p : LocalPair v s.view, (s.spliceAt i j a b).view = p.next := by
  have hp₁ := view_erase_perm s hi ha
  have hget : (s.erase i a).slots.get j = some b := (s.slots.get_erase_other hne).trans hb
  have hp₂ := view_erase_perm (s.erase i a) hj hget
  let p : LocalPair v s.view := ⟨a, b, ((s.erase i a).erase j b).view,
    hp₁.trans (hp₂.cons a), hhead, htail, hav, hbv⟩
  exact ⟨p, view_insertAll _ _⟩

-- Sketch: Erasures do not allocate handles and the splice has at most two records.
theorem spliceAt_next_le (s : ArcStore V) (i j : ℕ) (a b : Arc V) :
    (s.spliceAt i j a b).slots.next ≤ s.slots.next + 2 := by
  rw [spliceAt, next_insertAll]
  change s.slots.next + (a.splice b).length ≤ s.slots.next + 2
  exact Nat.add_le_add_left (Arc.splice_length a b) _

-- Sketch: An erasure changes only the two endpoint cells.
theorem erase_degree_other (s : ArcStore V) (i : ℕ) (a : Arc V) {w : V}
    (ht : a.tail ≠ w) (hh : a.head ≠ w) : (s.erase i a).degrees w = s.degrees w := by
  change decDegree s.degrees a w = _
  simp [decDegree_eq, Arc.incidence, ht, hh]

-- Sketch: Repeated insertions keep a degree unchanged if no inserted arc
-- touches that vertex.
theorem insertAll_degree_other (s : ArcStore V) (es : List (Arc V)) {w : V}
    (h : ∀ a ∈ es, a.tail ≠ w ∧ a.head ≠ w) : (insertAll es s).degrees w = s.degrees w := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    change incDegree (insertAll es s).degrees a w = _
    rw [incDegree_eq, ht]
    simp [Arc.incidence, ha.1, ha.2]

-- Sketch: All replacement endpoints belonged to the selected pair, so the
-- degree of an unrelated vertex is unchanged in both erasures and insertions.
theorem spliceAt_degree_other (s : ArcStore V) (i j : ℕ) (a b : Arc V) {w : V}
    (hat : a.tail ≠ w) (hah : a.head ≠ w) (hbt : b.tail ≠ w) (hbh : b.head ≠ w) :
    (s.spliceAt i j a b).degrees w = s.degrees w := by
  rw [spliceAt, insertAll_degree_other _ _ (Arc.splice_endpoints (P := fun z => z ≠ w)
    (Q := fun z => z ≠ w) ⟨hat, hah⟩ ⟨hbt, hbh⟩), erase_degree_other _ _ _ hbt hbh,
    erase_degree_other _ _ _ hat hah]

/-- Output of a successful indexed pairing. `touched` lists the two endpoints
that can have their degrees changed besides the chosen vertex. -/
structure PairResult (V : Type*) where
  store : ArcStore V
  skipped : ℕ
  touched : List V

/-- A successful live pair uses the two cleaned stack heads. The optional
fallback makes the operation total when the caller violates its balanced,
positive-degree precondition. -/
noncomputable def pairStep (s : ArcStore V) (v : V) : Option (PairResult V) :=
  let t := s.trimAdj true v
  let u := t.trimAdj false v
  match u.headRecord true v, u.headRecord false v with
  | some (i, a), some (j, b) => some ⟨u.spliceAt i j a b, s.skipped true v + t.skipped false v, [a.tail, b.head]⟩
  | _, _ => none

-- Sketch: A lookup in the other direction remains unchanged by cleaning one stack.
theorem headRecord_trim_other (s : ArcStore V) {dir dir' : Bool} (v : V) (hne : dir' ≠ dir) :
    (s.trimAdj dir v).headRecord dir' v = s.headRecord dir' v := by
  unfold headRecord
  rw [trimAdj, replaceAdj_other _ _ (Or.inl hne)]
  rfl

-- Sketch: At a balanced positive-degree vertex both direction lookups succeed.
-- Their live handles are distinct since the records are not loops. Use the
-- indexed splice contract to obtain the local pairing relation and preserve
-- the store invariant. Only the two other endpoints can change degree.
theorem pairStep_correct {s : ArcStore V} (h : s.Valid) {v : V} (hvalid : ∀ a ∈ s.view, a.Valid)
    (hbal : balance s.view v = 0) (hdeg : 0 < s.degrees v) :
    ∃ r, pairStep s v = some r ∧ r.store.Valid ∧ (localModel v).step s.view r.store.view ∧
      r.store.slots.next ≤ s.slots.next + 2 ∧ r.touched.length = 2 ∧
      ∀ w, w ≠ v → w ∉ r.touched → r.store.degrees w = s.degrees w := by
  let t := s.trimAdj true v
  let u := t.trimAdj false v
  have ht := valid_trimAdj h true v
  have hu := valid_trimAdj ht false v
  have hdeg' : 0 < degree s.view v := h.degrees_eq v ▸ hdeg
  obtain ⟨⟨a₀, ha₀, hhead₀⟩, b₀, hb₀, htail₀⟩ := balanced_pair hvalid hbal hdeg'
  cases hI : t.headRecord true v with
  | none => exact ((trimAdj_head_none h true v hI a₀ ha₀) (by simpa [Arc.endpoint] using hhead₀)).elim
  | some p =>
    obtain ⟨i, a⟩ := p
    have hI' : u.headRecord true v = some (i, a) := by
      rw [show u.headRecord true v = t.headRecord true v from headRecord_trim_other t v (by decide)]
      exact hI
    cases hO : u.headRecord false v with
    | none => exact ((trimAdj_head_none ht false v hO b₀ hb₀) (by simpa [Arc.endpoint] using htail₀)).elim
    | some q =>
      obtain ⟨j, b⟩ := q
      obtain ⟨hi, ha, hv₁⟩ := headRecord_spec hu hI'
      obtain ⟨hj, hb, hv₂⟩ := headRecord_spec hu hO
      have hhead : a.head = v := hv₁
      have htail : b.tail = v := hv₂
      have hav : a.Valid := hvalid a ((SlotTable.mem_view u.slots a).mpr ⟨i, hi, ha⟩)
      have hbv : b.Valid := hvalid b ((SlotTable.mem_view u.slots b).mpr ⟨j, hj, hb⟩)
      have hne : j ≠ i := by
        intro he
        subst j
        have hab : a = b := Option.some.inj (ha.symm.trans hb)
        subst b
        exact hav.2 (htail.trans hhead.symm)
      let r : PairResult V := ⟨u.spliceAt i j a b, s.skipped true v + t.skipped false v, [a.tail, b.head]⟩
      refine ⟨r, ?_, valid_spliceAt hu hi hj hne ha hb, ?_, spliceAt_next_le u i j a b, rfl, ?_⟩
      · change (match u.headRecord true v, u.headRecord false v with
          | some (i, a), some (j, b) => some ⟨u.spliceAt i j a b, s.skipped true v + t.skipped false v,
              [a.tail, b.head]⟩
          | _, _ => none) = some r
        rw [hI', hO]
      · exact spliceAt_localPair hi hj hne ha hb hav hbv hhead htail
      · intro w hw hnot
        change w ∉ [a.tail, b.head] at hnot
        have hat : a.tail ≠ w := fun he => hnot (List.mem_cons.mpr (Or.inl he.symm))
        have hbh : b.head ≠ w := fun he => hnot (List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr he.symm)))
        exact spliceAt_degree_other u i j a b hat (hhead.trans_ne hw.symm) (htail.trans_ne hw.symm) hbh

variable [Fintype V]

-- Sketch: Deleting a pair leaves stale entries in place, and its at most two
-- newly allocated records add at most four adjacency entries. The accumulated
-- skipped count is exactly the drop in stack-entry potential from the two
-- cleanups preceding the pair.
theorem pairStep_stale_budget {s : ArcStore V} {v : V} {r : PairResult V}
    (h : pairStep s v = some r) : r.store.adjSize + r.skipped ≤ s.adjSize + 4 := by
  let t := s.trimAdj true v
  let u := t.trimAdj false v
  have ht := adjSize_trim s true v
  have hu := adjSize_trim t false v
  change t.adjSize + s.skipped true v = s.adjSize at ht
  change u.adjSize + t.skipped false v = t.adjSize at hu
  change (match u.headRecord true v, u.headRecord false v with
    | some (i, a), some (j, b) => some ⟨u.spliceAt i j a b, s.skipped true v + t.skipped false v, [a.tail, b.head]⟩
    | _, _ => none) = some r at h
  cases hi : u.headRecord true v with
  | none => simp [hi] at h
  | some p =>
    obtain ⟨i, a⟩ := p
    cases hj : u.headRecord false v with
    | none => simp [hi, hj] at h
    | some q =>
      obtain ⟨j, b⟩ := q
      simp only [hi, hj, Option.some.injEq] at h
      rw [← h]
      change (u.spliceAt i j a b).adjSize + (s.skipped true v + t.skipped false v) ≤ _
      rw [spliceAt, adjSize_insertAll, adjSize_erase, adjSize_erase]
      have hl := Arc.splice_length a b
      omega

end BlockFlow.Gen.Shortcut.ArcStore
