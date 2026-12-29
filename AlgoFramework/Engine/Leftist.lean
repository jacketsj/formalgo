import Engine.Priority

namespace Engine.Priority.Leftist

universe u

inductive Heap (A : Type u)
  | empty
  | node (rank : ℕ) (root : A) (left right : Heap A)

variable {A : Type u} (key : A → ℕ)

def rank : Heap A → ℕ
  | .empty => 0
  | .node k .. => k

def contents : Heap A → List A
  | .empty => []
  | .node _ x l r => x :: (contents l ++ contents r)

def Valid : Heap A → Prop
  | .empty => True
  | .node k x l r =>
    k = rank r + 1 ∧ rank r ≤ rank l ∧
      Valid l ∧ Valid r ∧ ∀ y ∈ contents l ++ contents r, key x ≤ key y

private def make (x : A) (l r : Heap A) : Heap A :=
  if rank r ≤ rank l then .node (rank r + 1) x l r else .node (rank l + 1) x r l

/-- Merge two heaps and count comparisons between their keys. -/
def merge : Heap A → Heap A → Heap A × ℕ
  | .empty, b => (b, 0)
  | a, .empty => (a, 0)
  | .node k x l r, .node j y s t =>
    if key x ≤ key y then
      let (h, c) := merge r (.node j y s t)
      (make x l h, c + 1)
    else
      let (h, c) := merge (.node k x l r) t
      (make y s h, c + 1)
termination_by a b => sizeOf a + sizeOf b
decreasing_by all_goals (simp_wf; omega)

private theorem make_perm (x : A) (l r : Heap A) :
    (contents (make x l r)).Perm (x :: (contents l ++ contents r)) := by
  simp only [make]
  split
  · exact List.Perm.refl _
  · exact .cons _ List.perm_append_comm

private theorem make_valid (x : A) (l r : Heap A) (hl : Valid key l) (hr : Valid key r)
    (ord : ∀ z ∈ contents l ++ contents r, key x ≤ key z) :
    Valid key (make x l r) := by
  simp only [make]
  split
  · rename_i h
    exact ⟨rfl, h, hl, hr, ord⟩
  · rename_i h
    exact ⟨rfl, by omega, hr, hl, fun z hz => ord z (List.perm_append_comm.mem_iff.mp hz)⟩

theorem merge_spec (a b : Heap A) (ha : Valid key a) (hb : Valid key b) :
    Valid key (merge key a b).1 ∧
      (contents (merge key a b).1).Perm (contents a ++ contents b) ∧
      (merge key a b).2 ≤ rank a + rank b := by
  fun_induction merge key a b with
  | case1 b => simp [hb, contents, rank]
  | case2 a => simp [ha, contents, rank]
  | case3 k x l r j y s t hxy h c he ih =>
    obtain ⟨hk, _, hl, hr, hx⟩ := ha
    obtain ⟨hm, hp, hc⟩ := ih hr hb
    simp only [he] at hm hp
    simp only [he] at hc
    refine ⟨make_valid key x l _ hl hm ?_, ?_, ?_⟩
    · intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hx z (List.mem_append_left _ hz)
      · have hz := hp.mem_iff.mp hz
        rcases List.mem_append.mp hz with hz | hz
        · exact hx z (List.mem_append_right _ hz)
        · apply hxy.trans
          rcases List.mem_cons.mp hz with rfl | hz
          · exact le_rfl
          · exact hb.2.2.2.2 z hz
    · exact (make_perm x l _).trans
        (.cons _ ((List.Perm.append_left _ hp).trans (by simp [contents, List.append_assoc])))
    · change c ≤ rank r + j at hc
      change c + 1 ≤ k + j
      omega
  | case4 k x l r j y s t hxy h c he ih =>
    obtain ⟨hj, _, hs, ht, hy⟩ := hb
    obtain ⟨hm, hp, hc⟩ := ih ha ht
    simp only [he] at hm hp
    simp only [he] at hc
    refine ⟨make_valid key y s _ hs hm ?_, ?_, ?_⟩
    · intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hy z (List.mem_append_left _ hz)
      · have hz := hp.mem_iff.mp hz
        rcases List.mem_append.mp hz with hz | hz
        · have hyx : key y ≤ key x := by omega
          apply hyx.trans
          rcases List.mem_cons.mp hz with rfl | hz
          · exact le_rfl
          · exact ha.2.2.2.2 z hz
        · exact hy z (List.mem_append_right _ hz)
    · refine (make_perm y s _).trans ((List.Perm.cons _ (List.Perm.append_left _ hp)).trans ?_)
      rw [← List.append_assoc]
      exact (List.Perm.cons _ (List.Perm.append_right _ List.perm_append_comm)).trans
        (by rw [List.append_assoc]; exact List.perm_middle.symm)
    · change c ≤ k + rank t at hc
      change c + 1 ≤ k + j
      omega

theorem rank_bound (h : Heap A) (hv : Valid key h) :
    2 ^ rank h ≤ (contents h).length + 1 := by
  induction h with
  | empty => simp [rank, contents]
  | node k x l r hl hr =>
    obtain ⟨rfl, hrel, vl, vr, _⟩ := hv
    have hleft := hl vl
    have hright := hr vr
    have hpow : 2 ^ rank r ≤ 2 ^ rank l := Nat.pow_le_pow_right (by decide) hrel
    change 2 ^ (rank r + 1) ≤ _
    simp only [contents, List.length_cons, List.length_append, Nat.pow_succ]
    omega

theorem comparisons_le (a b : Heap A) (ha : Valid key a) (hb : Valid key b) :
    (merge key a b).2 ≤ ((contents a).length + 1).log2 + ((contents b).length + 1).log2 :=
  Nat.le_trans (merge_spec key a b ha hb).2.2 (Nat.add_le_add
    ((Nat.le_log2 (by omega)).mpr (rank_bound key a ha))
    ((Nat.le_log2 (by omega)).mpr (rank_bound key b hb)))

private def singleton (x : A) : Heap A := .node 1 x .empty .empty

/-- Insert a key and return the number of key comparisons. -/
def pushCount (x : A) (h : Heap A) : Heap A × ℕ := merge key (singleton x) h

/-- Remove the minimum key and return the number of key comparisons. -/
def popCount : Heap A → Option (A × Heap A × ℕ)
  | .empty => none
  | .node _ x l r =>
    let (h, c) := merge key l r
    some (x, h, c)

def queue : Queue A key where
  Rep := Heap A
  empty := .empty
  push := fun x h => (pushCount key x h).1
  pop := fun h => (popCount key h).map fun (x, next, _) => (x, next)
  contents := contents
  Valid := Valid key
  empty_valid := trivial
  empty_contents := rfl
  push_spec := by
    intro h x hh
    obtain ⟨hv, hp, _⟩ := merge_spec key (singleton x) h (by simp [singleton, Valid, rank, contents]) hh
    exact ⟨hv, hp⟩
  pop_none := by
    intro h _ he
    cases h with
    | empty => rfl
    | node k x l r => simp [popCount] at he
  pop_some := by
    intro h x rest hh he
    cases h with
    | empty => simp [popCount] at he
    | node k y l r =>
      simp [popCount] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨_, _, hl, hr, hmin⟩ := hh
      obtain ⟨hv, hp, _⟩ := merge_spec key l r hl hr
      refine ⟨hv, hp.symm.cons _, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact le_rfl
      · exact hmin z hz

theorem push_comparisons (x : A) (h : Heap A) (hv : Valid key h) :
    (pushCount key x h).2 ≤ 1 + ((contents h).length + 1).log2 := by
  have hs : Valid key (singleton x) := by simp [singleton, Valid, rank, contents]
  have hlog : ((contents (singleton x)).length + 1).log2 = 1 := by change (2 : ℕ).log2 = 1; decide
  simpa only [pushCount, hlog] using comparisons_le key (singleton x) h hs hv

theorem pop_comparisons {h : Heap A} {x : A} {r : Heap A} {c : ℕ}
    (hv : Valid key h) (hp : popCount key h = some (x, r, c)) :
    c ≤ 2 * ((contents h).length + 1).log2 := by
  cases h with
  | empty => simp [popCount] at hp
  | node k y l r' =>
    simp [popCount] at hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    obtain ⟨_, _, hl, hr, _⟩ := hv
    have hc := comparisons_le key l r' hl hr
    have hleft : (contents l).length + 1 ≤ (contents (.node k y l r')).length + 1 := by
      simp only [contents, List.length_cons, List.length_append]
      omega
    have hright : (contents r').length + 1 ≤ (contents (.node k y l r')).length + 1 := by
      simp only [contents, List.length_cons, List.length_append]
      omega
    have hl' := (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le (by omega)).trans hleft)
    have hr' := (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le (by omega)).trans hright)
    omega

end Engine.Priority.Leftist
