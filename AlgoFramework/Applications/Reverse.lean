import Engine.OfflineCompiler
import Engine.Visit

namespace Applications.Reverse

open Engine.Access

/-- Slot 1 holds the head of the reversed prefix. -/
def step : Request := fun _ i _ => do
  let next ← read i
  let prev ← read 1
  write i prev
  write 1 i
  pure next

derive_machine fast for Offline.spec step

theorem preserves_outside (S : Set ℕ) (n x fuel i j : ℕ) (a : Array ℕ)
    (hslot : (1 : ℕ) ∉ S) (hj : j ∉ S) (hj1 : j ≠ 1)
    (hi : i ∈ S ∨ i = 0)
    (hlinks : ∀ k ∈ S, cell a k ∈ S ∨ cell a k = 0)
    (hprev : cell a 1 ∈ S ∨ cell a 1 = 0) :
    cell ((walk step n x fuel i).run a).2 j = cell a j := by
  let allowed := fun k : ℕ => k ∈ S ∨ k = 0
  let invariant := fun cur (b : Array ℕ) =>
    allowed cur ∧ (∀ k ∈ S, allowed (cell b k)) ∧
    allowed (cell b 1) ∧ cell b j = cell a j
  have visit : ∀ cur b, cur ≠ 0 → invariant cur b →
      let r := (step n cur x).run b
      invariant r.1 r.2 := by
    intro cur b hcur h
    obtain ⟨hc, hl, hp, hout⟩ := h
    have hcS : cur ∈ S := hc.resolve_right hcur
    have hc1 : cur ≠ 1 := fun e => hslot (e ▸ hcS)
    have hjc : j ≠ cur := fun e => hj (e.symm ▸ hcS)
    change allowed _ ∧ (∀ k ∈ S, allowed (cell _ k)) ∧
      allowed (cell _ 1) ∧ cell _ j = cell a j
    walk_step [step]
    refine ⟨hl cur hcS, ?_, ?_, ?_⟩
    · intro k hk
      have hk1 : k ≠ 1 := fun e => hslot (e ▸ hk)
      simp only [hk1, and_false, if_false]
      split
      · exact hp
      · exact hl k hk
    · simp only [Ne.symm hc1, and_false, if_false]
      split
      · exact hc
      · exact hp
    · simp [hj1, hjc, hout]
  exact (walk_preserves invariant visit fuel i a ⟨hi, hlinks, hprev, rfl⟩).2.2.2

/-- Each node stores the address of the next node, and the last stores zero. -/
def Links (a : Array ℕ) : List ℕ → Prop
  | [] => True
  | k :: ks => cell a k = ks.headD 0 ∧ Links a ks

structure WellFormed (a : Array ℕ) (cursor : ℕ) (nodes : List ℕ) : Prop where
  slot : 1 < a.size
  cursor_eq : cursor = nodes.headD 0
  predecessor : cell a 1 = 0
  distinct : nodes.Nodup
  addresses : ∀ k ∈ nodes, 2 ≤ k ∧ k < a.size
  links : Links a nodes

private theorem links_congr {a b : Array ℕ} {nodes : List ℕ}
    (h : ∀ k ∈ nodes, cell b k = cell a k) (links : Links a nodes) :
    Links b nodes := by
  induction nodes with
  | nil => trivial
  | cons k ks ih =>
    exact ⟨(h k (by simp)).trans links.1,
      ih (fun j hj => h j (by simp [hj])) links.2⟩

private theorem walk_reverse (n x : ℕ) (todo done : List ℕ) (fuel : ℕ) (a : Array ℕ)
    (enough : todo.length ≤ fuel) (slot : 1 < a.size)
    (pred : cell a 1 = done.headD 0) (distinct : (todo ++ done).Nodup)
    (addresses : ∀ k ∈ todo ++ done, 2 ≤ k ∧ k < a.size)
    (todoLinks : Links a todo) (doneLinks : Links a done) :
    let out := (walk step n x fuel (todo.headD 0)).run a
    out.1 = 0 ∧ cell out.2 1 = (todo.reverse ++ done).headD 0 ∧
      Links out.2 (todo.reverse ++ done) := by
  induction todo generalizing done fuel a with
  | nil => simpa [walk_run_zero_cursor] using And.intro (rfl : (0 : ℕ) = 0) (And.intro pred doneLinks)
  | cons i todo ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      have hi := addresses i (by simp)
      have hi0 : i ≠ 0 := by omega
      have hi1 : i ≠ 1 := by omega
      have fresh := (List.nodup_cons.mp distinct).1
      let b := (a.setIfInBounds i (cell a 1)).setIfInBounds 1 i
      have same (k : ℕ) (hk : k ∈ todo ++ done) : cell b k = cell a k := by
        have hk1 : k ≠ 1 := by
          have := addresses k (by simp [hk])
          omega
        have hki : k ≠ i := by
          rintro rfl
          exact fresh hk
        simp [b, cell_write, hk1, hki]
      have newPred : cell b 1 = (i :: done).headD 0 := by
        simp [b, cell_write, slot]
      have newDone : Links b (i :: done) := by
        refine ⟨?_, links_congr (fun k hk => same k (List.mem_append_right _ hk)) doneLinks⟩
        simp [b, cell_write, hi.2, hi1, pred]
      have perm : List.Perm ((i :: todo) ++ done) (todo ++ i :: done) := (List.perm_middle (a := i) (l₁ := todo) (l₂ := done)).symm
      have result := ih (i :: done) fuel b (by simpa using enough)
        (by simpa [b] using slot) newPred (perm.nodup_iff.mp distinct)
        (fun k hk => by simpa [b] using addresses k (perm.mem_iff.mpr hk))
        (links_congr (fun k hk => same k (List.mem_append_left _ hk)) todoLinks.2) newDone
      have next := todoLinks.1
      change cell a i = todo.headD 0 at next
      simp only [List.headD_cons]
      walk_step [step, hi0, next]
      simpa [b, List.reverse_cons, List.append_assoc] using result

theorem reverses (n x fuel cursor : ℕ) (a : Array ℕ) (nodes : List ℕ)
    (valid : WellFormed a cursor nodes) (enough : nodes.length ≤ fuel) :
    let out := (walk step n x fuel cursor).run a
    out.1 = 0 ∧ cell out.2 1 = nodes.reverse.headD 0 ∧ Links out.2 nodes.reverse := by
  rw [valid.cursor_eq]
  simpa using walk_reverse n x nodes [] fuel a enough valid.slot valid.predecessor
    (by simpa using valid.distinct) (by simpa using valid.addresses) valid.links trivial

/-- Read a link from a list of node addresses. -/
def listLink (k : ℕ) : List ℕ → Option ℕ
  | [] => none
  | i :: tail => if k = i then some (tail.headD 0) else listLink k tail

private theorem links_read {a : Array ℕ} {nodes : List ℕ} (h : Links a nodes) (k : ℕ) :
    listLink k nodes = if k ∈ nodes then some (cell a k) else none := by
  induction nodes with
  | nil => simp [listLink]
  | cons i tail ih =>
    by_cases hk : k = i
    · subst k
      simp [listLink, h.1]
    · simp [listLink, hk, ih h.2]

private theorem head_mem_or_zero (nodes : List ℕ) :
    nodes.headD 0 ∈ nodes ∨ nodes.headD 0 = 0 := by
  cases nodes <;> simp

private theorem links_closed {a : Array ℕ} {nodes : List ℕ} (h : Links a nodes)
    (k : ℕ) (hk : k ∈ nodes) : cell a k ∈ nodes ∨ cell a k = 0 := by
  induction nodes with
  | nil => simp at hk
  | cons i tail ih =>
    rcases List.mem_cons.mp hk with rfl | ht
    · rw [h.1]
      exact (head_mem_or_zero tail).imp (List.mem_cons_of_mem _) id
    · exact (ih h.2 ht).imp (List.mem_cons_of_mem _) id

private theorem length_le_capacity {d : Offline.Image} {nodes : List ℕ}
    (valid : WellFormed d.initial d.cursor nodes) : nodes.length ≤ d.capacity := by
  have size := d.initial_size
  have subset : nodes.toFinset ⊆ Finset.range d.capacity := by
    intro k hk
    exact Finset.mem_range.mpr (size ▸ (valid.addresses k (List.mem_toFinset.mp hk)).2)
  simpa [List.toFinset_card_of_nodup valid.distinct] using Finset.card_le_card subset

/-- Read the abstract reversed chain, retaining original values at unrelated addresses. -/
def reversedCell (a : Array ℕ) (nodes : List ℕ) (k : ℕ) : ℕ :=
  if k = 1 then nodes.reverse.headD 0 else (listLink k nodes.reverse).getD (cell a k)

def Reversal (d : Offline.Image) (ys : List ℕ) : Prop :=
  ∀ nodes, WellFormed d.initial d.cursor nodes →
    ys = d.output.map (reversedCell d.initial nodes)

theorem reversal_refines : MachineKit.Refines (Offline.spec step) (Offline.task Reversal) := by
  apply Offline.verify
  intro d nodes valid
  have result := reverses d.capacity 0 d.capacity d.cursor d.initial nodes valid (length_le_capacity valid)
  change d.output.map (cell ((walk step d.capacity 0 d.capacity d.cursor).run d.initial).2) = _
  apply List.map_congr_left
  intro k _
  rw [reversedCell, links_read result.2.2]
  by_cases h1 : k = 1
  · subst k
    simpa using result.2.1
  · by_cases hk : k ∈ nodes
    · simp [h1, hk]
    · simp only [h1, if_false, List.mem_reverse, hk, Option.getD_none]
      apply preserves_outside {j | j ∈ nodes} _ _ _ _ _
      · exact fun h => (by have := (valid.addresses 1 h).1; omega)
      · exact hk
      · exact h1
      · rw [valid.cursor_eq]
        exact head_mem_or_zero nodes
      · exact links_closed valid.links
      · exact Or.inr valid.predecessor

derive_machine reversed from reversal_refines

private def threeNodes : Offline.Image where
  capacity := 5
  entries := [(2, 3), (3, 4)]
  cursor := 2
  output := [1, 2, 3, 4]
  present := by decide
  readable := by decide

example : threeNodes.result step = [4, 0, 2, 3] := by decide

end Applications.Reverse
