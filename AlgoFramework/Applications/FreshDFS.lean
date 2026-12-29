import Mathlib
import Engine.Chain
import Engine.Completion

namespace FreshDFS

open Engine.Chain (Rooted)

variable {V : Type*} [DecidableEq V]

structure State (V : Type*) where
  seen : Finset V
  stack : List V
  parent : V → Option V
  path : V → List V

def initial (s : V) : State V :=
  ⟨{s}, [s], fun _ => none, fun _ => [s]⟩

/-- Discovery pushes a new vertex and chooses the top as its parent.
The path field records the stack at discovery. -/
def State.push (st : State V) (v w : V) : State V :=
  ⟨insert w st.seen, w :: st.stack,
    fun x => if x = w then some v else st.parent x,
    fun x => if x = w then w :: st.stack else st.path x⟩

def State.pop (st : State V) (tail : List V) : State V :=
  { st with stack := tail }

/-- A DFS push can be made only to an undiscovered neighbor of the top.
A pop can be made only once all neighbors of the top are discovered.
The choice among eligible neighbors is arbitrary. -/
inductive Step (adj : V → V → Prop) : State V → State V → Prop
  | push {st : State V} {v w : V} {tail : List V}
      (top : st.stack = v :: tail) (he : adj v w) (fresh : w ∉ st.seen) :
      Step adj st (st.push v w)
  | pop {st : State V} {v : V} {tail : List V}
      (top : st.stack = v :: tail) (done : ∀ w, adj v w → w ∈ st.seen) :
      Step adj st (st.pop tail)

def dynamics (adj : V → V → Prop) : Engine.Dynamics (State V) Unit where
  step := Step adj
  returns st _ := st.stack = []

/-- The finished vertices have no undiscovered neighbors.
Among discovered vertices, every edge joins comparable tree paths. -/
structure Valid (adj : V → V → Prop) (s : V) (st : State V) : Prop where
  root_seen : s ∈ st.seen
  root_parent : st.parent s = none
  paths : ∀ {v}, v ∈ st.seen → Rooted st.parent (· ∈ st.seen) adj s v (st.path v)
  active : ∀ {v tail}, st.stack = v :: tail →
    Rooted st.parent (· ∈ st.seen) adj s v st.stack
  finished : ∀ {v w}, v ∈ st.seen → v ∉ st.stack → adj v w → w ∈ st.seen
  comparable : ∀ {v w}, v ∈ st.seen → w ∈ st.seen → adj v w →
    st.path v <:+ st.path w ∨ st.path w <:+ st.path v

omit [DecidableEq V] in
/-- Every active frame's path is the corresponding suffix of the stack. -/
theorem active_ancestor {adj : V → V → Prop} {s : V} {st : State V}
    (h : Valid adj s st) {v : V} (hv : v ∈ st.stack) : st.path v <:+ st.stack := by
  cases htop : st.stack with
  | nil => simp [htop] at hv
  | cons x xs =>
    obtain ⟨q, hq, hp⟩ := (h.active htop).suffix_of_mem hv
    rw [(h.paths hp.mem_start).chain.unique hp.chain]
    simpa [htop] using hq

omit [DecidableEq V] in
theorem initial_valid (adj : V → V → Prop) (s : V) :
    Valid adj s (initial s) := by
  constructor
  · simp [initial]
  · rfl
  · intro v hv
    have e : v = s := by simpa [initial] using hv
    subst v
    exact .singleton (by simp [initial]) rfl
  · intro v tail ht
    have he : s = v ∧ [] = tail := List.cons.inj ht
    rcases he with ⟨rfl, rfl⟩
    exact .singleton (by simp [initial]) rfl
  · intro v w hv hn _
    exact (hn (by simpa [initial] using hv)).elim
  · intro v w hv hw he
    exact Or.inl List.suffix_rfl

theorem valid_push {adj : V → V → Prop} (symm : Std.Symm adj)
    {s : V} {st : State V} (h : Valid adj s st)
    {v w : V} {tail : List V} (htop : st.stack = v :: tail)
    (he : adj v w) (hw : w ∉ st.seen) : Valid adj s (st.push v w) := by
  have oldNe {x : V} (hx : x ∈ st.seen) : x ≠ w := fun e => hw (e ▸ hx)
  have oldSeen {x : V} (hx : x ∈ st.seen) : x ∈ (st.push v w).seen :=
    Finset.mem_insert_of_mem hx
  have oldParent {x : V} (hx : x ∈ st.seen) :
      (st.push v w).parent x = st.parent x := by
    simp [State.push, oldNe hx]
  have oldPath {x : V} (hx : x ∈ st.seen) :
      (st.push v w).path x = st.path x := by
    simp [State.push, oldNe hx]
  have newSeen : w ∈ (st.push v w).seen := Finset.mem_insert_self _ _
  have newPath : (st.push v w).path w = w :: st.stack := by simp [State.push]
  have newParent : (st.push v w).parent w = some v := by simp [State.push]
  have keep {x : V} {p : List V}
      (hp : Rooted st.parent (· ∈ st.seen) adj s x p) :
      Rooted (st.push v w).parent (· ∈ (st.push v w).seen) adj s x p :=
    hp.frame (fun _ hx => oldSeen (hp.mem_domain _ hx))
      (fun _ hx => oldParent (hp.mem_domain _ hx))
  have newRooted := (keep (h.active htop)).prepend newSeen newParent he
  have onStack {x : V} (hx : x ∈ st.seen) (hxw : adj x w) :
      st.path x <:+ w :: st.stack := by
    have hm : x ∈ st.stack := by
      by_contra hn
      exact hw (h.finished hx hn hxw)
    exact (active_ancestor h hm).trans (List.suffix_cons _ _)
  constructor
  · exact oldSeen h.root_seen
  · exact (oldParent h.root_seen).trans h.root_parent
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [newPath]
      exact newRooted
    · rw [oldPath hx]
      exact keep (h.paths hx)
  · intro x xs htop'
    rcases List.cons.inj htop' with ⟨rfl, rfl⟩
    exact newRooted
  · intro x y hx hn hedge
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (hn (by simp [State.push])).elim
    · have hnot : x ∉ st.stack := by
        intro hm
        exact hn (by simp [State.push, hm])
      exact oldSeen (h.finished hx hnot hedge)
  · intro x y hx hy hedge
    rcases Finset.mem_insert.mp hx with ex | hxold
    · subst x
      rcases Finset.mem_insert.mp hy with ey | hyold
      · subst y
        exact Or.inl List.suffix_rfl
      · rw [newPath, oldPath hyold]
        exact Or.inr (onStack hyold (symm.symm _ _ hedge))
    · rcases Finset.mem_insert.mp hy with ey | hyold
      · subst y
        rw [oldPath hxold, newPath]
        exact Or.inl (onStack hxold hedge)
      · rw [oldPath hxold, oldPath hyold]
        exact h.comparable hxold hyold hedge

omit [DecidableEq V] in
theorem valid_pop {adj : V → V → Prop} {s : V} {st : State V}
    (h : Valid adj s st) {v : V} {tail : List V} (htop : st.stack = v :: tail)
    (hdone : ∀ w, adj v w → w ∈ st.seen) : Valid adj s (st.pop tail) := by
  classical
  refine ⟨h.root_seen, h.root_parent, h.paths, ?_, ?_, h.comparable⟩
  · intro x xs ht
    change tail = x :: xs at ht
    have hp := h.active htop
    rw [htop, ht] at hp
    simpa [State.pop, ht] using hp.tail
  · intro x y hx hn he
    by_cases e : x = v
    · subst x
      exact hdone y he
    · apply h.finished hx _ he
      intro hm
      rw [htop] at hm
      rcases List.mem_cons.mp hm with hm | hm
      · exact e hm
      · exact hn hm

theorem valid_step {adj : V → V → Prop} (symm : Std.Symm adj)
    {s : V} {a b : State V} (h : Valid adj s a) (hs : Step adj a b) :
    Valid adj s b := by
  cases hs with
  | push top he fresh => exact valid_push symm h top he fresh
  | pop top done => exact valid_pop h top done

theorem valid_runs {adj : V → V → Prop} (symm : Std.Symm adj)
    {s : V} {a b : State V} {k : ℕ} (h : Valid adj s a) (hr : (dynamics adj).Steps a b k) :
    Valid adj s b := by
  induction hr with
  | nil => exact h
  | cons hs _ ih => exact ih (valid_step symm h hs)

/-- If the stack is nonempty there is always a legal next operation. -/
theorem progress (adj : V → V → Prop) (st : State V) (h : st.stack ≠ []) :
    ∃ out, Step adj st out := by
  classical
  cases hs : st.stack with
  | nil => exact (h hs).elim
  | cons v tail =>
      by_cases hf : ∃ w, adj v w ∧ w ∉ st.seen
      · obtain ⟨w, he, hw⟩ := hf
        exact ⟨st.push v w, .push hs he hw⟩
      · have hd : ∀ w, adj v w → w ∈ st.seen := by
          intro w he
          by_contra hn
          exact hf ⟨w, he, hn⟩
        exact ⟨st.pop tail, .pop hs hd⟩

section Finite

variable [Fintype V]

/-- One credit to pop each active frame and two credits to discover
and later pop each undiscovered vertex. -/
def potential (st : State V) : ℕ :=
  2 * (Fintype.card V - st.seen.card) + st.stack.length

theorem step_potential {adj : V → V → Prop} {a b : State V}
    (h : Step adj a b) : potential b + 1 = potential a := by
  cases h with
  | @push v w tail top he fresh =>
      have hc := Finset.card_lt_univ_of_notMem fresh
      simp only [potential, State.push, Finset.card_insert_of_notMem fresh, List.length_cons]
      omega
  | @pop v tail top done =>
      simp [potential, State.pop, top, Nat.add_assoc]

/-- The charge of any finite execution prefix is exactly the spent potential. -/
theorem runs_potential {adj : V → V → Prop} {a b : State V} {k : ℕ}
    (h : (dynamics adj).Steps a b k) : potential b + k = potential a := by
  simpa only [Nat.add_comm] using h.telescope_eq potential
    (fun a b move => by simpa only [Nat.add_comm] using step_potential move)

/-- Every branch of the nondeterministic traversal can be completed
with no more operations than its remaining potential. -/
theorem exists_complete (adj : V → V → Prop) (st : State V) :
    ∃ out k, (dynamics adj).Steps st out k ∧ out.stack = [] ∧ k ≤ potential st := by
  have p : (dynamics adj).Steps st st 0 := .nil _
  obtain ⟨out, k, _, path, done, bound⟩ := p.complete (cap := potential st)
    (fun _ _ path => by have := runs_potential path; omega)
    (fun u _ _ => by
      by_cases hs : u.stack = []
      · exact Or.inl ⟨(), hs⟩
      · exact Or.inr (progress adj u hs))
  exact ⟨out, k, path, done, by simpa using bound⟩

end Finite

structure Traversal (adj : V → V → Prop) (s : V) where
  final : State V
  steps : ℕ
  trace : (dynamics adj).Steps (initial s) final steps
  stopped : final.stack = []

/-- Execute the stack traversal to exhaustion, choosing any legal
unvisited neighbor when there is one. The trace is part of the result. -/
noncomputable def dfs [Fintype V] (adj : V → V → Prop) (s : V) : Traversal adj s :=
  let h := exists_complete adj (initial s)
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2.1⟩

namespace Traversal

variable {adj : V → V → Prop} {s : V} (t : Traversal adj s)

theorem valid (symm : Std.Symm adj) : Valid adj s t.final :=
  valid_runs symm (initial_valid adj s) t.trace

theorem closed (symm : Std.Symm adj) {v w : V}
    (hv : v ∈ t.final.seen) (he : adj v w) : w ∈ t.final.seen := by
  exact (t.valid symm).finished hv (by simp [t.stopped]) he

/-- The discovered set is precisely the reachable component. -/
theorem component (symm : Std.Symm adj) (v : V) :
    v ∈ t.final.seen ↔ Relation.ReflTransGen adj s v := by
  constructor
  · intro hv
    exact ((t.valid symm).paths hv).reachable
  · intro hr
    induction hr with
    | refl => exact (t.valid symm).root_seen
    | tail hr he ih => exact t.closed symm ih he

/-- Parent paths rooted at the source are simple and unique. -/
theorem tree_paths (symm : Std.Symm adj) (v : V) (hv : v ∈ t.final.seen) :
    ∃! p, Rooted t.final.parent (· ∈ t.final.seen) adj s v p ∧ p.Nodup := by
  have hp := (t.valid symm).paths hv
  exact ⟨t.final.path v, ⟨hp, hp.chain.nodup⟩, fun p h => h.1.chain.unique hp.chain⟩

theorem root_parent (symm : Std.Symm adj) : t.final.parent s = none :=
  (t.valid symm).root_parent

/-- The Trémaux property: every graph edge of the reached component
has an ancestor and descendant as endpoints. -/
theorem tremaux (symm : Std.Symm adj) {v w : V} (hv : v ∈ t.final.seen)
    (he : adj v w) : t.final.path v <:+ t.final.path w ∨ t.final.path w <:+ t.final.path v :=
  (t.valid symm).comparable hv (t.closed symm hv he) he

/-- Counting the initial root push, the number of pushes and pops is
exactly twice the number of vertices in the reached component. -/
theorem charge_exact [Finite V] : t.steps + 1 = 2 * t.final.seen.card := by
  letI := Fintype.ofFinite V
  have h := runs_potential t.trace
  have hcap := t.final.seen.card_le_univ
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
  simp [potential, initial, t.stopped] at h
  omega

theorem charge_bound [Fintype V] : t.steps + 1 ≤ 2 * Fintype.card V := by
  rw [t.charge_exact]
  have hcap := t.final.seen.card_le_univ
  omega

end Traversal

/-- The complete, finite DFS from a source in an undirected graph
discovers its component and supplies a rooted Trémaux tree of
chosen parent paths. The bound counts pushes and pops. -/
theorem dfs_tremaux [Fintype V] (adj : V → V → Prop) (symm : Std.Symm adj) (s : V) :
    let t := dfs adj s
    (∀ v, v ∈ t.final.seen ↔ Relation.ReflTransGen adj s v) ∧
    (∀ v w, v ∈ t.final.seen → adj v w → w ∈ t.final.seen) ∧
    t.final.parent s = none ∧
    (∀ v, v ∈ t.final.seen →
      ∃! p, Rooted t.final.parent (· ∈ t.final.seen) adj s v p ∧ p.Nodup) ∧
    (∀ v w, v ∈ t.final.seen → adj v w →
      t.final.path v <:+ t.final.path w ∨ t.final.path w <:+ t.final.path v) ∧
    t.steps + 1 ≤ 2 * Fintype.card V := by
  dsimp only
  let t := dfs adj s
  exact ⟨t.component symm, fun _ _ hv he => t.closed symm hv he,
    t.root_parent symm, t.tree_paths symm, fun _ _ hv he => t.tremaux symm hv he,
    t.charge_bound⟩

end FreshDFS
