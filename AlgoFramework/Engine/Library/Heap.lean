import Engine.Pool
import Engine.Library.HeapMerge

/-! An optional ordered pool based on persistent leftist heaps.
Each merge follows a logarithmically bounded spine and allocates one
node per saved frame. Both operations reuse the same frame stack. -/
namespace Engine.Heap

open Priority.Leftist
variable {A : Type} [Inhabited A]

/-- Allocate a singleton and retain the existing heap root for merge. -/
def pushInput (z : State A × A) : PairState A × List (Frame A) :=
  let one := allocate z.1.1.2 1 z.2 0 0
  (((one.1, z.1.1.1), one.2), z.1.2)

/-- Read the root once, preparing its children for merge while returning
the root's label as an independent frame. -/
def popInput (s : State A) : (PairState A × List (Frame A)) × A :=
  let row := read s.1.2 s.1.1
  ((((row.2.1, row.2.2), s.1.2), s.2), row.1.2)

/-- A pool with flat node storage and reusable frame storage. -/
def pool (key : A → Nat) : Pool A where
  State := Engine.Heap.State A
  empty := ((0, []), [])
  more s := s.1.1 ≠ 0
  push := (Kernel.act pushInput).thenDo (concreteMerge key).planWithFrames
  pop := (Kernel.act popInput).thenDo ((concreteMerge key).planWithFrames.first A)

/-- The represented heap is valid, its contents agree up to permutation,
and its frame stack is empty between calls. -/
def Bag (key : A → Nat) (s : State A) (xs : List A) : Prop :=
  ∃ h, Output s.1 h ∧ Valid key h ∧ List.Perm (contents h) xs ∧ s.2 = []

omit [Inhabited A] in
private theorem rank_capacity (key : A → Nat) {h : Priority.Leftist.Heap A} {n : Nat}
    (hv : Valid key h) (hn : (contents h).length ≤ n) : rank h ≤ n.log2 + 1 := by
  have bound := (rank_bound key h hv).trans (Nat.add_le_add_right hn 1)
  have cap : n + 1 < 2 ^ (n.log2 + 2) := by
    by_cases hz : n = 0
    · subst n
      decide
    · have hlog := (Nat.log2_lt hz).mp (Nat.lt_succ_self n.log2)
      have hp : 0 < 2 ^ (n.log2 + 1) := Nat.pow_pos (by decide)
      rw [show n.log2 + 2 = (n.log2 + 1) + 1 by omega, Nat.pow_succ]
      omega
  by_contra! hn
  have hp := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hn
  exact (Nat.not_lt_of_ge (Nat.le_trans hp bound)) cap

private theorem ready (key : A → Nat) {s : State A} {xs : List A} (hs : Bag key s xs) :
    (pool key).more s ↔ xs ≠ [] := by
  obtain ⟨h, hr, _, perm, _⟩ := hs
  change (¬ s.1.1 = 0) ↔ xs ≠ []
  rw [hr.2.empty_iff]
  cases h with
  | empty =>
    have he : xs = [] := List.length_eq_zero_iff.mp (by simpa [contents] using perm.length_eq.symm)
    simp [he]
  | node k x l r =>
    have hn : xs ≠ [] := by
      intro he
      have hl := perm.length_eq
      simp [he, contents] at hl
    simp [hn]

private theorem add (key : A → Nat) (s : State A) (xs : List A) (a : A) (n : Nat)
    (hs : Bag key s xs) (hn : xs.length ≤ n) :
    (pool key).push.Meets (s, a) (fun t => Bag key t (a :: xs)) (16 * (n.log2 + 1)) := by
  rcases s with ⟨⟨root, rows⟩, stack⟩
  obtain ⟨h, hout, valid, perm, hstack⟩ := hs
  change stack = [] at hstack
  subst stack
  let one : Priority.Leftist.Heap A := .node 1 a .empty .empty
  let new := allocate rows 1 a 0 0
  have hnew : Output new one :=
    allocate_ok hout.1 (Rep.empty rows) (Rep.empty rows)
  have hold : Rep new.2 root h := hout.2.extend [((1,a), 0, 0)]
  have input : Input ((new.1, root), new.2) (one, h) := ⟨hnew.1, hnew.2, hold⟩
  have hone : Valid key one := by simp [one, Valid, rank, contents]
  obtain ⟨t, j, hm, ⟨ht, hframes⟩, hj⟩ := merge_meets key input hone valid
  obtain ⟨hv, hp, _⟩ := merge_spec key one h hone valid
  have nextPerm : (contents (merge key one h).1).Perm (a :: xs) :=
    hp.trans (perm.cons a)
  refine ⟨t, 1 + j, ?_, ⟨_, ht, hv, nextPerm, hframes⟩, ?_⟩
  · exact ⟨(((new.1, root), new.2), []), 1, j, ⟨rfl, rfl⟩, hm, rfl⟩
  · have hsize : (contents h).length ≤ n := perm.length_eq ▸ hn
    have hcap := rank_capacity key valid hsize
    change j ≤ 4 * (1 + rank h) + 3 at hj
    omega

private theorem take (key : A → Nat) (s : State A) (xs : List A) (n : Nat)
    (hs : Bag key s xs) (hn : xs.length ≤ n) (nonempty : xs ≠ []) :
    (pool key).pop.Meets s (fun z => ∃ rest, xs.Perm (z.2 :: rest) ∧
      (∀ y ∈ rest, Pool.byKey key z.2 y) ∧ Bag key z.1 rest) (16 * (n.log2 + 1)) := by
  rcases s with ⟨⟨root, rows⟩, stack⟩
  obtain ⟨h, hout, valid, perm, hstack⟩ := hs
  change stack = [] at hstack
  subst stack
  cases h with
  | empty =>
    exact False.elim (nonempty (List.length_eq_zero_iff.mp
      (by simpa [contents] using perm.length_eq.symm)))
  | node k x l r =>
    obtain ⟨_, _, vl, vr, hmin⟩ := valid
    let row := read rows root
    have hread := read_node hout.1 hout.2
    have hlabel : row.1.2 = x := congrArg Prod.snd hread.1
    have input : Input ((row.2.1, row.2.2), rows) (l, r) := ⟨hout.1, hread.2.1, hread.2.2⟩
    obtain ⟨t, j, hm, ⟨ht, hframes⟩, hj⟩ := merge_meets key input vl vr
    obtain ⟨hv, hp, _⟩ := merge_spec key l r vl vr
    refine ⟨(t, row.1.2), 1 + j, ?_,
      ⟨contents (merge key l r).1, ?_, ?_, ⟨_, ht, hv, .refl _, hframes⟩⟩, ?_⟩
    · exact ⟨((((row.2.1, row.2.2), rows), []), row.1.2), 1, j,
        ⟨rfl, rfl⟩, ⟨hm, rfl⟩, rfl⟩
    · rw [hlabel]
      exact perm.symm.trans (hp.symm.cons x)
    · intro y hy
      change key row.1.2 ≤ key y
      rw [hlabel]
      exact hmin y (hp.mem_iff.mp hy)
    · have hlen := perm.length_eq
      simp only [contents, List.length_cons, List.length_append] at hlen
      have hl := rank_capacity key vl (n := n) (by omega)
      have hr := rank_capacity key vr (n := n) (by omega)
      omega

/-- Insertion and removal require at most a uniform multiple of the
logarithm of the population bound. Each descent performs one key
comparison and one stack push, and each unwind reconstructs one node. -/
theorem supports (key : A → Nat) : (pool key).Supports (Pool.byKey key) Nat.log2 := by
  refine ⟨16, ⟨{
    rep := Bag key
    seed := ?_
    ready := fun _ _ h => ready key h
    add := add key
    take := take key }⟩⟩
  exact ⟨.empty, ⟨BinaryStore.WellFormed.empty, Rep.empty []⟩, trivial, .refl _, rfl⟩

end Engine.Heap
