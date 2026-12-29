import BlockFlow.Approx.PackedCuts.Spec
import Engine.Library.GroupRuns.Correct

/-!
# Sparse restriction by inverse memberships

Read only the lists indexed by the current parent. A record carries
the original cut position, so equal cuts from distinct levels retain
their multiplicity. Packed vertex labels are needed only on the parent.
-/

namespace BlockFlow.Approx.PackedCuts

open BlockFlow.Gen.CutCoords Engine.Library

variable {n k u L : ℕ}

/-- Data accessed by the restriction routine. -/
structure Input (n k u : ℕ) where
  active : List (Fin n)
  pack : Fin n → Fin k
  members : Fin n → List (Fin u)

/-- Correctness of a shared inverse membership table. -/
structure Indexed (cuts : List (Finset (Fin n)))
    (members : Fin n → List (Fin cuts.length)) : Prop where
  nodup : ∀ v, (members v).Nodup
  mem : ∀ v i, i ∈ members v ↔ v ∈ cuts.get i

/-- Link supplied data to the abstract parent, local numbering and cuts. -/
structure Ready (cuts : List (Finset (Fin n))) (A : Finset (Fin n))
    (localA : Finset (Fin k)) (L : ℕ) (x : Input n k cuts.length) : Prop where
  list : x.active.Nodup
  set : x.active.toFinset = A
  inside : ∀ v, v ∈ A ↔ x.pack v ∈ localA
  injective : Set.InjOn x.pack ↑A
  covers : ∀ w ∈ localA, ∃ v ∈ A, x.pack v = w
  small : k ≤ A.card + 1
  index : Indexed cuts x.members
  overlap : Overlap cuts L
  cover : ∀ v, {v} ∈ cuts

def Input.entries (x : Input n k u) :=
  x.active.flatMap fun v => (x.members v).map fun i => (i, Fin.castAdd 3 (x.pack v))

variable {cuts : List (Finset (Fin n))} {A : Finset (Fin n)} {localA : Finset (Fin k)}
    {x : Input n k cuts.length}

-- Sketch: Count distinct positions by the overlap invariant.
theorem Indexed.length {members : Fin n → List (Fin cuts.length)}
    (hi : Indexed cuts members) (ho : Overlap cuts L) (v : Fin n) :
    (members v).length ≤ L := by
  have he : (members v).toFinset = Finset.univ.filter (fun i => v ∈ cuts.get i) := by
    ext i
    simp [hi.mem]
  rw [← List.toFinset_card_of_nodup (hi.nodup v), he]
  exact ho v

namespace Ready

variable (h : Ready cuts A localA L x)
include h

-- Sketch: Substitute the supplied list representation.
theorem active (v : Fin n) : v ∈ x.active ↔ v ∈ A := by
  rw [← h.set, List.mem_toFinset]

-- Sketch: Unpack a record then substitute the indexed membership.
theorem entry (i : Fin cuts.length) (w : Fin (k + 3)) :
    (i,w) ∈ x.entries ↔ w ∈ lift A x.pack (cuts.get i) := by
  simp only [Input.entries, List.mem_flatMap, List.mem_map, h.active, Prod.mk.injEq,
    lift, Finset.mem_map, Finset.mem_image, Finset.mem_inter, Fin.coe_castAddEmb]
  constructor
  · rintro ⟨v, hv, j, hj, rfl, rfl⟩
    exact ⟨_, ⟨v, ⟨(h.index.mem v j).mp hj, hv⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨v, ⟨hi, hv⟩, rfl⟩, rfl⟩
    exact ⟨v, hv, i, (h.index.mem v i).mpr hi, rfl, rfl⟩

-- Sketch: Distinct active vertices use disjoint packed labels.
theorem entries_nodup : x.entries.Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro v _
    exact (h.index.nodup v).map (fun _ _ he => (Prod.mk.inj he).1)
  · apply h.list.imp_of_mem
    intro v w hv hw hne p hp hq
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨j, _, he⟩ := List.mem_map.mp hq
    exact hne (h.injective ((h.active v).mp hv) ((h.active w).mp hw)
      (Fin.ext (congrArg (@Fin.val (k+3)) (Prod.mk.inj he).2.symm)))

-- Sketch: Pay at most L records for every listed vertex.
theorem entries_length : x.entries.length ≤ L * A.card := by
  rw [← h.set, List.toFinset_card_of_nodup h.list]
  unfold Input.entries
  generalize x.active = vs
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
      Nat.mul_succ]
    have hv := h.index.length h.overlap v
    omega

end Ready


end BlockFlow.Approx.PackedCuts
