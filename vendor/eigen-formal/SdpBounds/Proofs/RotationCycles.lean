import SdpBounds.Proofs.RibbonBlueprint
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Explicit cyclic lists of the darts at each vertex

The rotation system stores cyclic order as a permutation-orbit condition.
For the polygonal realization one needs an actual finite list in that order.
This file constructs that list, including the important one-dart case (for
which Mathlib's `Perm.toList` is empty because the dart is a fixed point).
-/

namespace SdpBounds
namespace RotationCycles

open Multigraph

variable {G : Multigraph}

/-- The finite set of darts incident with `v`. -/
def dartsAt (G : Multigraph) (v : G.Vertex) : Finset G.Dart :=
  Finset.univ.filter fun d => G.dartVertex d = v

@[simp] theorem mem_dartsAt (v : G.Vertex) (d : G.Dart) :
    d ∈ dartsAt G v ↔ G.dartVertex d = v := by
  simp [dartsAt]

/-- The rotation preserves the incident vertex under every natural power. -/
theorem dartVertex_rotation_pow
    (R : G.RotationSystem) (n : ℕ) (d : G.Dart) :
    G.dartVertex ((R.rotation ^ n) d) = G.dartVertex d := by
  induction n generalizing d with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, Equiv.Perm.mul_apply, ih]
      exact R.rotation_vertex d

/-- Darts in the same rotation orbit are incident with the same vertex. -/
theorem dartVertex_eq_of_sameCycle
    (R : G.RotationSystem) {d₁ d₂ : G.Dart}
    (h : R.rotation.SameCycle d₁ d₂) :
    G.dartVertex d₁ = G.dartVertex d₂ := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  rw [← hn]
  exact (dartVertex_rotation_pow R n d₁).symm

/-- The cyclic list based at one incident dart, with fixed points represented
by a singleton rather than by `Perm.toList`'s empty list. -/
noncomputable def cycleListFrom
    (R : G.RotationSystem) (b : G.Dart) : List G.Dart :=
  if R.rotation b = b then [b] else R.rotation.toList b

/-- A concrete cyclic list of all darts at `v`.

If there are no darts the list is empty.  If the unique orbit point is fixed
we use the singleton list explicitly.  Otherwise `Perm.toList` enumerates
successive applications of the rotation. -/
noncomputable def cyclicDarts
    (R : G.RotationSystem) (v : G.Vertex) : List G.Dart :=
  if h : (dartsAt G v).Nonempty then
    cycleListFrom R h.choose
  else []

theorem cyclicDarts_nodup
    (R : G.RotationSystem) (v : G.Vertex) :
    (cyclicDarts R v).Nodup := by
  classical
  unfold cyclicDarts
  by_cases hne : (dartsAt G v).Nonempty
  · rw [dif_pos hne]
    unfold cycleListFrom
    by_cases hfix : R.rotation hne.choose = hne.choose
    · rw [if_pos hfix]
      simp
    · rw [if_neg hfix]
      exact Equiv.Perm.nodup_toList _ _
  · rw [dif_neg hne]
    simp

/-- Membership in the concrete cyclic list is exactly incidence at `v`. -/
theorem mem_cyclicDarts_iff
    (R : G.RotationSystem) (v : G.Vertex) (d : G.Dart) :
    d ∈ cyclicDarts R v ↔ G.dartVertex d = v := by
  classical
  unfold cyclicDarts
  by_cases hne : (dartsAt G v).Nonempty
  · let b : G.Dart := hne.choose
    have hbmem : b ∈ dartsAt G v := hne.choose_spec
    have hb : G.dartVertex b = v := (mem_dartsAt v b).mp hbmem
    rw [dif_pos hne]
    change d ∈ cycleListFrom R b ↔ G.dartVertex d = v
    unfold cycleListFrom
    by_cases hfix : R.rotation b = b
    · rw [if_pos hfix]
      simp only [List.mem_singleton]
      constructor
      · rintro rfl
        exact hb
      · intro hd
        have horbit : R.rotation.SameCycle b d :=
          R.rotation_cyclic b d (hb.trans hd.symm)
        exact (horbit.eq_of_left hfix).symm
    · have hbsupp : b ∈ R.rotation.support :=
        Equiv.Perm.mem_support.mpr hfix
      rw [if_neg hfix]
      rw [Equiv.Perm.mem_toList_iff]
      constructor
      · rintro ⟨hsame, _⟩
        exact (dartVertex_eq_of_sameCycle R hsame).symm.trans hb
      · intro hd
        refine ⟨?_, hbsupp⟩
        exact R.rotation_cyclic b d (hb.trans hd.symm)
  · rw [dif_neg hne]
    simp only [List.not_mem_nil, false_iff]
    intro hd
    apply hne
    exact ⟨d, (mem_dartsAt v d).mpr hd⟩

/-- The successor in the concrete list is exactly application of the
rotation permutation, including the singleton fixed-point case. -/
theorem next_cyclicDarts_eq_rotation
    (R : G.RotationSystem) (v : G.Vertex)
    (d : G.Dart) (hd : d ∈ cyclicDarts R v) :
    (cyclicDarts R v).next d hd = R.rotation d := by
  classical
  by_cases hne : (dartsAt G v).Nonempty
  · let b : G.Dart := hne.choose
    simp only [cyclicDarts, dif_pos hne] at hd ⊢
    change d ∈ cycleListFrom R b at hd
    change (cycleListFrom R b).next d hd = R.rotation d
    unfold cycleListFrom at hd ⊢
    by_cases hfix : R.rotation b = b
    · simp only [if_pos hfix] at hd ⊢
      simp only [List.mem_singleton] at hd
      subst d
      simpa [hfix]
    · simp only [if_neg hfix] at hd ⊢
      exact Equiv.Perm.next_toList_eq_apply _ _ _ hd
  · simp [cyclicDarts, hne] at hd

private theorem idxOf_eq_decidableIdxOf
    {α : Type*} [DecidableEq α] [BEq α] [LawfulBEq α]
    (a : α) (l : List α) :
    List.idxOf a l =
      @List.idxOf α instBEqOfDecidableEq a l := by
  unfold List.idxOf
  congr 1
  funext x
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]

/-- In the concrete cyclic list, applying the rotation increments the
`idxOf` coordinate modulo the list length. -/
theorem idxOf_rotation_eq_mod
    (R : G.RotationSystem) (v : G.Vertex)
    (d : G.Dart) (hd : d ∈ cyclicDarts R v) :
    (cyclicDarts R v).idxOf (R.rotation d) =
      ((cyclicDarts R v).idxOf d + 1) %
        (cyclicDarts R v).length := by
  classical
  have hrotationIndex :
      (cyclicDarts R v).idxOf (R.rotation d) =
        @List.idxOf G.Dart instBEqOfDecidableEq
          (R.rotation d) (cyclicDarts R v) :=
    idxOf_eq_decidableIdxOf _ _
  have hdIndex :
      (cyclicDarts R v).idxOf d =
        @List.idxOf G.Dart instBEqOfDecidableEq d
          (cyclicDarts R v) :=
    idxOf_eq_decidableIdxOf _ _
  rw [hrotationIndex, hdIndex]
  have hlen : 0 < (cyclicDarts R v).length :=
    List.length_pos_of_mem hd
  have hmod :
      (@List.idxOf G.Dart instBEqOfDecidableEq d
          (cyclicDarts R v) + 1) %
          (cyclicDarts R v).length <
        (cyclicDarts R v).length :=
    Nat.mod_lt _ hlen
  calc
    @List.idxOf G.Dart instBEqOfDecidableEq
        (R.rotation d) (cyclicDarts R v) =
        @List.idxOf G.Dart instBEqOfDecidableEq
          ((cyclicDarts R v).next d hd)
          (cyclicDarts R v) := by
      rw [next_cyclicDarts_eq_rotation R v d hd]
    _ = @List.idxOf G.Dart instBEqOfDecidableEq
        (cyclicDarts R v)[
          (@List.idxOf G.Dart instBEqOfDecidableEq d
              (cyclicDarts R v) + 1) %
            (cyclicDarts R v).length]
          (cyclicDarts R v) :=
      congrArg
        (@List.idxOf G.Dart instBEqOfDecidableEq ·
          (cyclicDarts R v))
        (List.next_eq_getElem hd)
    _ = (@List.idxOf G.Dart instBEqOfDecidableEq d
          (cyclicDarts R v) + 1) %
        (cyclicDarts R v).length := by
      letI : BEq G.Dart := instBEqOfDecidableEq
      exact (cyclicDarts_nodup R v).idxOf_getElem _ hmod

/-- A rotation successor is either the next linear-list entry or the
wrap from the last entry to index zero. -/
theorem rotation_index_cases
    (R : G.RotationSystem) (v : G.Vertex)
    (d : G.Dart) (hd : d ∈ cyclicDarts R v) :
    ((cyclicDarts R v).idxOf (R.rotation d) =
        (cyclicDarts R v).idxOf d + 1 ∧
      (cyclicDarts R v).idxOf d + 1 <
        (cyclicDarts R v).length) ∨
    ((cyclicDarts R v).idxOf (R.rotation d) = 0 ∧
      (cyclicDarts R v).idxOf d + 1 =
        (cyclicDarts R v).length) := by
  have hdlt :=
    List.idxOf_lt_length_of_mem hd
  have hle :
      (cyclicDarts R v).idxOf d + 1 ≤
        (cyclicDarts R v).length := by
    omega
  rw [idxOf_rotation_eq_mod R v d hd]
  rcases lt_or_eq_of_le hle with hlt | heq
  · left
    exact ⟨Nat.mod_eq_of_lt hlt, hlt⟩
  · right
    rw [heq, Nat.mod_self]
    exact ⟨rfl, rfl⟩

/-- A rotation predecessor is either the preceding linear-list entry or
the wrap from index zero to the last entry. -/
theorem inverseRotation_index_cases
    (R : G.RotationSystem) (v : G.Vertex)
    (d : G.Dart) (hd : d ∈ cyclicDarts R v) :
    ((cyclicDarts R v).idxOf d =
        (cyclicDarts R v).idxOf (R.rotation.symm d) + 1 ∧
      (cyclicDarts R v).idxOf (R.rotation.symm d) + 1 <
        (cyclicDarts R v).length) ∨
    ((cyclicDarts R v).idxOf d = 0 ∧
      (cyclicDarts R v).idxOf (R.rotation.symm d) + 1 =
        (cyclicDarts R v).length) := by
  have hpredVertex :
      G.dartVertex (R.rotation.symm d) = v := by
    have h :=
      R.rotation_vertex (R.rotation.symm d)
    rw [R.rotation.apply_symm_apply] at h
    exact h.symm.trans
      ((mem_cyclicDarts_iff R v d).mp hd)
  have hpred :
      R.rotation.symm d ∈ cyclicDarts R v :=
    (mem_cyclicDarts_iff R v _).mpr hpredVertex
  have hcases :=
    rotation_index_cases R v (R.rotation.symm d) hpred
  simpa using hcases

/-- No entry of the concrete cyclic list has an index strictly between a
dart and its rotation successor. -/
theorem no_index_strictly_between_rotation
    (R : G.RotationSystem) (v : G.Vertex)
    (d k : G.Dart) (hd : d ∈ cyclicDarts R v) :
    ¬((cyclicDarts R v).idxOf d <
        (cyclicDarts R v).idxOf k ∧
      (cyclicDarts R v).idxOf k <
        (cyclicDarts R v).idxOf (R.rotation d)) := by
  rcases rotation_index_cases R v d hd with hnext | hwrap
  · omega
  · omega

/-- The list has exactly as many entries as there are incident darts. -/
theorem length_cyclicDarts
    (R : G.RotationSystem) (v : G.Vertex) :
    (cyclicDarts R v).length = (dartsAt G v).card := by
  classical
  have hfin :
      (cyclicDarts R v).toFinset = dartsAt G v := by
    ext d
    simp only [List.mem_toFinset, mem_cyclicDarts_iff, mem_dartsAt]
  rw [← hfin, List.toFinset_card_of_nodup (cyclicDarts_nodup R v)]

end RotationCycles
end SdpBounds
