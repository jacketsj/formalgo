import SdpBounds.Proofs.RotationCycles

/-!
# Explicit boundary cycles for the ribbon faces

The vertex intervals are laid out in increasing rotation order. With the
orientation-preserving band attachments used in this development, a
boundary walk crosses an edge and then takes the preceding dart at the new
vertex. Thus the face permutation is `rotation⁻¹ ∘ reverseDart`, represented
in Lean as `reverseDart.trans rotation.symm`. The rotation-system certificate
says that `Face` is exactly its finite orbit quotient. This file turns every
face orbit into a duplicate-free cyclic list, suitable for attaching a
polygonal capping disk.
-/

namespace SdpBounds
namespace FaceCycles

open Multigraph

variable {G : Multigraph}

/-- The face successor for the chosen cell orientation: cross an edge,
then take the preceding dart in the vertex rotation. -/
def facePerm (R : G.RotationSystem) : Equiv.Perm G.Dart :=
  G.reverseDart.trans R.rotation.symm

@[simp] theorem facePerm_apply
    (R : G.RotationSystem) (d : G.Dart) :
    facePerm R d = R.rotation.symm (G.reverseDart d) :=
  rfl

theorem faceOf_facePerm
    (R : G.RotationSystem) (d : G.Dart) :
    R.faceOf (facePerm R d) = R.faceOf d :=
  R.face_step d

theorem faceOf_facePerm_pow
    (R : G.RotationSystem) (n : ℕ) (d : G.Dart) :
    R.faceOf ((facePerm R ^ n) d) = R.faceOf d := by
  induction n generalizing d with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, Equiv.Perm.mul_apply, ih]
      exact faceOf_facePerm R d

theorem faceOf_eq_of_sameCycle
    (R : G.RotationSystem) {d₁ d₂ : G.Dart}
    (h : (facePerm R).SameCycle d₁ d₂) :
    R.faceOf d₁ = R.faceOf d₂ := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  rw [← hn]
  exact (faceOf_facePerm_pow R n d₁).symm

/-- The finite set of darts on the boundary of face `f`. -/
def dartsOfFace (R : G.RotationSystem) (f : R.Face) :
    Finset G.Dart :=
  Finset.univ.filter fun d => R.faceOf d = f

@[simp] theorem mem_dartsOfFace
    (R : G.RotationSystem) (f : R.Face) (d : G.Dart) :
    d ∈ dartsOfFace R f ↔ R.faceOf d = f := by
  simp [dartsOfFace]

/-- A chosen dart of a face, supplied by quotient surjectivity. -/
noncomputable def baseDartOfFace
    (R : G.RotationSystem) (f : R.Face) : G.Dart :=
  Classical.choose (R.face_surjective f)

theorem faceOf_baseDartOfFace
    (R : G.RotationSystem) (f : R.Face) :
    R.faceOf (baseDartOfFace R f) = f :=
  Classical.choose_spec (R.face_surjective f)

/-- The face boundary in successor order, with a possible fixed point
represented explicitly as a singleton. -/
noncomputable def faceDarts
    (R : G.RotationSystem) (f : R.Face) : List G.Dart :=
  let b := baseDartOfFace R f
  if facePerm R b = b then [b] else (facePerm R).toList b

theorem faceDarts_nodup
    (R : G.RotationSystem) (f : R.Face) :
    (faceDarts R f).Nodup := by
  classical
  unfold faceDarts
  by_cases hfix :
      facePerm R (baseDartOfFace R f) = baseDartOfFace R f
  · rw [if_pos hfix]
    simp
  · rw [if_neg hfix]
    exact Equiv.Perm.nodup_toList _ _

theorem mem_faceDarts_iff
    (R : G.RotationSystem) (f : R.Face) (d : G.Dart) :
    d ∈ faceDarts R f ↔ R.faceOf d = f := by
  classical
  let b : G.Dart := baseDartOfFace R f
  have hb : R.faceOf b = f := faceOf_baseDartOfFace R f
  unfold faceDarts
  change d ∈ (if facePerm R b = b then [b]
    else (facePerm R).toList b) ↔ R.faceOf d = f
  by_cases hfix : facePerm R b = b
  · rw [if_pos hfix]
    simp only [List.mem_singleton]
    constructor
    · rintro rfl
      exact hb
    · intro hd
      have horbit : (facePerm R).SameCycle b d :=
        R.face_complete b d (hb.trans hd.symm)
      exact (horbit.eq_of_left hfix).symm
  · rw [if_neg hfix, Equiv.Perm.mem_toList_iff]
    have hbsupp : b ∈ (facePerm R).support :=
      Equiv.Perm.mem_support.mpr hfix
    constructor
    · rintro ⟨hsame, _⟩
      exact (faceOf_eq_of_sameCycle R hsame).symm.trans hb
    · intro hd
      refine ⟨?_, hbsupp⟩
      exact R.face_complete b d (hb.trans hd.symm)

/-- Successive darts in the boundary list are related by the face
permutation. -/
theorem next_faceDarts_eq_facePerm
    (R : G.RotationSystem) (f : R.Face)
    (d : G.Dart) (hd : d ∈ faceDarts R f) :
    (faceDarts R f).next d hd = facePerm R d := by
  classical
  let b : G.Dart := baseDartOfFace R f
  unfold faceDarts at hd ⊢
  change d ∈ (if facePerm R b = b then [b]
    else (facePerm R).toList b) at hd
  change (if facePerm R b = b then [b]
    else (facePerm R).toList b).next d hd = facePerm R d
  by_cases hfix : facePerm R b = b
  · simp only [if_pos hfix] at hd ⊢
    simp only [List.mem_singleton] at hd
    subst d
    simp [hfix]
  · simp only [if_neg hfix] at hd ⊢
    exact Equiv.Perm.next_toList_eq_apply _ _ _ hd

theorem length_faceDarts
    (R : G.RotationSystem) (f : R.Face) :
    (faceDarts R f).length = (dartsOfFace R f).card := by
  classical
  have hfin : (faceDarts R f).toFinset = dartsOfFace R f := by
    ext d
    simp only [List.mem_toFinset, mem_faceDarts_iff, mem_dartsOfFace]
  rw [← hfin, List.toFinset_card_of_nodup (faceDarts_nodup R f)]

end FaceCycles
end SdpBounds
