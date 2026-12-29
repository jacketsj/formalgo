import SdpBounds.Proofs.PolygonalEndpointOrientedCycle

/-!
# Finite angular development of an endpoint cone

The positive orientation circuit gives a cyclic ordering of all incident
raw sectors.  This file attaches the intrinsic positive sector angles to
that enumeration and defines every angular offset by a finite prefix sum.
In particular, the final sum is proved to be the cone angle independently
of the chosen starting ray.
-/

open scoped BigOperators

namespace SdpBounds
namespace PolygonalEndpointDevelopment

open PolygonalEndpointAngles
open PolygonalEndpointCombinatorics
open PolygonalEndpointLink
open PolygonalEndpointOrientation
open PolygonalEndpointOrientedCycle

variable {G : Multigraph}

/-- The actual two-ray regularity theorem, abbreviated locally. -/
abbrev actualRegularity (B : RibbonBlueprint G) :
    TwoRaysPerSector B :=
  PolygonalEndpointSquareRays.twoRaysPerSector B

/-- The cyclically developed sector at an endpoint. -/
noncomputable def developedSector
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    Sector B u :=
  developedSectorEquiv B (actualRegularity B) u i

/-- The intrinsic positive angle of one developed sector. -/
noncomputable def developedSectorAngle
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) : ℝ :=
  unorientedSectorAngle B (actualRegularity B)
    (developedSector B u i)

theorem developedSectorAngle_pos
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    0 < developedSectorAngle B u i :=
  unorientedSectorAngle_pos B (actualRegularity B) _

/-- Angular offset of a developed sector: the sum of the angles of all
strictly earlier sectors in the cyclic enumeration. -/
noncomputable def developedAngleOffset
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) : ℝ :=
  ∑ j : Fin (Fintype.card (Sector B u)),
    if j < i then developedSectorAngle B u j else 0

theorem developedAngleOffset_nonneg
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    0 ≤ developedAngleOffset B u i := by
  unfold developedAngleOffset
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · exact (developedSectorAngle_pos B u j).le
  · exact le_rfl

/-- Reindexing by the cyclic development does not change the total angular
sum. -/
theorem sum_developedSectorAngle
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    (∑ i : Fin (Fintype.card (Sector B u)),
        developedSectorAngle B u i) =
      actualConeAngle B u := by
  unfold developedSectorAngle developedSector actualConeAngle coneAngle
  exact
    (developedSectorEquiv B (actualRegularity B) u).sum_comp
      (unorientedSectorAngle B (actualRegularity B))

/-- Every prefix offset is strictly below the full cone angle. -/
theorem developedAngleOffset_lt_coneAngle
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    developedAngleOffset B u i < actualConeAngle B u := by
  rw [← sum_developedSectorAngle B u]
  unfold developedAngleOffset
  let a : Fin (Fintype.card (Sector B u)) → ℝ :=
    developedSectorAngle B u
  have hsplit :
      (∑ j, if j < i then a j else 0) +
          (∑ j, if i ≤ j then a j else 0) =
        ∑ j, a j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hji : j < i
    · simp [hji, not_le.mpr hji]
    · simp [hji, le_of_not_gt hji]
  rw [← hsplit]
  apply lt_add_of_pos_right
  have hii : i ≤ i := le_rfl
  calc
    0 < a i := developedSectorAngle_pos B u i
    _ ≤ ∑ j, if i ≤ j then a j else 0 := by
      have hle :
          (if i ≤ i then a i else 0) ≤
            ∑ j, if i ≤ j then a j else 0 := by
        let f :
            Fin (Fintype.card (Sector B u)) → ℝ :=
          fun j => if i ≤ j then a j else 0
        change f i ≤ ∑ j, f j
        exact Finset.single_le_sum
          (s := Finset.univ)
          (fun j _ => by
            unfold f
            split_ifs
            · exact (developedSectorAngle_pos B u j).le
            · exact le_rfl)
          (Finset.mem_univ i)
      simpa [hii] using hle

/-- Cone normalization sends the full angular sum to exactly `2π`. -/
theorem coneExponent_mul_coneAngle
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    actualConeExponent B u * actualConeAngle B u =
      2 * Real.pi := by
  have hpos := actualConeAngle_pos B u
  unfold actualConeAngle at hpos
  unfold actualConeExponent coneExponent actualConeAngle
  rw [div_mul_cancel₀ _ (ne_of_gt hpos)]

/-! ## Choice-free directed development

The cone chart uses the positive, counterclockwise boundary ray in each
sector.  Unlike the auxiliary unoriented minimum above, these angles
compose in the literal successor order and therefore record the full
unwrapped link without any convexity convention. -/

/-- Positive directed angle from the color-`true` boundary ray of a
developed sector to its other boundary ray. -/
noncomputable def developedDirectedAngle
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) : ℝ :=
  sectorAngle B (actualRegularity B)
    (developedOrientedRay B (actualRegularity B) u i).1

theorem developedDirectedAngle_pos
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    0 < developedDirectedAngle B u i :=
  sectorAngle_pos B (actualRegularity B) _

theorem developedDirectedAngle_lt_two_pi
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    developedDirectedAngle B u i < 2 * Real.pi := by
  apply sectorAngle_lt_two_pi
  exact sectorRatio_arg_ne_zero B (actualRegularity B) _

/-- The reverse traversal of a developed sector has precisely the
complementary positive angle. -/
theorem developedDirectedAngle_reverse_add
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    sectorAngle B (actualRegularity B)
        (turnRay B (actualRegularity B)
          (developedOrientedRay B (actualRegularity B) u i).1) +
        developedDirectedAngle B u i =
      2 * Real.pi := by
  apply sectorAngle_turn_add
  exact sectorRatio_arg_ne_zero B (actualRegularity B) _

/-- Total directed angle of the endpoint link. -/
noncomputable def directedConeAngle
    (B : RibbonBlueprint G) (u : EndpointVertex B) : ℝ :=
  ∑ i : Fin (Fintype.card (Sector B u)),
    developedDirectedAngle B u i

theorem directedConeAngle_pos
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    0 < directedConeAngle B u := by
  unfold directedConeAngle
  apply Finset.sum_pos
  · intro i _
    exact developedDirectedAngle_pos B u i
  · exact Finset.univ_nonempty

/-- Directed angular prefix of a developed sector. -/
noncomputable def directedAngleOffset
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) : ℝ :=
  ∑ j : Fin (Fintype.card (Sector B u)),
    if j < i then developedDirectedAngle B u j else 0

theorem directedAngleOffset_nonneg
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    0 ≤ directedAngleOffset B u i := by
  unfold directedAngleOffset
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · exact (developedDirectedAngle_pos B u j).le
  · exact le_rfl

/-- Angular prefixes are strictly increasing with the developed-sector
index, because every intervening sector has positive angle. -/
theorem directedAngleOffset_strictMono
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    StrictMono (directedAngleOffset B u) := by
  intro i k hik
  unfold directedAngleOffset
  apply Finset.sum_lt_sum
  · intro j hj
    by_cases hji : j < i
    · have hjk : j < k := hji.trans hik
      simp [hji, hjk]
    · by_cases hjk : j < k
      · simp [hji, hjk,
          (developedDirectedAngle_pos B u j).le]
      · simp [hji, hjk]
  · refine ⟨i, Finset.mem_univ i, ?_⟩
    have hiik : i < k := hik
    simp [hiik, developedDirectedAngle_pos B u i]

theorem directedAngleOffset_lt_coneAngle
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    directedAngleOffset B u i < directedConeAngle B u := by
  unfold directedAngleOffset directedConeAngle
  let a : Fin (Fintype.card (Sector B u)) → ℝ :=
    developedDirectedAngle B u
  have hsplit :
      (∑ j, if j < i then a j else 0) +
          (∑ j, if i ≤ j then a j else 0) =
        ∑ j, a j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hji : j < i
    · simp [hji, not_le.mpr hji]
    · simp [hji, le_of_not_gt hji]
  rw [← hsplit]
  apply lt_add_of_pos_right
  calc
    0 < a i := developedDirectedAngle_pos B u i
    _ ≤ ∑ j, if i ≤ j then a j else 0 := by
      let f :
          Fin (Fintype.card (Sector B u)) → ℝ :=
        fun j => if i ≤ j then a j else 0
      have hle : f i ≤ ∑ j, f j :=
        Finset.single_le_sum
          (s := Finset.univ)
          (fun j _ => by
            unfold f
            split_ifs
            · exact (developedDirectedAngle_pos B u j).le
            · exact le_rfl)
          (Finset.mem_univ i)
      simpa [f] using hle

/-- Before the cyclic wrap, the next angular prefix is obtained by adding
exactly the directed angle of the current sector. -/
theorem directedAngleOffset_succ
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : ℕ)
    (hi : i + 1 < Fintype.card (Sector B u)) :
    directedAngleOffset B u ⟨i + 1, hi⟩ =
      directedAngleOffset B u
          ⟨i, lt_trans (Nat.lt_succ_self i) hi⟩ +
        developedDirectedAngle B u
          ⟨i, lt_trans (Nat.lt_succ_self i) hi⟩ := by
  let N := Fintype.card (Sector B u)
  let ii : Fin N := ⟨i, lt_trans (Nat.lt_succ_self i) hi⟩
  let is : Fin N := ⟨i + 1, hi⟩
  let a : Fin N → ℝ := developedDirectedAngle B u
  have hsingle :
      (∑ j : Fin N, if j = ii then a ii else 0) = a ii := by
    simp
  unfold directedAngleOffset
  change
    (∑ j : Fin N, if j < is then a j else 0) =
      (∑ j : Fin N, if j < ii then a j else 0) + a ii
  rw [← hsingle, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hlt : j < ii
  · have hjis : j < is := by
      change (j : ℕ) < i + 1
      change (j : ℕ) < i at hlt
      omega
    have hjne : j ≠ ii := ne_of_lt hlt
    simp [hlt, hjis, hjne]
  · by_cases heq : j = ii
    · subst j
      have hiis : ii < is := by
        change i < i + 1
        omega
      simp [hiis]
    · have hnot : ¬j < is := by
        intro hjis
        have hjle : (j : ℕ) ≤ i := by
          change (j : ℕ) < i + 1 at hjis
          omega
        have hjge : i ≤ (j : ℕ) := by
          change ¬(j : ℕ) < i at hlt
          omega
        have : (j : ℕ) = i := le_antisymm hjle hjge
        exact heq (Fin.ext this)
      simp [hlt, heq, hnot]

/-- Canonical final index in the nonempty finite set of developed sectors. -/
noncomputable def lastDevelopedIndex
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    Fin (Fintype.card (Sector B u)) :=
  ⟨Fintype.card (Sector B u) - 1,
    Nat.sub_lt (Fintype.card_pos) (by omega)⟩

theorem directedAngleOffset_zero
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    directedAngleOffset B u
        ⟨0, Fintype.card_pos⟩ = 0 := by
  unfold directedAngleOffset
  apply Finset.sum_eq_zero
  intro j _
  simp

/-- The final angular prefix plus the width of the final sector is the
entire directed cone angle. -/
theorem directedAngleOffset_last_add
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    directedAngleOffset B u (lastDevelopedIndex B u) +
        developedDirectedAngle B u (lastDevelopedIndex B u) =
      directedConeAngle B u := by
  let N := Fintype.card (Sector B u)
  let k : Fin N := lastDevelopedIndex B u
  let a : Fin N → ℝ := developedDirectedAngle B u
  unfold directedAngleOffset directedConeAngle
  change
    (∑ j : Fin N, if j < k then a j else 0) + a k =
      ∑ j : Fin N, a j
  have hprefix :
      (∑ j : Fin N, if j < k then a j else 0) =
        ∑ j ∈ (Finset.univ.erase k), a j := by
    let f : Fin N → ℝ := fun j => if j < k then a j else 0
    calc
      (∑ j : Fin N, if j < k then a j else 0) =
          (∑ j ∈ (Finset.univ.erase k), f j) + f k :=
        (Finset.sum_erase_add
          (s := Finset.univ) (f := f) (Finset.mem_univ k)).symm
      _ = ∑ j ∈ (Finset.univ.erase k), f j := by
        simp [f]
      _ = ∑ j ∈ (Finset.univ.erase k), a j := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjne : j ≠ k := (Finset.mem_erase.mp hj).1
        have hjle : (j : ℕ) ≤ N - 1 :=
          Nat.le_sub_one_of_lt j.isLt
        have hjlt : j < k := by
          change (j : ℕ) < N - 1
          by_contra hnot
          have heq : (j : ℕ) = N - 1 := by omega
          exact hjne (Fin.ext heq)
        simp [f, hjlt]
  rw [hprefix]
  exact Finset.sum_erase_add
    (s := Finset.univ) (f := a) (Finset.mem_univ k)

/-- Radial exponent for the choice-free directed development. -/
noncomputable def directedConeExponent
    (B : RibbonBlueprint G) (u : EndpointVertex B) : ℝ :=
  2 * Real.pi / directedConeAngle B u

theorem directedConeExponent_pos
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    0 < directedConeExponent B u :=
  div_pos (mul_pos (by norm_num) Real.pi_pos)
    (directedConeAngle_pos B u)

theorem directedConeExponent_mul_angle
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    directedConeExponent B u * directedConeAngle B u =
      2 * Real.pi := by
  unfold directedConeExponent
  rw [div_mul_cancel₀ _ (ne_of_gt (directedConeAngle_pos B u))]

end PolygonalEndpointDevelopment
end SdpBounds
