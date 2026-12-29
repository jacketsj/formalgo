import SdpBounds.Proofs.PolygonalEndpointOrientation

/-!
# The two directed circuits of a polygonal endpoint link

The finite endpoint link has two boundary rays in every raw sector.  The
orientation calculation shows that these two rays have opposite colors and
that the successor preserves color.  Consequently the two successor cycles
are exactly the two color classes.  This is the choice-free directed
enumeration used when consecutive sectors are developed into a cone.
-/

namespace SdpBounds
namespace PolygonalEndpointOrientedCycle

open PolygonalEndpointCombinatorics
open PolygonalEndpointCycle
open PolygonalEndpointLink
open PolygonalEndpointOrientation

variable {G : Multigraph}

/-- The rays of one directed color at an endpoint. -/
abbrev OrientedVertexRay
    (B : RibbonBlueprint G) (u : EndpointVertex B) (b : Bool) :=
  {r : VertexRay B u // vertexRayOrientation B r = b}

/-- Every nonnegative successor iterate preserves the ray orientation. -/
theorem vertexRayOrientation_nextPerm_pow
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (n : ℕ) (r : VertexRay B u) :
    vertexRayOrientation B
        (((nextPerm B hregular u) ^ n) r) =
      vertexRayOrientation B r := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ, Equiv.Perm.mul_apply]
      exact
        (ih (nextPerm B hregular u r)).trans
          (vertexRayOrientation_nextRay B hregular r)

/-- Rays in one successor cycle have the same orientation color. -/
theorem vertexRayOrientation_eq_of_sameCycle
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} {r s : VertexRay B u}
    (h : (nextPerm B hregular u).SameCycle r s) :
    vertexRayOrientation B r = vertexRayOrientation B s := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  rw [← hn]
  exact
    (vertexRayOrientation_nextPerm_pow B hregular n r).symm

/-- Equality of orientation colors is not merely necessary but sufficient
for two endpoint rays to belong to one directed successor cycle. -/
theorem sameCycle_iff_vertexRayOrientation_eq
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} {r s : VertexRay B u} :
    (nextPerm B hregular u).SameCycle r s ↔
      vertexRayOrientation B r = vertexRayOrientation B s := by
  constructor
  · exact vertexRayOrientation_eq_of_sameCycle B hregular
  · intro horient
    rcases sameEndpointCircuit_all B hregular r s with h | h
    · exact h
    · have hturn :=
        vertexRayOrientation_eq_of_sameCycle B hregular h
      rw [vertexRayOrientation_turnRay] at hturn
      have hself :
          vertexRayOrientation B s =
            !(vertexRayOrientation B s) :=
        horient.symm.trans hturn
      cases hvalue : vertexRayOrientation B s <;>
        simp [hvalue] at hself

/-- Opposite colors are exactly the circuit obtained by turning the second
ray inside its raw sector. -/
theorem sameCycle_turn_iff_vertexRayOrientation_ne
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} {r s : VertexRay B u} :
    (nextPerm B hregular u).SameCycle
        r (turnRay B hregular s) ↔
      vertexRayOrientation B r ≠ vertexRayOrientation B s := by
  rw [sameCycle_iff_vertexRayOrientation_eq,
    vertexRayOrientation_turnRay]
  cases vertexRayOrientation B r <;>
    cases vertexRayOrientation B s <;>
    decide

/-- The actual polygonal endpoint successor visits every ray having the
same directed-link color as the starting ray. -/
theorem exists_pow_eq_actual_of_orientation_eq
    (B : RibbonBlueprint G)
    {u : EndpointVertex B} (r s : VertexRay B u)
    (h :
      vertexRayOrientation B r = vertexRayOrientation B s) :
    ∃ n : ℕ,
      (((nextPerm B
          (PolygonalEndpointSquareRays.twoRaysPerSector B) u) ^ n) r) =
        s := by
  exact
    (sameCycle_iff_vertexRayOrientation_eq B
      (PolygonalEndpointSquareRays.twoRaysPerSector B)).mpr h
      |>.exists_nat_pow_eq

/-! ## One ray of each color in every sector -/

/-- Select the unique ray of color `b` in a sector. -/
noncomputable def sectorRayOfOrientation
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (b : Bool) (x : Sector B u) :
    VertexRay B u :=
  let r := PolygonalEndpointAngles.basedVertexRay B x
  if vertexRayOrientation B r = b then r
  else turnRay B hregular r

theorem sectorRayOfOrientation_orientation
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (b : Bool) (x : Sector B u) :
    vertexRayOrientation B
        (sectorRayOfOrientation B hregular b x) = b := by
  simp only [sectorRayOfOrientation]
  split_ifs with h
  · exact h
  · rw [vertexRayOrientation_turnRay]
    cases hb :
        vertexRayOrientation B
          (PolygonalEndpointAngles.basedVertexRay B x) <;>
      cases b <;> simp_all

@[simp] theorem sectorRayOfOrientation_sector
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (b : Bool) (x : Sector B u) :
    (sectorRayOfOrientation B hregular b x).1 = x := by
  simp only [sectorRayOfOrientation]
  split_ifs
  · rfl
  · exact turnRay_sector B hregular _

/-- Forgetting the ray but retaining its raw sector is an equivalence from
either color class onto the finite set of incident sectors. -/
noncomputable def orientedRayEquivSector
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    (u : EndpointVertex B) (b : Bool) :
    OrientedVertexRay B u b ≃ Sector B u := by
  let f : OrientedVertexRay B u b → Sector B u := fun r => r.1.1
  refine Equiv.ofBijective f ?_
  constructor
  · intro r s hrs
    apply Subtype.ext
    rcases
        same_sector_eq_or_turn B hregular r.1 s.1 hrs with
        h | h
    · exact h.symm
    · exfalso
      have hs := s.property
      rw [h, vertexRayOrientation_turnRay, r.property] at hs
      cases b <;> simp at hs
  · intro x
    let r := sectorRayOfOrientation B hregular b x
    refine
      ⟨⟨r, sectorRayOfOrientation_orientation
          B hregular b x⟩, ?_⟩
    exact sectorRayOfOrientation_sector B hregular b x

theorem card_orientedVertexRay
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    (u : EndpointVertex B) (b : Bool) :
    Fintype.card (OrientedVertexRay B u b) =
      Fintype.card (Sector B u) :=
  Fintype.card_congr (orientedRayEquivSector B hregular u b)

/-! ## The restricted successor is one finite cycle -/

/-- Successor restricted to either of its invariant orientation classes. -/
noncomputable def orientedNextPerm
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    (u : EndpointVertex B) (b : Bool) :
    Equiv.Perm (OrientedVertexRay B u b) :=
  (nextPerm B hregular u).subtypePerm fun r => by
    rw [nextPerm_apply, vertexRayOrientation_nextRay]

@[simp] theorem orientedNextPerm_apply_val
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} {b : Bool}
    (r : OrientedVertexRay B u b) :
    ((orientedNextPerm B hregular u b r :
        OrientedVertexRay B u b) : VertexRay B u) =
      nextRay B hregular r.1 := by
  rfl

@[simp] theorem orientedNextPerm_inv_apply_val
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} {b : Bool}
    (r : OrientedVertexRay B u b) :
    (((orientedNextPerm B hregular u b)⁻¹ r :
        OrientedVertexRay B u b) : VertexRay B u) =
      previousRay B hregular r.1 := by
  apply (nextPerm B hregular u).injective
  change
    nextRay B hregular
        (((orientedNextPerm B hregular u b)⁻¹ r).1) =
      nextRay B hregular (previousRay B hregular r.1)
  rw [nextRay_previousRay]
  rw [← orientedNextPerm_apply_val]
  exact congrArg Subtype.val
    ((orientedNextPerm B hregular u b).apply_symm_apply r)

/-- Each color class is a single successor cycle, including the possible
singleton case. -/
theorem orientedNextPerm_isCycleOn
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    (u : EndpointVertex B) (b : Bool) :
    (orientedNextPerm B hregular u b).IsCycleOn Set.univ := by
  constructor
  · exact (orientedNextPerm B hregular u b).bijective.bijOn_univ
  · intro r _ s _
    change
      ((nextPerm B hregular u).subtypePerm _).SameCycle r s
    rw [Equiv.Perm.sameCycle_subtypePerm]
    exact (sameCycle_iff_vertexRayOrientation_eq B hregular).mpr
      (r.property.trans s.property.symm)

/-! ## Canonical finite enumeration from a chosen starting ray -/

/-- A fixed starting ray in one orientation class. -/
noncomputable def baseOrientedRay
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    (u : EndpointVertex B) (b : Bool) :
    OrientedVertexRay B u b := by
  let x : Sector B u := Classical.choice inferInstance
  exact
    ⟨sectorRayOfOrientation B hregular b x,
      sectorRayOfOrientation_orientation B hregular b x⟩

set_option maxHeartbeats 800000 in
/-- Enumerate one orientation class in the positive (counterclockwise)
direction.  The raw `nextRay` crosses the *initial* boundary of a sector,
so positive development is given by powers of its inverse. -/
noncomputable def orientedRayCycleEquiv
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    (u : EndpointVertex B) (b : Bool) :
    Fin (Fintype.card (OrientedVertexRay B u b)) ≃
      OrientedVertexRay B u b := by
  refine Equiv.ofBijective
    (fun i =>
      (((orientedNextPerm B hregular u b)⁻¹) ^ (i : ℕ))
        (baseOrientedRay B hregular u b)) ?_
  have hcycle :
      ((orientedNextPerm B hregular u b)⁻¹).IsCycleOn
        ((Finset.univ : Finset
          (OrientedVertexRay B u b)) : Set
            (OrientedVertexRay B u b)) := by
    simpa only [Finset.coe_univ] using
      (orientedNextPerm_isCycleOn B hregular u b).inv
  constructor
  · intro i j hij
    have hmod :
        (i : ℕ) ≡ (j : ℕ)
          [MOD Fintype.card (OrientedVertexRay B u b)] :=
      (hcycle.pow_apply_eq_pow_apply
        (Finset.mem_univ (baseOrientedRay B hregular u b))).mp hij
    apply Fin.ext
    change (i : ℕ) = (j : ℕ)
    change
      (i : ℕ) % Fintype.card (OrientedVertexRay B u b) =
        (j : ℕ) % Fintype.card (OrientedVertexRay B u b) at hmod
    rw [Nat.mod_eq_of_lt i.isLt,
      Nat.mod_eq_of_lt j.isLt] at hmod
    exact hmod
  · intro s
    obtain ⟨n, hn, hns⟩ :=
      hcycle.exists_pow_eq
        (Finset.mem_univ (baseOrientedRay B hregular u b))
        (Finset.mem_univ s)
    exact ⟨⟨n, hn⟩, hns⟩

/-- Cyclic enumeration of the raw sectors, using the positive
counterclockwise orientation color. -/
noncomputable def developedSectorEquiv
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    (u : EndpointVertex B) :
    Fin (Fintype.card (Sector B u)) ≃ Sector B u :=
  (Fin.castOrderIso
      (card_orientedVertexRay B hregular u true).symm).toEquiv.trans
    ((orientedRayCycleEquiv B hregular u true).trans
      (orientedRayEquivSector B hregular u true))

/-- The positively oriented boundary ray which starts a developed sector. -/
noncomputable def developedOrientedRay
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    OrientedVertexRay B u true :=
  orientedRayCycleEquiv B hregular u true
    ((Fin.castOrderIso
      (card_orientedVertexRay B hregular u true).symm) i)

@[simp] theorem developedOrientedRay_sector
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    (developedOrientedRay B hregular u i).1.1 =
      developedSectorEquiv B hregular u i := by
  rfl

/-- Consecutive developed rays are applications of the inverse raw
successor, hence move counterclockwise across the terminal boundary of the
current sector, before the final cyclic wrap. -/
theorem developedOrientedRay_succ
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    (u : EndpointVertex B)
    (i : ℕ)
    (hi : i + 1 < Fintype.card (Sector B u)) :
    developedOrientedRay B hregular u ⟨i + 1, hi⟩ =
      (orientedNextPerm B hregular u true)⁻¹
        (developedOrientedRay B hregular u
          ⟨i, lt_trans (Nat.lt_succ_self i) hi⟩) := by
  change
    (((orientedNextPerm B hregular u true)⁻¹) ^ (i + 1))
        (baseOrientedRay B hregular u true) =
      (orientedNextPerm B hregular u true)⁻¹
        ((((orientedNextPerm B hregular u true)⁻¹) ^ i)
          (baseOrientedRay B hregular u true))
  rw [pow_succ', Equiv.Perm.mul_apply]

set_option maxHeartbeats 1000000 in
/-- Applying one further positive link step after the final developed sector
returns to the initial developed ray. -/
theorem previousRay_developedOrientedRay_last
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    (u : EndpointVertex B) :
    previousRay B hregular
        (developedOrientedRay B hregular u
          ⟨Fintype.card (Sector B u) - 1,
            Nat.sub_lt Fintype.card_pos (by omega)⟩).1 =
      (developedOrientedRay B hregular u
        ⟨0, Fintype.card_pos⟩).1 := by
  let P : Equiv.Perm (OrientedVertexRay B u true) :=
    (orientedNextPerm B hregular u true)⁻¹
  let b : OrientedVertexRay B u true :=
    baseOrientedRay B hregular u true
  have hcycle :
      P.IsCycleOn
        ((Finset.univ : Finset
          (OrientedVertexRay B u true)) : Set
            (OrientedVertexRay B u true)) := by
    dsimp only [P]
    simpa only [Finset.coe_univ] using
      (orientedNextPerm_isCycleOn B hregular u true).inv
  have hpow :
      (P ^ Fintype.card (OrientedVertexRay B u true)) b = b := by
    exact hcycle.pow_card_apply (Finset.mem_univ b)
  have hcard :
      Fintype.card (OrientedVertexRay B u true) =
        Fintype.card (Sector B u) :=
    card_orientedVertexRay B hregular u true
  have hN : 0 < Fintype.card (Sector B u) := Fintype.card_pos
  change
    previousRay B hregular
        (((P ^ (Fintype.card (Sector B u) - 1)) b).1) =
      ((P ^ 0) b).1
  rw [← orientedNextPerm_inv_apply_val]
  change
    (P ((P ^ (Fintype.card (Sector B u) - 1)) b)).1 =
      ((P ^ 0) b).1
  rw [← Equiv.Perm.mul_apply, ← pow_succ']
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (ne_of_gt hN))]
  rw [← hcard, hpow]
  rfl

end PolygonalEndpointOrientedCycle
end SdpBounds
