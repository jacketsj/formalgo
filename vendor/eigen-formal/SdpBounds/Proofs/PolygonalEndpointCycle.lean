import SdpBounds.Proofs.PolygonalEndpointSquareRays
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Cyclic development of every polygonal endpoint link

The two boundary rays of every raw corner give two possible orientations
around an endpoint.  The successor permutation follows one orientation and
the turn involution exchanges the two orientations.  This file proves that
either orientation visits every incident raw sector.

This is the exact finite enumeration statement needed to assign consecutive
unwrapped angular intervals in a cone chart.
-/

namespace SdpBounds
namespace PolygonalEndpointCycle

open PolygonalEndpointCombinatorics
open PolygonalEndpointLink

variable {G : Multigraph}

/-- The turn inside a raw sector, regarded as a permutation of all rays at
one endpoint. -/
noncomputable def turnPerm
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    (u : EndpointVertex B) :
    Equiv.Perm (VertexRay B u) where
  toFun := turnRay B hregular
  invFun := turnRay B hregular
  left_inv := turnRay_turnRay B hregular
  right_inv := turnRay_turnRay B hregular

@[simp]
theorem turnPerm_apply
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (r : VertexRay B u) :
    turnPerm B hregular u r = turnRay B hregular r :=
  rfl

@[simp]
theorem turnPerm_inv
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    (u : EndpointVertex B) :
    (turnPerm B hregular u)⁻¹ = turnPerm B hregular u := by
  rfl

@[simp]
theorem nextPerm_apply
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (r : VertexRay B u) :
    nextPerm B hregular u r = nextRay B hregular r :=
  rfl

/-- Turning reverses the orientation of the endpoint successor. -/
theorem turn_conj_next
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    (u : EndpointVertex B) :
    turnPerm B hregular u * nextPerm B hregular u *
        (turnPerm B hregular u)⁻¹ =
      (nextPerm B hregular u)⁻¹ := by
  apply Equiv.ext
  intro r
  change
    turnRay B hregular
        (nextRay B hregular (turnRay B hregular r)) =
      previousRay B hregular r
  unfold nextRay previousRay
  rw [turnRay_turnRay]

/-- Applying the turn involution to both rays preserves membership in one
oriented successor cycle (while reversing its orientation). -/
theorem sameCycle_turn_turn
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} {r s : VertexRay B u}
    (h :
      (nextPerm B hregular u).SameCycle r s) :
    (nextPerm B hregular u).SameCycle
      (turnRay B hregular r) (turnRay B hregular s) := by
  have hc :=
    h.conj (g := turnPerm B hregular u)
  rw [turn_conj_next B hregular u] at hc
  exact Equiv.Perm.SameCycle.of_inv hc

theorem sameCycle_turn_turn_iff
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} {r s : VertexRay B u} :
    (nextPerm B hregular u).SameCycle
        (turnRay B hregular r) (turnRay B hregular s) ↔
      (nextPerm B hregular u).SameCycle r s := by
  constructor
  · intro h
    have h' := sameCycle_turn_turn B hregular h
    simpa using h'
  · exact sameCycle_turn_turn B hregular

/-- Two rays are in the same unoriented endpoint circuit when the second
ray, or its turn, belongs to the oriented successor cycle of the first. -/
def SameEndpointCircuit
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (r s : VertexRay B u) : Prop :=
  (nextPerm B hregular u).SameCycle r s ∨
    (nextPerm B hregular u).SameCycle r
      (turnRay B hregular s)

theorem sameEndpointCircuit_refl
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (r : VertexRay B u) :
    SameEndpointCircuit B hregular r r :=
  Or.inl Equiv.Perm.SameCycle.rfl

theorem sameEndpointCircuit_symm
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} {r s : VertexRay B u}
    (h : SameEndpointCircuit B hregular r s) :
    SameEndpointCircuit B hregular s r := by
  rcases h with h | h
  · exact Or.inl h.symm
  · right
    have ht := sameCycle_turn_turn B hregular h
    simpa using ht.symm

theorem sameEndpointCircuit_trans
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} {r s t : VertexRay B u}
    (hrs : SameEndpointCircuit B hregular r s)
    (hst : SameEndpointCircuit B hregular s t) :
    SameEndpointCircuit B hregular r t := by
  rcases hrs with hrs | hrs <;> rcases hst with hst | hst
  · exact Or.inl (hrs.trans hst)
  · exact Or.inr (hrs.trans hst)
  · right
    exact hrs.trans (sameCycle_turn_turn B hregular hst)
  · left
    have ht := sameCycle_turn_turn B hregular hst
    simpa using hrs.trans ht

/-- One elementary link move stays in the same unoriented endpoint
circuit. -/
theorem sameEndpointCircuit_of_rayStep
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} {r s : VertexRay B u}
    (h : RayStep B r s) :
    SameEndpointCircuit B hregular r s := by
  rcases h with hsector | hacross
  · rcases same_sector_eq_or_turn B hregular r s hsector with h | h
    · subst s
      exact sameEndpointCircuit_refl B hregular r
    · subst s
      right
      simpa using
        (Equiv.Perm.SameCycle.rfl :
          (nextPerm B hregular u).SameCycle r r)
  · subst s
    right
    change
      (nextPerm B hregular u).SameCycle r
        (turnRay B hregular (acrossRay B r))
    exact Equiv.Perm.sameCycle_apply_right.mpr
      Equiv.Perm.SameCycle.rfl

/-- The connected finite link and the two-ray incidence theorem imply that
all rays belong to one unoriented endpoint circuit. -/
theorem sameEndpointCircuit_all
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (r s : VertexRay B u) :
    SameEndpointCircuit B hregular r s := by
  have h := eqvGen_rayStep B r s
  induction h with
  | rel r s hrs =>
      exact sameEndpointCircuit_of_rayStep B hregular hrs
  | refl r =>
      exact sameEndpointCircuit_refl B hregular r
  | symm r s _ ih =>
      exact sameEndpointCircuit_symm B hregular ih
  | trans r s t _ _ ih₁ ih₂ =>
      exact sameEndpointCircuit_trans B hregular ih₁ ih₂

/-- Starting from either ray, integer iterates of the oriented successor
visit the sector of every other ray. -/
theorem exists_zpow_sector_eq
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (r s : VertexRay B u) :
    ∃ k : ℤ,
      (((nextPerm B hregular u) ^ k) r).1 = s.1 := by
  rcases sameEndpointCircuit_all B hregular r s with h | h
  · obtain ⟨k, hk⟩ := h
    exact ⟨k, congrArg Sigma.fst hk⟩
  · obtain ⟨k, hk⟩ := h
    refine ⟨k, ?_⟩
    have hs := congrArg Sigma.fst hk
    simpa using hs

/-- Since the endpoint link is finite, nonnegative successor iterates
already visit every sector.  This form is more convenient for finite
unwrapped sums than the integer-power formulation of `SameCycle`. -/
theorem exists_pow_sector_eq
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (r s : VertexRay B u) :
    ∃ k : ℕ,
      (((nextPerm B hregular u) ^ k) r).1 = s.1 := by
  rcases sameEndpointCircuit_all B hregular r s with h | h
  · obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact ⟨k, congrArg Sigma.fst hk⟩
  · obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    refine ⟨k, ?_⟩
    have hs := congrArg Sigma.fst hk
    simpa using hs

/-- The preceding cyclic-sector theorem with the incidence calculation
specialized to the actual polygonal cells. -/
theorem exists_zpow_sector_eq_actual
    (B : RibbonBlueprint G)
    {u : EndpointVertex B} (r s : VertexRay B u) :
    ∃ k : ℤ,
      (((nextPerm B
          (PolygonalEndpointSquareRays.twoRaysPerSector B) u) ^ k) r).1 =
        s.1 :=
  exists_zpow_sector_eq B
    (PolygonalEndpointSquareRays.twoRaysPerSector B) r s

theorem exists_pow_sector_eq_actual
    (B : RibbonBlueprint G)
    {u : EndpointVertex B} (r s : VertexRay B u) :
    ∃ k : ℕ,
      (((nextPerm B
          (PolygonalEndpointSquareRays.twoRaysPerSector B) u) ^ k) r).1 =
        s.1 :=
  exists_pow_sector_eq B
    (PolygonalEndpointSquareRays.twoRaysPerSector B) r s

end PolygonalEndpointCycle
end SdpBounds
