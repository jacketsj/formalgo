import SdpBounds.Proofs.PolygonalEndpointCombinatorics
import SdpBounds.Proofs.PolygonalEndpointIncidence
import SdpBounds.Proofs.PolygonalGlueBounded

/-!
# The finite link at a polygonal endpoint

The local star of an endpoint vertex is encoded without choosing duplicate
side parameterizations.  Its sectors are the distinct raw polygon corners
incident with the vertex.  A `SectorRay` remembers one paired polygon side
ending at a sector.  Crossing that side gives a fixed-point-free involution
on all rays at the vertex and identifies the adjacent sector.

This is the finite combinatorial object from which the cone chart is built.
-/

namespace SdpBounds
namespace PolygonalEndpointLink

open PolygonalSurfaceQuotient
open PolygonalEndpointCombinatorics
open PolygonalGlueClosed

variable {G : Multigraph}

/-- A sector in the star of an endpoint vertex is one distinct incident raw
polygon corner. -/
abbrev Sector
    (B : RibbonBlueprint G) (u : EndpointVertex B) :=
  IncidentRawEndpoint B u

/-- A boundary ray of a sector is an endpoint flag whose raw point is that
sector. -/
abbrev SectorRay
    (B : RibbonBlueprint G) {u : EndpointVertex B}
    (x : Sector B u) :=
  {p : EndpointFlag B // rawPoint B p = x.1}

noncomputable instance sectorRayFintype
    (B : RibbonBlueprint G) {u : EndpointVertex B}
    (x : Sector B u) :
    Fintype (SectorRay B x) :=
  Fintype.ofFinite _

noncomputable instance sectorRayNonempty
    (B : RibbonBlueprint G) {u : EndpointVertex B}
    (x : Sector B u) :
    Nonempty (SectorRay B x) := by
  have hx := x.property.1
  have hx' : x.1 ∈ Set.range (rawPoint B) := by
    simpa only [range_rawPoint B] using hx
  obtain ⟨p, hp⟩ := hx'
  exact ⟨⟨p, hp⟩⟩

/-- All boundary rays incident with one quotient endpoint vertex. -/
abbrev VertexRay
    (B : RibbonBlueprint G) (u : EndpointVertex B) :=
  Σ x : Sector B u, SectorRay B x

noncomputable instance vertexRayFintype
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    Fintype (VertexRay B u) :=
  Fintype.ofFinite _

noncomputable instance vertexRayNonempty
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    Nonempty (VertexRay B u) := by
  let x : Sector B u := Classical.choice inferInstance
  exact ⟨⟨x, Classical.choice (sectorRayNonempty B x)⟩⟩

/-- The sector reached by crossing the glued side represented by a boundary
ray. -/
noncomputable def acrossSector
    (B : RibbonBlueprint G) {u : EndpointVertex B}
    (r : VertexRay B u) :
    Sector B u := by
  let p : EndpointFlag B := r.2.1
  refine ⟨rawPoint B (across B p), ?_, ?_⟩
  · rw [← range_rawPoint]
    exact ⟨across B p, rfl⟩
  · calc
      quotientMap B (rawPoint B (across B p)) =
          quotientPoint B (across B p) := rfl
      _ = quotientPoint B p := quotientPoint_across B p
      _ = quotientMap B r.1.1 := by
        exact congrArg (quotientMap B) r.2.property
      _ = vertexPoint B u := r.1.property.2

/-- Crossing a boundary ray, retaining the endpoint flag on the opposite
raw polygon. -/
noncomputable def acrossRay
    (B : RibbonBlueprint G) {u : EndpointVertex B}
    (r : VertexRay B u) :
    VertexRay B u :=
  ⟨acrossSector B r, ⟨across B r.2.1, rfl⟩⟩

@[simp]
theorem acrossRay_flag
    (B : RibbonBlueprint G) {u : EndpointVertex B}
    (r : VertexRay B u) :
    (acrossRay B r).2.1 = across B r.2.1 :=
  rfl

private theorem vertexRay_ext
    (B : RibbonBlueprint G) {u : EndpointVertex B}
    {r s : VertexRay B u}
    (h : r.2.1 = s.2.1) :
    r = s := by
  rcases r with ⟨x, p⟩
  rcases s with ⟨y, q⟩
  dsimp only at h
  have hxy : x = y := by
    apply Subtype.ext
    exact p.property.symm.trans (h ▸ q.property)
  subst y
  have hpq : p = q := Subtype.ext h
  subst q
  rfl

@[simp]
theorem acrossRay_acrossRay
    (B : RibbonBlueprint G) {u : EndpointVertex B}
    (r : VertexRay B u) :
    acrossRay B (acrossRay B r) = r := by
  apply vertexRay_ext B
  exact across_across B r.2.1

theorem acrossRay_ne
    (B : RibbonBlueprint G) {u : EndpointVertex B}
    (r : VertexRay B u) :
    acrossRay B r ≠ r := by
  intro h
  have hp := congrArg (fun q : VertexRay B u => q.2.1.2.1) h
  change (!r.2.1.2.1 : Bool) = r.2.1.2.1 at hp
  cases r.2.1.2.1 <;> simp at hp

/-- The opposite-side pairing is a fixed-point-free permutation of all
boundary rays at the vertex. -/
noncomputable def acrossPerm
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    Equiv.Perm (VertexRay B u) where
  toFun := acrossRay B
  invFun := acrossRay B
  left_inv := acrossRay_acrossRay B
  right_inv := acrossRay_acrossRay B

theorem acrossPerm_apply
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (r : VertexRay B u) :
    acrossPerm B u r = acrossRay B r :=
  rfl

/-- Adjacency of raw sectors through one glued boundary ray. -/
def Adjacent
    (B : RibbonBlueprint G) {u : EndpointVertex B}
    (x y : Sector B u) : Prop :=
  ∃ p : SectorRay B x,
    acrossSector B ⟨x, p⟩ = y

theorem adjacent_of_ray
    (B : RibbonBlueprint G) {u : EndpointVertex B}
    (r : VertexRay B u) :
    Adjacent B r.1 (acrossSector B r) :=
  ⟨r.2, rfl⟩

theorem adjacent_symm
    (B : RibbonBlueprint G) {u : EndpointVertex B}
    {x y : Sector B u} :
    Adjacent B x y → Adjacent B y x := by
  rintro ⟨p, rfl⟩
  let r : VertexRay B u := ⟨x, p⟩
  refine ⟨(acrossRay B r).2, ?_⟩
  have h := congrArg Sigma.fst (acrossRay_acrossRay B r)
  exact h

/-! ## Endpoint saturation and connectedness of the link -/

/-- Crossing any paired side preserves the property of being a polygon
endpoint.  The substantive direction is that an endpoint cannot occur at
an interior side parameter; this is exactly the exhaustive incidence
theorem in `PolygonalEndpointIncidence`. -/
theorem glueSide_partner_endpoint_iff
    (B : RibbonBlueprint G) (j : GlueIndex B)
    (t : GlueParam B j) (right : Bool) :
    glueSide B j right t ∈ glueEndpointSet B ↔
      glueSide B j (!right) t ∈ glueEndpointSet B := by
  constructor
  · intro hx
    have ht : ¬ IsInteriorParam t := by
      intro ht
      exact
        PolygonalEndpointIncidence.glueSide_interior_not_mem_endpointSet
          B j right t ht hx
    obtain ⟨terminal, rfl⟩ :=
      eq_endpointParam_of_not_interior B j t ht
    exact glueSide_endpoint_mem B j (!right) terminal
  · intro hx
    have ht : ¬ IsInteriorParam t := by
      intro ht
      exact
        PolygonalEndpointIncidence.glueSide_interior_not_mem_endpointSet
          B j (!right) t ht hx
    obtain ⟨terminal, rfl⟩ :=
      eq_endpointParam_of_not_interior B j t ht
    simpa using glueSide_endpoint_mem B j right terminal

/-- The conservative finite exceptional set used to prove Hausdorffness is,
after the full endpoint-incidence computation, precisely the raw polygon
endpoint set. -/
theorem glueExceptionalSet_eq_endpointSet
    (B : RibbonBlueprint G) :
    PolygonalGlueBounded.glueExceptionalSet B = glueEndpointSet B := by
  apply Set.Subset.antisymm
  · rintro x (hx | hx)
    · exact hx
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
      obtain ⟨right, hright⟩ := Set.mem_iUnion.mp hj
      obtain ⟨t, ht, rfl⟩ := hright
      exact (glueSide_partner_endpoint_iff B j t right).mp ht
  · exact fun _ hx => Or.inl hx

/-- A generating polygon gluing preserves endpoint membership. -/
theorem elementaryGlue_preserves_endpointSet
    (B : RibbonBlueprint G) {x y : RawCell B}
    (h : ElementaryGlue B x y) :
    x ∈ glueEndpointSet B ↔ y ∈ glueEndpointSet B := by
  obtain ⟨j, t, rfl, rfl⟩ :=
    (elementaryGlue_iff_exists_index B).mp h
  simpa [glueSide] using
    (glueSide_partner_endpoint_iff B j t false)

/-- A symmetric elementary gluing between endpoint sectors is exactly one
of the ray adjacencies defined above. -/
theorem adjacent_iff_symmStep
    (B : RibbonBlueprint G) {u : EndpointVertex B}
    (x y : Sector B u) :
    Adjacent B x y ↔
      ClosedRelationQuotient.SymmStep
        (ElementaryGlue B) x.1 y.1 := by
  constructor
  · rintro ⟨p, hp⟩
    have hstep :
        ClosedRelationQuotient.SymmStep
          (ElementaryGlue B)
          (rawPoint B p.1)
          (rawPoint B (across B p.1)) := by
      apply (PolygonalGlueBounded.symmStep_iff_exists_glueSide B).mpr
      exact ⟨p.1.1, glueEndpointParam B p.1.1 p.1.2.2,
        p.1.2.1, rfl, rfl⟩
    have hx : rawPoint B p.1 = x.1 := p.property
    have hy : rawPoint B (across B p.1) = y.1 := by
      have hfirst := congrArg Subtype.val hp
      change rawPoint B (across B p.1) = y.1 at hfirst
      exact hfirst
    simpa only [hx, hy] using hstep
  · intro hstep
    obtain ⟨j, t, right, hx, hy⟩ :=
      (PolygonalGlueBounded.symmStep_iff_exists_glueSide B).mp hstep
    have ht : ¬ IsInteriorParam t := by
      intro ht
      exact
        PolygonalEndpointIncidence.glueSide_interior_not_mem_endpointSet
          B j right t ht (hx ▸ x.property.1)
    obtain ⟨terminal, rfl⟩ :=
      eq_endpointParam_of_not_interior B j t ht
    let p : EndpointFlag B := (j, right, terminal)
    have hp : rawPoint B p = x.1 := hx.symm
    refine ⟨⟨p, hp⟩, ?_⟩
    apply Subtype.ext
    exact hy.symm

private theorem eqvGen_mem_iff
    {α : Type*} {r : α → α → Prop} {E : Set α}
    (hpres : ∀ {x y}, r x y → (x ∈ E ↔ y ∈ E)) :
    ∀ {x y}, Relation.EqvGen r x y → (x ∈ E ↔ y ∈ E) := by
  intro x y hxy
  induction hxy with
  | rel x y hxy => exact hpres hxy
  | refl => exact Iff.rfl
  | symm x y hxy ih => exact ih.symm
  | trans x y z hxy hyz ihxy ihyz => exact ihxy.trans ihyz

/-- Endpoint membership is invariant under the complete equivalence
closure, not just under one generating gluing. -/
theorem eqvGen_preserves_endpointSet
    (B : RibbonBlueprint G) {x y : RawCell B}
    (h : Relation.EqvGen (ElementaryGlue B) x y) :
    x ∈ glueEndpointSet B ↔ y ∈ glueEndpointSet B :=
  eqvGen_mem_iff
    (fun hxy => elementaryGlue_preserves_endpointSet B hxy) h

private theorem eqvGen_subtype
    {α : Type*} {r : α → α → Prop} {E : Set α}
    (hpres : ∀ {x y}, r x y → (x ∈ E ↔ y ∈ E))
    {x y : α} (h : Relation.EqvGen r x y)
    (hx : x ∈ E) :
    Relation.EqvGen
      (fun a b : E => r a.1 b.1)
      ⟨x, hx⟩
      ⟨y, (eqvGen_mem_iff hpres h).mp hx⟩ := by
  induction h with
  | rel x y hxy =>
      exact Relation.EqvGen.rel _ _ hxy
  | refl x =>
      exact Relation.EqvGen.refl _
  | symm x y hxy ih =>
      have hyx := eqvGen_mem_iff hpres hxy
      have hx' : x ∈ E := hyx.mpr hx
      exact Relation.EqvGen.symm _ _ (ih hx')
  | trans x y z hxy hyz ihxy ihyz =>
      have hy : y ∈ E := (eqvGen_mem_iff hpres hxy).mp hx
      exact Relation.EqvGen.trans _ _ _ (ihxy hx) (ihyz hy)

/-- The sector graph at a quotient endpoint is connected.  This is derived
from equality in the actual polygonal quotient: every quotient equivalence
chain stays in the endpoint set and every elementary step crosses a ray. -/
theorem eqvGen_adjacent
    (B : RibbonBlueprint G) {u : EndpointVertex B}
    (x y : Sector B u) :
    Relation.EqvGen (Adjacent B) x y := by
  let E : Set (RawCell B) :=
    {z | z ∈ glueEndpointSet B ∧
      quotientMap B z = vertexPoint B u}
  have hpres :
      ∀ {a b : RawCell B}, ElementaryGlue B a b →
        (a ∈ E ↔ b ∈ E) := by
    intro a b hab
    have hend := elementaryGlue_preserves_endpointSet B hab
    have hquot :
        quotientMap B a = quotientMap B b :=
      @Quotient.sound _ (SurfaceSetoid B) a b
        (Relation.EqvGen.rel _ _ hab)
    simp only [E, Set.mem_setOf_eq]
    constructor
    · rintro ⟨ha, haq⟩
      exact ⟨hend.mp ha, hquot.symm.trans haq⟩
    · rintro ⟨hb, hbq⟩
      exact ⟨hend.mpr hb, hquot.trans hbq⟩
  have hquot : quotientMap B x.1 = quotientMap B y.1 :=
    x.property.2.trans y.property.2.symm
  have hraw :
      Relation.EqvGen (ElementaryGlue B) x.1 y.1 :=
    Quotient.exact hquot
  have hxE : x.1 ∈ E := x.property
  have hsub :=
    eqvGen_subtype hpres hraw hxE
  have hxy :
      (⟨x.1, hxE⟩ : E) = x := by
    apply Subtype.ext
    rfl
  have hyE : y.1 ∈ E := y.property
  have hyy :
      (⟨y.1, by
        exact (show y.1 ∈ E from hyE)⟩ : E) = y := by
    apply Subtype.ext
    rfl
  rw [hxy, hyy] at hsub
  exact Relation.EqvGen.mono
    (fun a b hab =>
      (adjacent_iff_symmStep B a b).mpr (Or.inl hab))
    hsub

/-- One elementary move in the full ray link either turns inside the same
raw polygon sector or crosses the paired polygon side. -/
def RayStep
    (B : RibbonBlueprint G) {u : EndpointVertex B}
    (r s : VertexRay B u) : Prop :=
  r.1 = s.1 ∨ s = acrossRay B r

theorem rayStep_symm
    (B : RibbonBlueprint G) {u : EndpointVertex B}
    {r s : VertexRay B u} :
    RayStep B r s → RayStep B s r := by
  rintro (hsector | hacross)
  · exact Or.inl hsector.symm
  · right
    subst s
    exact (acrossRay_acrossRay B r).symm

private theorem eqvGen_rayStep_of_adjacent
    (B : RibbonBlueprint G) {u : EndpointVertex B}
    {x y : Sector B u}
    (hxy : Adjacent B x y)
    (r : SectorRay B x) (s : SectorRay B y) :
    Relation.EqvGen (RayStep B)
      (⟨x, r⟩ : VertexRay B u) ⟨y, s⟩ := by
  obtain ⟨p, hp⟩ := hxy
  let a : VertexRay B u := ⟨x, p⟩
  have h₁ :
      Relation.EqvGen (RayStep B)
        (⟨x, r⟩ : VertexRay B u) a :=
    Relation.EqvGen.rel _ _ (Or.inl rfl)
  have h₂ :
      Relation.EqvGen (RayStep B) a (acrossRay B a) :=
    Relation.EqvGen.rel _ _ (Or.inr rfl)
  have hsector : (acrossRay B a).1 = y := hp
  have h₃ :
      Relation.EqvGen (RayStep B)
        (acrossRay B a) (⟨y, s⟩ : VertexRay B u) :=
    Relation.EqvGen.rel _ _ (Or.inl hsector)
  exact Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.trans _ _ _ h₁ h₂) h₃

private theorem eqvGen_rayStep_of_eqvGen_adjacent
    (B : RibbonBlueprint G) {u : EndpointVertex B}
    {x y : Sector B u}
    (hxy : Relation.EqvGen (Adjacent B) x y) :
    ∀ (r : SectorRay B x) (s : SectorRay B y),
      Relation.EqvGen (RayStep B)
        (⟨x, r⟩ : VertexRay B u) ⟨y, s⟩ := by
  induction hxy with
  | rel x y hxy =>
      exact eqvGen_rayStep_of_adjacent B hxy
  | refl x =>
      intro r s
      exact Relation.EqvGen.rel _ _ (Or.inl rfl)
  | symm x y hxy ih =>
      intro r s
      exact Relation.EqvGen.symm _ _ (ih s r)
  | trans x y z hxy hyz ihxy ihyz =>
      intro r s
      let q : SectorRay B y :=
        Classical.choice (sectorRayNonempty B y)
      exact Relation.EqvGen.trans _ _ _
        (ihxy r q) (ihyz q s)

/-- The complete finite ray link at every quotient endpoint is connected.
This is the precise finite connectivity input for cyclic development of a
cone neighborhood. -/
theorem eqvGen_rayStep
    (B : RibbonBlueprint G) {u : EndpointVertex B}
    (r s : VertexRay B u) :
    Relation.EqvGen (RayStep B) r s := by
  exact eqvGen_rayStep_of_eqvGen_adjacent B
    (eqvGen_adjacent B r.1 s.1) r.2 s.2

/-! ## The canonical turn when every polygon corner has two rays -/

/-- The local regularity statement to be discharged by the raw polygon
incidence calculation: every raw polygon corner has exactly its two
boundary rays. -/
def TwoRaysPerSector
    (B : RibbonBlueprint G) : Prop :=
  ∀ (u : EndpointVertex B) (x : Sector B u),
    Fintype.card (SectorRay B x) = 2

/-- The unique boundary ray of a two-ray sector distinct from the supplied
ray. -/
noncomputable def otherSectorRay
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (x : Sector B u)
    (p : SectorRay B x) :
    SectorRay B x :=
  Classical.choose <|
    (Nat.card_eq_two_iff' p).mp <| by
      simpa only [Nat.card_eq_fintype_card] using hregular u x

theorem otherSectorRay_ne
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (x : Sector B u)
    (p : SectorRay B x) :
    otherSectorRay B hregular x p ≠ p :=
  (Classical.choose_spec <|
    (Nat.card_eq_two_iff' p).mp <| by
      simpa only [Nat.card_eq_fintype_card] using hregular u x).1

theorem eq_otherSectorRay_of_ne
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (x : Sector B u)
    (p q : SectorRay B x) (hq : q ≠ p) :
    q = otherSectorRay B hregular x p := by
  exact (Classical.choose_spec <|
    (Nat.card_eq_two_iff' p).mp <| by
      simpa only [Nat.card_eq_fintype_card] using hregular u x).2 q hq

@[simp]
theorem otherSectorRay_otherSectorRay
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (x : Sector B u)
    (p : SectorRay B x) :
    otherSectorRay B hregular x
        (otherSectorRay B hregular x p) = p := by
  exact (eq_otherSectorRay_of_ne B hregular x
    (otherSectorRay B hregular x p) p
    (Ne.symm (otherSectorRay_ne B hregular x p))).symm

/-- Turning around the raw polygon corner keeps the sector and selects its
other boundary ray. -/
noncomputable def turnRay
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (r : VertexRay B u) :
    VertexRay B u :=
  ⟨r.1, otherSectorRay B hregular r.1 r.2⟩

@[simp]
theorem turnRay_sector
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (r : VertexRay B u) :
    (turnRay B hregular r).1 = r.1 :=
  rfl

theorem turnRay_ne
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (r : VertexRay B u) :
    turnRay B hregular r ≠ r := by
  intro h
  have hp := congrArg (fun q : VertexRay B u => q.2.1) h
  change (otherSectorRay B hregular r.1 r.2).1 = r.2.1 at hp
  exact otherSectorRay_ne B hregular r.1 r.2 (Subtype.ext hp)

@[simp]
theorem turnRay_turnRay
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (r : VertexRay B u) :
    turnRay B hregular (turnRay B hregular r) = r := by
  apply vertexRay_ext B
  exact congrArg Subtype.val
    (otherSectorRay_otherSectorRay B hregular r.1 r.2)

/-- In a regular sector, equality of sectors is generated by the turn
involution. -/
theorem same_sector_eq_or_turn
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (r s : VertexRay B u)
    (hsector : r.1 = s.1) :
    s = r ∨ s = turnRay B hregular r := by
  rcases r with ⟨x, p⟩
  rcases s with ⟨y, q⟩
  dsimp only at hsector
  subst y
  by_cases h : q = p
  · left
    subst q
    rfl
  · right
    apply vertexRay_ext B
    exact congrArg Subtype.val
      (eq_otherSectorRay_of_ne B hregular x p q h)

/-- The orientation-compatible successor on rays: first cross the glued
side, then turn to the other side of the newly reached polygon sector. -/
noncomputable def nextRay
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (r : VertexRay B u) :
    VertexRay B u :=
  turnRay B hregular (acrossRay B r)

/-- The inverse successor turns first and then crosses. -/
noncomputable def previousRay
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (r : VertexRay B u) :
    VertexRay B u :=
  acrossRay B (turnRay B hregular r)

@[simp]
theorem previousRay_nextRay
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (r : VertexRay B u) :
    previousRay B hregular (nextRay B hregular r) = r := by
  unfold previousRay nextRay
  rw [turnRay_turnRay, acrossRay_acrossRay]

@[simp]
theorem nextRay_previousRay
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (r : VertexRay B u) :
    nextRay B hregular (previousRay B hregular r) = r := by
  unfold previousRay nextRay
  rw [acrossRay_acrossRay, turnRay_turnRay]

/-- The cyclic successor as a permutation. -/
noncomputable def nextPerm
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    (u : EndpointVertex B) :
    Equiv.Perm (VertexRay B u) where
  toFun := nextRay B hregular
  invFun := previousRay B hregular
  left_inv := previousRay_nextRay B hregular
  right_inv := nextRay_previousRay B hregular

end PolygonalEndpointLink
end SdpBounds
