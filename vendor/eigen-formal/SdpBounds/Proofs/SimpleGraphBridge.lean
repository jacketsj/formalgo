import SdpBounds.Definitions
import SdpBounds.Proofs.GenusBounds

/-!
# Bridge from the public `SimpleGraph` statement to the edge-indexed proof

The analytic proof is naturally indexed by edges.  This file alone translates
mathlib's `SimpleGraph` representation into that internal representation and
then transfers the proved bounds back to the public definitions.
-/

open scoped BigOperators

namespace SdpBounds
namespace SimpleGraphBridge

open Multigraph

variable {V : Type} [Fintype V]

/-- The internal edge-indexed presentation of a mathlib simple graph. -/
noncomputable def internalGraph (G : SimpleGraph V) : Multigraph where
  Vertex := V
  Edge := G.edgeSet
  vertexFintype := inferInstance
  edgeFintype := Fintype.ofFinite _
  vertexDecidableEq := Classical.decEq V
  edgeDecidableEq := Classical.decEq G.edgeSet
  source e := e.1.out.1
  target e := e.1.out.2
  loopless e := by
    have he : G.Adj e.1.out.1 e.1.out.2 := by
      rw [← SimpleGraph.mem_edgeSet]
      simpa only [e.1.out_eq] using e.2
    exact he.ne

theorem edge_adj (G : SimpleGraph V) (e : (internalGraph G).Edge) :
    G.Adj ((internalGraph G).source e) ((internalGraph G).target e) := by
  rw [← SimpleGraph.mem_edgeSet]
  simpa only [internalGraph, e.1.out_eq] using e.2

theorem feasible_iff (G : SimpleGraph V)
    (f : V → EuclideanSpace ℝ (Fin (Fintype.card V))) (y : V → ℝ) :
    ((∀ v, 0 ≤ y v) ∧
      (∑ v, f v) = 0 ∧
      (∑ v, ‖f v‖ ^ 2) = 1 ∧
      ∀ ⦃u v⦄, G.Adj u v → ‖f u - f v‖ ^ 2 ≤ y u + y v) ↔
        (internalGraph G).Feasible f y := by
  constructor
  · rintro ⟨hy, hcenter, hnorm, hedge⟩
    exact ⟨hy, hcenter, hnorm, fun e => hedge (edge_adj G e)⟩
  · rintro ⟨hy, hcenter, hnorm, hedge⟩
    refine ⟨hy, hcenter, hnorm, ?_⟩
    intro u v huv
    let e : (internalGraph G).Edge :=
      ⟨s(u, v), huv⟩
    have hout :
        (e.1.out.1 = u ∧ e.1.out.2 = v) ∨
          (e.1.out.1 = v ∧ e.1.out.2 = u) := by
      apply Sym2.eq_iff.mp
      exact e.1.out_eq.trans rfl
    rcases hout with h | h
    · have hh : ‖f e.1.out.1 - f e.1.out.2‖ ^ 2 ≤ y e.1.out.1 + y e.1.out.2 := hedge e
      rwa [h.1, h.2] at hh
    · have hh : ‖f e.1.out.1 - f e.1.out.2‖ ^ 2 ≤ y e.1.out.1 + y e.1.out.2 := hedge e
      rw [h.1, h.2] at hh
      rw [show f v - f u = -(f u - f v) by abel, norm_neg] at hh
      simpa [add_comm] using hh

/-- Identify the two edge ends used internally with mathlib's oriented
edges. -/
noncomputable def dartToSimpleDart (G : SimpleGraph V) :
    (internalGraph G).Dart → G.Dart
  | (e, false) =>
      ⟨(e.1.out.1, e.1.out.2), edge_adj G e⟩
  | (e, true) =>
      ⟨(e.1.out.2, e.1.out.1), (edge_adj G e).symm⟩

@[simp] theorem dartToSimpleDart_fst (G : SimpleGraph V)
    (d : (internalGraph G).Dart) :
    (dartToSimpleDart G d).fst = (internalGraph G).dartVertex d := by
  rcases d with ⟨e, b⟩
  cases b <;> rfl

@[simp] theorem dartToSimpleDart_edge (G : SimpleGraph V)
    (d : (internalGraph G).Dart) :
    (dartToSimpleDart G d).edge = d.1.1 := by
  rcases d with ⟨e, b⟩
  cases b
  · exact e.1.out_eq
  · exact (SimpleGraph.Dart.edge_symm
      (dartToSimpleDart G (e, false))).trans e.1.out_eq

@[simp] theorem dartToSimpleDart_reverse (G : SimpleGraph V)
    (d : (internalGraph G).Dart) :
    dartToSimpleDart G ((internalGraph G).reverseDart d) =
      (dartToSimpleDart G d).symm := by
  rcases d with ⟨e, b⟩
  cases b <;> rfl

theorem dartToSimpleDart_injective (G : SimpleGraph V) :
    Function.Injective (dartToSimpleDart G) := by
  rintro ⟨e, b⟩ ⟨e', b'⟩ h
  have he : e = e' := by
    apply Subtype.ext
    simpa using congrArg SimpleGraph.Dart.edge h
  subst e'
  cases b <;> cases b'
  · rfl
  · exact False.elim ((dartToSimpleDart G (e, false)).symm_ne h.symm)
  · exact False.elim ((dartToSimpleDart G (e, false)).symm_ne h)
  · rfl

theorem dartToSimpleDart_surjective (G : SimpleGraph V) :
    Function.Surjective (dartToSimpleDart G) := by
  intro d
  let e : (internalGraph G).Edge := ⟨d.edge, d.edge_mem⟩
  have hedge : (dartToSimpleDart G (e, false)).edge = d.edge := by
    simp [e]
  rcases (SimpleGraph.dart_edge_eq_iff
    (dartToSimpleDart G (e, false)) d).mp hedge with h | h
  · exact ⟨(e, false), h⟩
  · exact ⟨(e, true), congrArg SimpleGraph.Dart.symm h⟩

/-- Equivalence between the internal and mathlib dart types. -/
noncomputable def dartEquiv (G : SimpleGraph V) :
    (internalGraph G).Dart ≃ G.Dart :=
  Equiv.ofBijective (dartToSimpleDart G)
    ⟨dartToSimpleDart_injective G, dartToSimpleDart_surjective G⟩

@[simp] theorem dartEquiv_apply (G : SimpleGraph V)
    (d : (internalGraph G).Dart) :
    dartEquiv G d = dartToSimpleDart G d := rfl

@[simp] theorem dartEquiv_fst (G : SimpleGraph V)
    (d : (internalGraph G).Dart) :
    (dartEquiv G d).fst = (internalGraph G).dartVertex d := by
  exact dartToSimpleDart_fst G d

@[simp] theorem dartEquiv_reverse (G : SimpleGraph V)
    (d : (internalGraph G).Dart) :
    dartEquiv G ((internalGraph G).reverseDart d) =
      (dartEquiv G d).symm := by
  exact dartToSimpleDart_reverse G d

private theorem zpow_apply_congr
    {α β : Type*} (D : α ≃ β)
    (q : Equiv.Perm α) (p : Equiv.Perm β)
    (hstep : ∀ x, D (q x) = p (D x)) :
    ∀ (k : ℤ) (x : α), D ((q ^ k) x) = (p ^ k) (D x) := by
  intro k
  cases k with
  | ofNat n =>
      induction n with
      | zero => simp
      | succ n ih =>
          intro x
          change D ((q ^ n) (q x)) = (p ^ n) (p (D x))
          have ihn (z : α) : D ((q ^ n) z) = (p ^ n) (D z) := by
            simpa using ih z
          rw [ihn, hstep]
  | negSucc n =>
      have hinv : ∀ x, D (q.symm x) = p.symm (D x) := by
        intro x
        apply p.injective
        simpa using (hstep (q.symm x)).symm
      induction n with
      | zero =>
          intro x
          change D (q.symm x) = p.symm (D x)
          exact hinv x
      | succ n ih =>
          intro x
          change
            D (((q.symm) ^ (n + 1)) (q.symm x)) =
              ((p.symm) ^ (n + 1)) (p.symm (D x))
          have ihn (z : α) :
              D (((q.symm) ^ (n + 1)) z) =
                ((p.symm) ^ (n + 1)) (D z) := by
            have hiz := ih z
            change D ((q ^ (n + 1))⁻¹ z) = (p ^ (n + 1))⁻¹ (D z) at hiz
            rwa [← inv_pow, ← inv_pow] at hiz
          rw [ihn, hinv]

private theorem sameCycle_congr_equiv
    {α β : Type*} (D : α ≃ β)
    (q : Equiv.Perm α) (p : Equiv.Perm β)
    (hstep : ∀ x, D (q x) = p (D x)) (x y : α) :
    q.SameCycle x y ↔ p.SameCycle (D x) (D y) := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← zpow_apply_congr D q p hstep k x, hk]
  · rintro ⟨k, hk⟩
    refine ⟨k, D.injective ?_⟩
    rw [zpow_apply_congr D q p hstep k x, hk]

/-- Transport a public rotation to the internal dart representation. -/
noncomputable def internalRotation {G : SimpleGraph V}
    (R : RotationSystem G) : Equiv.Perm (internalGraph G).Dart :=
  (dartEquiv G).symm.permCongr R.rotation

@[simp] theorem dartEquiv_internalRotation {G : SimpleGraph V}
    (R : RotationSystem G) (d : (internalGraph G).Dart) :
    dartEquiv G (internalRotation R d) = R.rotation (dartEquiv G d) := by
  simp [internalRotation]

theorem internalRotation_vertex {G : SimpleGraph V}
    (R : RotationSystem G) (d : (internalGraph G).Dart) :
    (internalGraph G).dartVertex (internalRotation R d) =
      (internalGraph G).dartVertex d := by
  rw [← dartEquiv_fst G (internalRotation R d),
    dartEquiv_internalRotation, R.stays_at_vertex, dartEquiv_fst]

theorem internalRotation_cyclic {G : SimpleGraph V}
    (R : RotationSystem G) (d e : (internalGraph G).Dart)
    (h : (internalGraph G).dartVertex d =
      (internalGraph G).dartVertex e) :
    (internalRotation R).SameCycle d e := by
  apply (sameCycle_congr_equiv (dartEquiv G) (internalRotation R)
    R.rotation (dartEquiv_internalRotation R) d e).mpr
  apply R.one_vertex_cycle
  rw [dartEquiv_fst, dartEquiv_fst]
  exact h

noncomputable def internalFacePermutation {G : SimpleGraph V}
    (R : RotationSystem G) : Equiv.Perm (internalGraph G).Dart :=
  (internalGraph G).reverseDart.trans (internalRotation R).symm

private theorem dartEquiv_internalRotation_symm {G : SimpleGraph V}
    (R : RotationSystem G) (d : (internalGraph G).Dart) :
    dartEquiv G ((internalRotation R).symm d) =
      R.rotation.symm (dartEquiv G d) := by
  apply R.rotation.injective
  rw [R.rotation.apply_symm_apply]
  simpa using (dartEquiv_internalRotation R ((internalRotation R).symm d)).symm

private theorem dartEquiv_internalFacePermutation {G : SimpleGraph V}
    (R : RotationSystem G) (d : (internalGraph G).Dart) :
    dartEquiv G (internalFacePermutation R d) =
      R.nextAroundFace (dartEquiv G d) := by
  rw [internalFacePermutation, Equiv.trans_apply,
    dartEquiv_internalRotation_symm, dartEquiv_reverse]
  rfl

theorem internalFace_sameCycle_iff {G : SimpleGraph V}
    (R : RotationSystem G) (d e : (internalGraph G).Dart) :
    (internalFacePermutation R).SameCycle d e ↔
      R.nextAroundFace.SameCycle (dartEquiv G d) (dartEquiv G e) :=
  sameCycle_congr_equiv (dartEquiv G)
    (internalFacePermutation R)
    R.nextAroundFace (dartEquiv_internalFacePermutation R) d e

theorem adjacent_iff (G : SimpleGraph V) (u v : V) :
    (internalGraph G).Adjacent u v ↔ G.Adj u v := by
  constructor
  · rintro ⟨e, h | h⟩
    · simpa [h.1, h.2] using edge_adj G e
    · simpa [h.1, h.2] using (edge_adj G e).symm
  · intro huv
    let e : (internalGraph G).Edge :=
      ⟨s(u, v), huv⟩
    have hout :
        (e.1.out.1 = u ∧ e.1.out.2 = v) ∨
          (e.1.out.1 = v ∧ e.1.out.2 = u) := by
      apply Sym2.eq_iff.mp
      exact e.1.out_eq.trans rfl
    rcases hout with h | h
    · exact ⟨e, Or.inl ⟨h.1, h.2⟩⟩
    · exact ⟨e, Or.inr ⟨h.1, h.2⟩⟩

theorem reachable_iff (G : SimpleGraph V) (u v : V) :
    (internalGraph G).Reachable u v ↔ G.Reachable u v := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  constructor
  · exact fun h => h.mono fun _ _ => (adjacent_iff G _ _).mp
  · exact fun h => h.mono fun _ _ => (adjacent_iff G _ _).mpr

theorem isolated_iff (G : SimpleGraph V) (v : V) :
    (internalGraph G).IsIsolated v ↔ G.IsIsolated v := by
  constructor
  · intro h w hvw
    let d : G.Dart := ⟨(v, w), hvw⟩
    let q : (internalGraph G).Dart := (dartEquiv G).symm d
    have hq : (internalGraph G).dartVertex q = v := by
      rw [← dartEquiv_fst]
      simp [q, d]
    exact h q hq
  · intro h d hd
    apply h (dartEquiv G d).snd
    rw [← hd, ← dartEquiv_fst]
    exact (dartEquiv G d).adj

/-- The isolated vertices are identical in the public and internal graph
presentations. -/
noncomputable def isolatedEquiv (G : SimpleGraph V) :
    {v : (internalGraph G).Vertex // (internalGraph G).IsIsolated v} ≃
      {v : V // G.IsIsolated v} :=
  Equiv.subtypeEquivRight (isolated_iff G)

/-- A public rotation-system certificate gives the internal certificate used
by the geometric construction. -/
noncomputable def internalRotationSystem {G : SimpleGraph V}
    (R : RotationSystem G) (h : ℕ)
    (heuler :
      (Fintype.card V : ℤ) - Nat.card G.edgeSet + R.numberOfFaces =
        2 * Nat.card G.ConnectedComponent - 2 * h) :
    (internalGraph G).RotationSystem := by
  let faceOf : (internalGraph G).Dart → R.Face :=
    fun d => Quotient.mk
      (Equiv.Perm.SameCycle.setoid R.nextAroundFace) (dartEquiv G d)
  letI : DecidableRel G.Adj := Classical.decRel G.Adj
  letI : Fintype G.edgeSet := (internalGraph G).edgeFintype
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  letI : DecidableEq G.ConnectedComponent := Classical.decEq _
  letI : Fintype R.Face := Fintype.ofFinite _
  letI : DecidableEq R.Face := Classical.decEq _
  letI : Fintype {v : V // G.IsIsolated v} := Fintype.ofFinite _
  refine
    { rotation := internalRotation R
      rotation_vertex := internalRotation_vertex R
      rotation_cyclic := internalRotation_cyclic R
      Component := G.ConnectedComponent
      componentFintype := inferInstance
      componentDecidableEq := inferInstance
      componentOf := G.connectedComponentMk
      component_surjective := ?_
      component_sound := fun e =>
        SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
          (edge_adj G e)
      component_complete := ?_
      Face := R.Face
      faceFintype := inferInstance
      faceDecidableEq := inferInstance
      faceOf := faceOf
      face_surjective := ?_
      face_step := ?_
      face_complete := ?_
      genus := h
      euler := ?_ }
  · intro c
    exact Quot.exists_rep c
  · intro u v huv
    apply (reachable_iff G u v).mpr
    exact SimpleGraph.ConnectedComponent.exact huv
  · intro f
    refine Quotient.inductionOn f ?_
    intro d
    refine ⟨(dartEquiv G).symm d, ?_⟩
    change
      Quotient.mk (Equiv.Perm.SameCycle.setoid R.nextAroundFace)
          (dartEquiv G ((dartEquiv G).symm d)) =
        Quotient.mk (Equiv.Perm.SameCycle.setoid R.nextAroundFace) d
    exact congrArg
      (Quotient.mk (Equiv.Perm.SameCycle.setoid R.nextAroundFace))
      ((dartEquiv G).apply_symm_apply d)
  · intro d
    change
      Quotient.mk (Equiv.Perm.SameCycle.setoid R.nextAroundFace)
          (dartEquiv G (internalFacePermutation R d)) =
        Quotient.mk (Equiv.Perm.SameCycle.setoid R.nextAroundFace)
          (dartEquiv G d)
    apply Quotient.sound
    apply Equiv.Perm.SameCycle.symm
    refine ⟨1, ?_⟩
    simpa [faceOf] using (dartEquiv_internalFacePermutation R d).symm
  · intro d e hde
    apply (internalFace_sameCycle_iff R d e).mpr
    change
      Quotient.mk (Equiv.Perm.SameCycle.setoid R.nextAroundFace)
          (dartEquiv G d) =
        Quotient.mk (Equiv.Perm.SameCycle.setoid R.nextAroundFace)
          (dartEquiv G e) at hde
    exact Quotient.exact hde
  · unfold Multigraph.isolatedCount
    rw [Fintype.card_congr (isolatedEquiv G)]
    unfold RotationSystem.numberOfFaces at heuler
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at heuler
    rw [Nat.cast_add] at heuler
    exact heuler

theorem embeddable_internal {G : SimpleGraph V} {g : ℕ}
    (hG : OrientableGenusAtMost G g) :
    (internalGraph G).EmbeddableInOrientableGenus g := by
  obtain ⟨R, h, hhg, heuler⟩ := hG
  exact ⟨internalRotationSystem R h heuler, hhg⟩

/-! ## Returning an internal rotation certificate to `SimpleGraph` -/

/-- Transport an internal dart rotation back to mathlib's oriented-edge
representation. -/
noncomputable def simpleRotation {G : SimpleGraph V}
    (R : (internalGraph G).RotationSystem) : RotationSystem G where
  rotation := (dartEquiv G).permCongr R.rotation
  stays_at_vertex := by
    intro d
    let q := (dartEquiv G).symm d
    change (dartEquiv G (R.rotation q)).fst = d.fst
    rw [dartEquiv_fst, R.rotation_vertex, ← dartEquiv_fst]
    simp only [q, Equiv.apply_symm_apply]
  one_vertex_cycle := by
    intro d e hde
    let q := (dartEquiv G).symm d
    let r := (dartEquiv G).symm e
    have hvertex : (internalGraph G).dartVertex q =
        (internalGraph G).dartVertex r := by
      rw [← dartEquiv_fst, ← dartEquiv_fst]
      dsimp only [q, r]
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hde
    have hcycle := R.rotation_cyclic q r hvertex
    simpa only [q, r, Equiv.apply_symm_apply] using
      (sameCycle_congr_equiv (dartEquiv G) R.rotation
      ((dartEquiv G).permCongr R.rotation)
      (fun x => by
        change dartEquiv G (R.rotation x) =
          dartEquiv G (R.rotation ((dartEquiv G).symm (dartEquiv G x)))
        rw [Equiv.symm_apply_apply]) q r).mp hcycle

@[simp] theorem simpleRotation_apply {G : SimpleGraph V}
    (R : (internalGraph G).RotationSystem)
    (d : (internalGraph G).Dart) :
    (simpleRotation R).rotation (dartEquiv G d) =
      dartEquiv G (R.rotation d) := by
  change dartEquiv G
      (R.rotation ((dartEquiv G).symm (dartEquiv G d))) = _
  rw [Equiv.symm_apply_apply]

private theorem simpleRotation_symm_apply {G : SimpleGraph V}
    (R : (internalGraph G).RotationSystem)
    (d : (internalGraph G).Dart) :
    (simpleRotation R).rotation.symm (dartEquiv G d) =
      dartEquiv G (R.rotation.symm d) := by
  apply (simpleRotation R).rotation.injective
  rw [(simpleRotation R).rotation.apply_symm_apply,
    simpleRotation_apply, R.rotation.apply_symm_apply]

private theorem simpleFace_step {G : SimpleGraph V}
    (R : (internalGraph G).RotationSystem)
    (d : (internalGraph G).Dart) :
    (simpleRotation R).nextAroundFace (dartEquiv G d) =
      dartEquiv G ((internalGraph G).reverseDart.trans R.rotation.symm d) := by
  rw [RotationSystem.nextAroundFace, Equiv.trans_apply]
  have hrev : reverseDart G (dartEquiv G d) =
      dartEquiv G ((internalGraph G).reverseDart d) :=
    (dartEquiv_reverse G d).symm
  rw [hrev, simpleRotation_symm_apply]
  rfl

private theorem faceOf_reverseRotation {G : SimpleGraph V}
    (R : (internalGraph G).RotationSystem)
    (d : (internalGraph G).Dart) :
    R.faceOf ((internalGraph G).reverseDart.trans R.rotation.symm d) =
      R.faceOf d :=
  R.face_step d

private theorem faceOf_reverseRotation_symm {G : SimpleGraph V}
    (R : (internalGraph G).RotationSystem)
    (d : (internalGraph G).Dart) :
    R.faceOf (((internalGraph G).reverseDart.trans R.rotation.symm).symm d) =
      R.faceOf d := by
  symm
  simpa using R.face_step
    (((internalGraph G).reverseDart.trans R.rotation.symm).symm d)

private theorem faceOf_zpow_reverseRotation {G : SimpleGraph V}
    (R : (internalGraph G).RotationSystem) :
    ∀ (k : ℤ) (d : (internalGraph G).Dart),
      R.faceOf
          ((((internalGraph G).reverseDart.trans R.rotation.symm) ^ k) d) =
        R.faceOf d := by
  intro k
  let p := (internalGraph G).reverseDart.trans R.rotation.symm
  refine Int.induction_on k (by intro d; simp) ?_ ?_
  · intro n ih d
    change R.faceOf (((p ^ (n : ℤ)) (p d))) = R.faceOf d
    rw [ih, faceOf_reverseRotation]
  · intro n ih d
    change R.faceOf ((p ^ (-(n : ℤ) - 1)) d) = R.faceOf d
    rw [zpow_sub_one]
    change R.faceOf ((p ^ (-(n : ℤ))) (p.symm d)) = R.faceOf d
    rw [ih, faceOf_reverseRotation_symm]

/-- The face orbits of the transported simple rotation are exactly the face
labels in the internal certificate. -/
noncomputable def simpleFaceEquiv {G : SimpleGraph V}
    (R : (internalGraph G).RotationSystem) :
    (simpleRotation R).Face ≃ R.Face := by
  let toFace : (simpleRotation R).Face → R.Face := fun f =>
    Quotient.liftOn f (fun d => R.faceOf ((dartEquiv G).symm d)) (by
      intro d e hde
      rcases hde with ⟨k, hk⟩
      let q := (dartEquiv G).symm d
      let r := (dartEquiv G).symm e
      have hconj :
          ((dartEquiv G).symm
            (((simpleRotation R).nextAroundFace ^ k) d)) =
          (((internalGraph G).reverseDart.trans R.rotation.symm) ^ k) q := by
        apply (dartEquiv G).injective
        rw [Equiv.apply_symm_apply]
        simpa only [q, Equiv.apply_symm_apply] using
          (zpow_apply_congr (dartEquiv G)
          ((internalGraph G).reverseDart.trans R.rotation.symm)
          (simpleRotation R).nextAroundFace
          (fun x => (simpleFace_step R x).symm) k q).symm
      have hqr :
          (((internalGraph G).reverseDart.trans R.rotation.symm) ^ k) q = r := by
        apply (dartEquiv G).injective
        rw [← hconj, hk]
      change R.faceOf q = R.faceOf r
      rw [← hqr, faceOf_zpow_reverseRotation])
  have hsurj : Function.Surjective toFace := by
    intro f
    obtain ⟨d, hd⟩ := R.face_surjective f
    refine ⟨Quotient.mk _ (dartEquiv G d), ?_⟩
    simpa only [toFace, Quotient.lift_mk, Equiv.symm_apply_apply] using hd
  have hinj : Function.Injective toFace := by
    intro f₁ f₂ hface
    refine Quotient.inductionOn₂ f₁ f₂ ?_ hface
    intro d e hde
    apply Quotient.sound
    have hcycle := (sameCycle_congr_equiv (dartEquiv G)
      ((internalGraph G).reverseDart.trans R.rotation.symm)
      (simpleRotation R).nextAroundFace
      (fun x => (simpleFace_step R x).symm)
      ((dartEquiv G).symm d) ((dartEquiv G).symm e))
    have hres := hcycle.mp (R.face_complete _ _ hde)
    simp only [Equiv.apply_symm_apply] at hres
    exact hres
  exact Equiv.ofBijective toFace ⟨hinj, hsurj⟩

/-- Choose an original vertex representing an internal component label. -/
noncomputable def componentRepresentative {G : SimpleGraph V}
    (R : (internalGraph G).RotationSystem) (c : R.Component) : V :=
  Classical.choose (R.component_surjective c)

theorem componentRepresentative_spec {G : SimpleGraph V}
    (R : (internalGraph G).RotationSystem) (c : R.Component) :
    R.componentOf (componentRepresentative R c) = c :=
  Classical.choose_spec (R.component_surjective c)

private theorem componentOf_eq_of_reachable {G : SimpleGraph V}
    (R : (internalGraph G).RotationSystem) {u v : V}
    (huv : (internalGraph G).Reachable u v) :
    R.componentOf u = R.componentOf v := by
  induction huv using Relation.ReflTransGen.trans_induction_on with
  | refl => rfl
  | single he =>
      rcases he with ⟨e, h | h⟩
      · simpa only [h.1, h.2] using R.component_sound e
      · simpa only [h.1, h.2] using (R.component_sound e).symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Internal component labels are the connected components of the simple
graph. -/
noncomputable def simpleComponentEquiv {G : SimpleGraph V}
    (R : (internalGraph G).RotationSystem) :
    R.Component ≃ G.ConnectedComponent := by
  let toComponent : R.Component → G.ConnectedComponent := fun c =>
    G.connectedComponentMk (componentRepresentative R c)
  have hinj : Function.Injective toComponent := by
    intro c d hcd
    have hreachSimple : G.Reachable (componentRepresentative R c)
        (componentRepresentative R d) :=
      SimpleGraph.ConnectedComponent.exact hcd
    have hreachInternal :=
      (reachable_iff G _ _).mpr hreachSimple
    have hcomp := componentOf_eq_of_reachable R hreachInternal
    exact (componentRepresentative_spec R c).symm.trans <|
      hcomp.trans (componentRepresentative_spec R d)
  have hsurj : Function.Surjective toComponent := by
    intro c
    refine SimpleGraph.ConnectedComponent.ind (c := c) ?_
    intro v
    let d := R.componentOf v
    refine ⟨d, ?_⟩
    apply SimpleGraph.ConnectedComponent.sound
    apply (reachable_iff G _ _).mp
    apply R.component_complete
    exact componentRepresentative_spec R d
  exact Equiv.ofBijective toComponent ⟨hinj, hsurj⟩

/-- Every exact internal genus certificate yields the corresponding
`SimpleGraph` certificate. -/
theorem orientableGenusAtMost_of_internal {G : SimpleGraph V} {g : ℕ}
    (hG : (internalGraph G).EmbeddableInOrientableGenus g) :
    OrientableGenusAtMost G g := by
  obtain ⟨R, hRg⟩ := hG
  refine ⟨simpleRotation R, R.genus, hRg, ?_⟩
  letI : Fintype (simpleRotation R).Face :=
    Fintype.ofEquiv R.Face (simpleFaceEquiv R).symm
  letI : Fintype {v : V // (internalGraph G).IsIsolated v} :=
    Fintype.ofFinite _
  letI : Fintype {v : V // G.IsIsolated v} :=
    Fintype.ofEquiv _ (isolatedEquiv G)
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hfaces : (simpleRotation R).numberOfFaces =
      Fintype.card R.Face + (internalGraph G).isolatedCount := by
    unfold RotationSystem.numberOfFaces Multigraph.isolatedCount
    simp only [Nat.card_eq_fintype_card]
    rw [Fintype.card_congr (simpleFaceEquiv R),
      Fintype.card_congr (isolatedEquiv G).symm]
  have hcomponents : Nat.card G.ConnectedComponent =
      Fintype.card R.Component := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_congr (simpleComponentEquiv R)).symm
  letI : Fintype G.edgeSet := (internalGraph G).edgeFintype
  rw [hfaces, hcomponents, Nat.card_eq_fintype_card, Nat.cast_add]
  exact R.euler

/-- Any upper bound for the internal pointwise-norm SDP is attained by an
equal-pointwise-norm optimizer in the `SimpleGraph` presentation. -/
theorem pointwise_norm_bound_of_gammaXi_le (G : SimpleGraph V) (B : ℝ)
    (hn : 2 ≤ Fintype.card V)
    (hbound : (internalGraph G).gammaXi 1 ≤ B) :
    ∃ (f : V → EuclideanSpace ℝ (Fin (Fintype.card V))) (y : V → ℝ),
      (∀ v, 0 ≤ y v) ∧
      (∑ v, f v) = 0 ∧
      (∑ v, ‖f v‖ ^ 2) = 1 ∧
      (∀ ⦃u v⦄, G.Adj u v → ‖f u - f v‖ ^ 2 ≤ y u + y v) ∧
      (∀ v, ‖f v‖ ^ 2 = 1 / Fintype.card V) ∧
      (∑ v, y v) ≤ B ∧
      ∀ (f' : V → EuclideanSpace ℝ (Fin (Fintype.card V))) (y' : V → ℝ),
        (∀ v, 0 ≤ y' v) →
        (∑ v, f' v) = 0 →
        (∑ v, ‖f' v‖ ^ 2) = 1 →
        (∀ ⦃u v⦄, G.Adj u v → ‖f' u - f' v‖ ^ 2 ≤ y' u + y' v) →
        (∀ v, ‖f' v‖ ^ 2 ≤ 1 / Fintype.card V) →
        (∑ v, y v) ≤ ∑ v, y' v := by
  obtain ⟨f, y, hf, hcentered, hcost, hnorm⟩ :=
    pointwiseNormMinimizer_fromFiniteSdp (internalGraph G) hn
  obtain ⟨hy, hc, htotal, hedge⟩ := (feasible_iff G f y).mpr hf
  refine ⟨f, y, hy, hc, htotal, hedge, ?_, ?_, ?_⟩
  · intro v
    exact hnorm v
  · change (internalGraph G).potentialCost y ≤ _
    rw [hcost]
    exact hbound
  · intro f' y' hy' hc' htotal' hedge' hcentered'
    have hfeasible' : (internalGraph G).Feasible f' y' :=
      (feasible_iff G f' y').mp ⟨hy', hc', htotal', hedge'⟩
    have hxi' : (internalGraph G).PointwiseNormBound 1 f' := by
      intro v
      change ‖f' v‖ ^ 2 ≤ 1 / Fintype.card V
      exact hcentered' v
    change (internalGraph G).potentialCost y ≤
      (internalGraph G).potentialCost y'
    rw [hcost]
    exact (internalGraph G).gammaXi_le_of_feasible hfeasible' hxi'

theorem pointwise_norm_genus_bound (G : SimpleGraph V) (g : ℕ)
    (hn : 2 ≤ Fintype.card V)
    (hgenus : OrientableGenusAtMost G g) :
    ∃ (f : V → EuclideanSpace ℝ (Fin (Fintype.card V))) (y : V → ℝ),
      (∀ v, 0 ≤ y v) ∧
      (∑ v, f v) = 0 ∧
      (∑ v, ‖f v‖ ^ 2) = 1 ∧
      (∀ ⦃u v⦄, G.Adj u v → ‖f u - f v‖ ^ 2 ≤ y u + y v) ∧
      (∀ v, ‖f v‖ ^ 2 = 1 / Fintype.card V) ∧
      (∑ v, y v) ≤
        (1008 * Real.pi) * (g + 1) / Fintype.card V ∧
      ∀ (f' : V → EuclideanSpace ℝ (Fin (Fintype.card V))) (y' : V → ℝ),
        (∀ v, 0 ≤ y' v) →
        (∑ v, f' v) = 0 →
        (∑ v, ‖f' v‖ ^ 2) = 1 →
        (∀ ⦃u v⦄, G.Adj u v → ‖f' u - f' v‖ ^ 2 ≤ y' u + y' v) →
        (∀ v, ‖f' v‖ ^ 2 ≤ 1 / Fintype.card V) →
        (∑ v, y v) ≤ ∑ v, y' v := by
  apply pointwise_norm_bound_of_gammaXi_le G
    ((1008 * Real.pi) * (g + 1) / Fintype.card V) hn
  exact centeredGenusBound_fromConstruction
    (internalGraph G) g 1 hn (by norm_num) (embeddable_internal hgenus)

end SimpleGraphBridge
end SdpBounds
