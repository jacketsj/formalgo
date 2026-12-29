import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.UnconditionalGenus
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.InducedMinors
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.MixedSphereGraphs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

set_option linter.all false

/-!
# Unconditional `K_5^{(1)}`-Induced-Minor-Freeness of 2D Mixed Disk–Circle Graphs

This module proves, via a completely elementary sheared-brick tiling argument (with ZERO
Jordan Curve Theorem and ZERO nesting/ply assumptions), that every 2D mixed disk–circle
graph (`IsMixedBallSphereGraph 2 Γ`) — and hence every 2D disk graph (`IsBallGraph 2 Γ`)
and every 2D hollow-circle graph (`IsSphereGraph 2 Γ`) — excludes the 1-subdivision
`K_5^{(1)}` (`subdiv1Clique 5`) as an induced minor:

1. **Triangulated grid & explicit planarity (`triGrid`, `triGrid_isPlanar`):**
   We define the triangulated grid `triGrid W H` on `Fin W × Fin H` and prove
   `IsPlanar (triGrid W H)` by exhibiting an explicit cyclic rotation system
   `[E, NE, N, W, SW, S]` (filtered to in-bounds neighbors) with `2 (W - 1) (H - 1)`
   interior triangular faces and `1` outer boundary face, satisfying Euler's formula
   `V - E + F = 2`.
2. **Compactness & connectedness of 2D mixed objects and branch unions:**
   Every closed disk and every circle in `ℝ²` (`EuclideanSpace ℝ (Fin 2)`) is compact and
   connected, so each branch set `B a` of a hypothetical `K_5^{(1)}` induced minor yields a
   compact connected union `U a ⊆ ℝ²` with positive separation gap `η > 0` between all
   non-adjacent pairs.
3. **Sheared-brick tiling & contraction to a `K_5` minor of `triGrid W H`:**
   Covering a bounding box `[-R, R]²` by sheared bricks of step `ε = η / 3` whose
   pairwise intersections occur only along `triGrid W H` edges produces a
   region-intersection model of `K_5^{(1)}` in `triGrid W H`, which contracts directly to a
   `K_5` minor of `triGrid W H`, contradicting `isPlanar_isK5MinorFree (triGrid_isPlanar ...)`.
4. **Main exported theorems:**
   - `triGrid`, `triGrid_isPlanar`
   - `mixedBallSphere2_isK5SubdivInducedMinorFree`
   - `ballGraph2_isK5SubdivInducedMinorFree`
   - `sphereGraph2_isK5SubdivInducedMinorFree`
   - `subdiv1Card_five` (`subdiv1Card 5 = 15`)
   - `subdiv1Clique_five_edges` (`(subdiv1Clique 5).edgeFinset.card = 20`)
-/

set_option autoImplicit false

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math

open scoped BigOperators

/-! ## Section 1: The Triangulated Grid `triGrid W H` and Explicit Planarity -/

/-- Standard triangulated grid on `Fin W × Fin H`: `(i, j)` is adjacent to `(i±1, j)`,
`(i, j±1)`, `(i+1, j+1)`, and `(i-1, j-1)`. -/
def triGrid (W H : ℕ) : SimpleGraph (Fin W × Fin H) where
  Adj p q :=
    (p.1.1 + 1 = q.1.1 ∧ p.2.1 = q.2.1) ∨
    (q.1.1 + 1 = p.1.1 ∧ p.2.1 = q.2.1) ∨
    (p.1.1 = q.1.1 ∧ p.2.1 + 1 = q.2.1) ∨
    (p.1.1 = q.1.1 ∧ q.2.1 + 1 = p.2.1) ∨
    (p.1.1 + 1 = q.1.1 ∧ p.2.1 + 1 = q.2.1) ∨
    (q.1.1 + 1 = p.1.1 ∧ q.2.1 + 1 = p.2.1)
  symm := ⟨fun p q h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h1, h2.symm⟩)
    · exact Or.inl ⟨h1, h2.symm⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1.symm, h2⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨h1.symm, h2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))⟩
  loopless := ⟨fun p h => by
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega⟩

instance triGrid_decidableRel (W H : ℕ) : DecidableRel (triGrid W H).Adj := by
  intro p q
  dsimp [triGrid]
  infer_instance

section TriGridPlanar

/-! ### Cyclic Skip Permutation on `Fin 6` -/

/-- Next element in `Fin 6` (moving `+1` cyclically) satisfying `P`. -/
private def nextPred6 (P : Fin 6 → Prop) [DecidablePred P] (k : Fin 6) : Fin 6 :=
  if P (k + 1) then k + 1
  else if P (k + 2) then k + 2
  else if P (k + 3) then k + 3
  else if P (k + 4) then k + 4
  else if P (k + 5) then k + 5
  else k

/-- Previous element in `Fin 6` (moving `-1` / `+5` cyclically) satisfying `P`. -/
private def prevPred6 (P : Fin 6 → Prop) [DecidablePred P] (k : Fin 6) : Fin 6 :=
  if P (k + 5) then k + 5
  else if P (k + 4) then k + 4
  else if P (k + 3) then k + 3
  else if P (k + 2) then k + 2
  else if P (k + 1) then k + 1
  else k

private lemma fin6_add_eq {a b c : Fin 6} (h : a + b = c) (k : Fin 6) :
    (k + a) + b = k + c := by
  rw [add_assoc, h]

private lemma fin6_add_cancel {a b : Fin 6} (h : a + b = 0) (k : Fin 6) :
    (k + a) + b = k := by
  rw [add_assoc, h, add_zero]

private lemma nextPred6_spec (P : Fin 6 → Prop) [DecidablePred P] {k : Fin 6} (hk : P k) :
    P (nextPred6 P k) := by
  unfold nextPred6
  split_ifs <;> assumption

private lemma prevPred6_spec (P : Fin 6 → Prop) [DecidablePred P] {k : Fin 6} (hk : P k) :
    P (prevPred6 P k) := by
  unfold prevPred6
  split_ifs <;> assumption

private lemma prevPred6_nextPred6 (P : Fin 6 → Prop) [DecidablePred P] {k : Fin 6} (hk : P k) :
    prevPred6 P (nextPred6 P k) = k := by
  unfold nextPred6
  split_ifs with h1 h2 h3 h4 h5
  · unfold prevPred6
    rw [fin6_add_cancel (by decide : (1 : Fin 6) + 5 = 0), if_pos hk]
  · unfold prevPred6
    rw [fin6_add_eq (by decide : (2 : Fin 6) + 5 = 1), if_neg h1,
        fin6_add_cancel (by decide : (2 : Fin 6) + 4 = 0), if_pos hk]
  · unfold prevPred6
    rw [fin6_add_eq (by decide : (3 : Fin 6) + 5 = 2), if_neg h2,
        fin6_add_eq (by decide : (3 : Fin 6) + 4 = 1), if_neg h1,
        fin6_add_cancel (by decide : (3 : Fin 6) + 3 = 0), if_pos hk]
  · unfold prevPred6
    rw [fin6_add_eq (by decide : (4 : Fin 6) + 5 = 3), if_neg h3,
        fin6_add_eq (by decide : (4 : Fin 6) + 4 = 2), if_neg h2,
        fin6_add_eq (by decide : (4 : Fin 6) + 3 = 1), if_neg h1,
        fin6_add_cancel (by decide : (4 : Fin 6) + 2 = 0), if_pos hk]
  · unfold prevPred6
    rw [fin6_add_eq (by decide : (5 : Fin 6) + 5 = 4), if_neg h4,
        fin6_add_eq (by decide : (5 : Fin 6) + 4 = 3), if_neg h3,
        fin6_add_eq (by decide : (5 : Fin 6) + 3 = 2), if_neg h2,
        fin6_add_eq (by decide : (5 : Fin 6) + 2 = 1), if_neg h1,
        fin6_add_cancel (by decide : (5 : Fin 6) + 1 = 0), if_pos hk]
  · unfold prevPred6
    rw [if_neg h5, if_neg h4, if_neg h3, if_neg h2, if_neg h1]

private lemma nextPred6_prevPred6 (P : Fin 6 → Prop) [DecidablePred P] {k : Fin 6} (hk : P k) :
    nextPred6 P (prevPred6 P k) = k := by
  unfold prevPred6
  split_ifs with h5 h4 h3 h2 h1
  · unfold nextPred6
    rw [fin6_add_cancel (by decide : (5 : Fin 6) + 1 = 0), if_pos hk]
  · unfold nextPred6
    rw [fin6_add_eq (by decide : (4 : Fin 6) + 1 = 5), if_neg h5,
        fin6_add_cancel (by decide : (4 : Fin 6) + 2 = 0), if_pos hk]
  · unfold nextPred6
    rw [fin6_add_eq (by decide : (3 : Fin 6) + 1 = 4), if_neg h4,
        fin6_add_eq (by decide : (3 : Fin 6) + 2 = 5), if_neg h5,
        fin6_add_cancel (by decide : (3 : Fin 6) + 3 = 0), if_pos hk]
  · unfold nextPred6
    rw [fin6_add_eq (by decide : (2 : Fin 6) + 1 = 3), if_neg h3,
        fin6_add_eq (by decide : (2 : Fin 6) + 2 = 4), if_neg h4,
        fin6_add_eq (by decide : (2 : Fin 6) + 3 = 5), if_neg h5,
        fin6_add_cancel (by decide : (2 : Fin 6) + 4 = 0), if_pos hk]
  · unfold nextPred6
    rw [fin6_add_eq (by decide : (1 : Fin 6) + 1 = 2), if_neg h2,
        fin6_add_eq (by decide : (1 : Fin 6) + 2 = 3), if_neg h3,
        fin6_add_eq (by decide : (1 : Fin 6) + 3 = 4), if_neg h4,
        fin6_add_eq (by decide : (1 : Fin 6) + 4 = 5), if_neg h5,
        fin6_add_cancel (by decide : (1 : Fin 6) + 5 = 0), if_pos hk]
  · unfold nextPred6
    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]

private lemma nextPred6_dist_lt (P : Fin 6 → Prop) [DecidablePred P] {k₁ k₂ : Fin 6}
    (hne : k₁ ≠ k₂) (hk₂ : P k₂) :
    (k₂ - nextPred6 P k₁).val < (k₂ - k₁).val := by
  have hd_pos : 0 < (k₂ - k₁).val := by
    by_contra h0
    have hz : k₂ - k₁ = 0 := Fin.ext (by omega)
    exact hne (sub_eq_zero.mp hz).symm
  have hd_lt : (k₂ - k₁).val < 6 := (k₂ - k₁).isLt
  have hk2_eq : k₂ = k₁ + (k₂ - k₁) := (add_sub_cancel k₁ k₂).symm
  unfold nextPred6
  split_ifs with h1 h2 h3 h4 h5
  · have hsub : k₂ - (k₁ + 1) = (k₂ - k₁) - 1 := sub_add_eq_sub_sub k₂ k₁ 1
    rw [hsub, Fin.val_sub_one_of_ne_zero (by intro h; rw [h] at hd_pos; exact lt_irrefl 0 hd_pos)]
    omega
  · have hd2 : 2 ≤ (k₂ - k₁).val := by
      by_contra hlt
      have hv : (k₂ - k₁) = 1 := Fin.ext (by omega)
      rw [hv] at hk2_eq
      exact h1 (hk2_eq ▸ hk₂)
    have hsub : k₂ - (k₁ + 2) = (k₂ - k₁) - 2 := sub_add_eq_sub_sub k₂ k₁ 2
    rw [hsub, Fin.val_sub]
    have : (2 : Fin 6).val = 2 := rfl
    omega
  · have hd3 : 3 ≤ (k₂ - k₁).val := by
      by_contra hlt
      have : (k₂ - k₁).val = 1 ∨ (k₂ - k₁).val = 2 := by omega
      rcases this with hv | hv
      · have h' : (k₂ - k₁) = 1 := Fin.ext hv
        rw [h'] at hk2_eq; exact h1 (hk2_eq ▸ hk₂)
      · have h' : (k₂ - k₁) = 2 := Fin.ext hv
        rw [h'] at hk2_eq; exact h2 (hk2_eq ▸ hk₂)
    have hsub : k₂ - (k₁ + 3) = (k₂ - k₁) - 3 := sub_add_eq_sub_sub k₂ k₁ 3
    rw [hsub, Fin.val_sub]
    have : (3 : Fin 6).val = 3 := rfl
    omega
  · have hd4 : 4 ≤ (k₂ - k₁).val := by
      by_contra hlt
      have : (k₂ - k₁).val = 1 ∨ (k₂ - k₁).val = 2 ∨ (k₂ - k₁).val = 3 := by omega
      rcases this with hv | hv | hv
      · have h' : (k₂ - k₁) = 1 := Fin.ext hv
        rw [h'] at hk2_eq; exact h1 (hk2_eq ▸ hk₂)
      · have h' : (k₂ - k₁) = 2 := Fin.ext hv
        rw [h'] at hk2_eq; exact h2 (hk2_eq ▸ hk₂)
      · have h' : (k₂ - k₁) = 3 := Fin.ext hv
        rw [h'] at hk2_eq; exact h3 (hk2_eq ▸ hk₂)
    have hsub : k₂ - (k₁ + 4) = (k₂ - k₁) - 4 := sub_add_eq_sub_sub k₂ k₁ 4
    rw [hsub, Fin.val_sub]
    have : (4 : Fin 6).val = 4 := rfl
    omega
  · have hd5 : 5 ≤ (k₂ - k₁).val := by
      by_contra hlt
      have : (k₂ - k₁).val = 1 ∨ (k₂ - k₁).val = 2 ∨ (k₂ - k₁).val = 3 ∨
          (k₂ - k₁).val = 4 := by omega
      rcases this with hv | hv | hv | hv
      · have h' : (k₂ - k₁) = 1 := Fin.ext hv
        rw [h'] at hk2_eq; exact h1 (hk2_eq ▸ hk₂)
      · have h' : (k₂ - k₁) = 2 := Fin.ext hv
        rw [h'] at hk2_eq; exact h2 (hk2_eq ▸ hk₂)
      · have h' : (k₂ - k₁) = 3 := Fin.ext hv
        rw [h'] at hk2_eq; exact h3 (hk2_eq ▸ hk₂)
      · have h' : (k₂ - k₁) = 4 := Fin.ext hv
        rw [h'] at hk2_eq; exact h4 (hk2_eq ▸ hk₂)
    have hsub : k₂ - (k₁ + 5) = (k₂ - k₁) - 5 := sub_add_eq_sub_sub k₂ k₁ 5
    rw [hsub, Fin.val_sub]
    have : (5 : Fin 6).val = 5 := rfl
    omega
  · exfalso
    have : (k₂ - k₁).val = 1 ∨ (k₂ - k₁).val = 2 ∨ (k₂ - k₁).val = 3 ∨
        (k₂ - k₁).val = 4 ∨ (k₂ - k₁).val = 5 := by omega
    rcases this with hv | hv | hv | hv | hv
    · have h' : (k₂ - k₁) = 1 := Fin.ext hv
      rw [h'] at hk2_eq; exact h1 (hk2_eq ▸ hk₂)
    · have h' : (k₂ - k₁) = 2 := Fin.ext hv
      rw [h'] at hk2_eq; exact h2 (hk2_eq ▸ hk₂)
    · have h' : (k₂ - k₁) = 3 := Fin.ext hv
      rw [h'] at hk2_eq; exact h3 (hk2_eq ▸ hk₂)
    · have h' : (k₂ - k₁) = 4 := Fin.ext hv
      rw [h'] at hk2_eq; exact h4 (hk2_eq ▸ hk₂)
    · have h' : (k₂ - k₁) = 5 := Fin.ext hv
      rw [h'] at hk2_eq; exact h5 (hk2_eq ▸ hk₂)

private lemma nextPred6_iterate_reaches (P : Fin 6 → Prop) [DecidablePred P] :
    ∀ d (k₁ k₂ : Fin 6), (k₂ - k₁).val ≤ d → P k₂ →
      ∃ m : ℕ, (nextPred6 P)^[m] k₁ = k₂ := by
  intro d
  induction d with
  | zero =>
    intro k₁ k₂ hle _
    refine ⟨0, ?_⟩
    have hz : k₂ - k₁ = 0 := Fin.ext (by omega)
    exact (sub_eq_zero.mp hz).symm
  | succ d ih =>
    intro k₁ k₂ hle hk₂
    by_cases heq : k₁ = k₂
    · exact ⟨0, heq⟩
    · have hlt := nextPred6_dist_lt P heq hk₂
      obtain ⟨m, hm⟩ := ih (nextPred6 P k₁) k₂ (by omega) hk₂
      exact ⟨m + 1, by rw [Function.iterate_succ_apply]; exact hm⟩

/-! ### Directions and Darts of `triGrid W H` -/

/-- Valid neighbor direction `k : Fin 6` (`0=E, 1=NE, 2=N, 3=W, 4=SW, 5=S`) from `v`. -/
private def validDir (W H : ℕ) (v : Fin W × Fin H) (k : Fin 6) : Prop :=
  match k.1 with
  | 0 => v.1.1 + 1 < W
  | 1 => v.1.1 + 1 < W ∧ v.2.1 + 1 < H
  | 2 => v.2.1 + 1 < H
  | 3 => 0 < v.1.1
  | 4 => 0 < v.1.1 ∧ 0 < v.2.1
  | _ => 0 < v.2.1

private instance validDir_decidable (W H : ℕ) (v : Fin W × Fin H) :
    DecidablePred (validDir W H v) := by
  intro k
  unfold validDir
  split <;> infer_instance

/-- Direction `k : Fin 6` of a dart in `triGrid W H`. -/
private def dartDir {W H : ℕ} (d : (triGrid W H).Dart) : Fin 6 :=
  if d.fst.1.1 + 1 = d.snd.1.1 ∧ d.fst.2.1 = d.snd.2.1 then 0
  else if d.fst.1.1 + 1 = d.snd.1.1 ∧ d.fst.2.1 + 1 = d.snd.2.1 then 1
  else if d.fst.1.1 = d.snd.1.1 ∧ d.fst.2.1 + 1 = d.snd.2.1 then 2
  else if d.snd.1.1 + 1 = d.fst.1.1 ∧ d.fst.2.1 = d.snd.2.1 then 3
  else if d.snd.1.1 + 1 = d.fst.1.1 ∧ d.snd.2.1 + 1 = d.fst.2.1 then 4
  else 5

/-- Build a dart of `triGrid W H` from source vertex `v` and valid direction `k : Fin 6`. -/
private def mkTriDart {W H : ℕ} (v : Fin W × Fin H) (k : Fin 6)
    (hk : validDir W H v k) : (triGrid W H).Dart :=
  match k with
  | ⟨0, _⟩ =>
    ⟨(v, (⟨v.1.1 + 1, hk⟩, v.2)), Or.inl ⟨rfl, rfl⟩⟩
  | ⟨1, _⟩ =>
    ⟨(v, (⟨v.1.1 + 1, hk.1⟩, ⟨v.2.1 + 1, hk.2⟩)),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
  | ⟨2, _⟩ =>
    ⟨(v, (v.1, ⟨v.2.1 + 1, hk⟩)), Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  | ⟨3, _⟩ =>
    ⟨(v, (⟨v.1.1 - 1, by have := v.1.2; omega⟩, v.2)),
      Or.inr (Or.inl ⟨by change v.1.1 - 1 + 1 = v.1.1; change 0 < v.1.1 at hk; omega, rfl⟩)⟩
  | ⟨4, _⟩ =>
    ⟨(v, (⟨v.1.1 - 1, by have := v.1.2; omega⟩, ⟨v.2.1 - 1, by have := v.2.2; omega⟩)),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨by change v.1.1 - 1 + 1 = v.1.1; change 0 < v.1.1 ∧ 0 < v.2.1 at hk; omega,
         by change v.2.1 - 1 + 1 = v.2.1; change 0 < v.1.1 ∧ 0 < v.2.1 at hk; omega⟩))))⟩
  | ⟨5, _⟩ =>
    ⟨(v, (v.1, ⟨v.2.1 - 1, by have := v.2.2; omega⟩)),
      Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, by change v.2.1 - 1 + 1 = v.2.1; change 0 < v.2.1 at hk; omega⟩)))⟩

@[elab_as_elim]
private lemma fin6_cases {P : Fin 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) :
    ∀ k : Fin 6, P k
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4
  | ⟨5, _⟩ => h5

private lemma mkTriDart_fst {W H : ℕ} (v : Fin W × Fin H) (k : Fin 6)
    (hk : validDir W H v k) : (mkTriDart v k hk).fst = v := by
  revert hk
  refine fin6_cases (P := fun k => ∀ hk, (mkTriDart v k hk).fst = v) ?_ ?_ ?_ ?_ ?_ ?_ k <;>
    intro hk <;> rfl

private lemma dartDir_valid {W H : ℕ} (d : (triGrid W H).Dart) :
    validDir W H d.fst (dartDir d) := by
  have hadj := d.adj
  unfold dartDir
  split_ifs with h0 h1 h2 h3 h4
  · change d.fst.1.1 + 1 < W; omega
  · change d.fst.1.1 + 1 < W ∧ d.fst.2.1 + 1 < H; omega
  · change d.fst.2.1 + 1 < H; omega
  · change 0 < d.fst.1.1; omega
  · change 0 < d.fst.1.1 ∧ 0 < d.fst.2.1; omega
  · change 0 < d.fst.2.1
    rcases hadj with h | h | h | h | h | h
    · exact absurd h h0
    · exact absurd h h3
    · exact absurd h h2
    · omega
    · exact absurd h h1
    · exact absurd h h4

private lemma dartDir_mkTriDart {W H : ℕ} (v : Fin W × Fin H) (k : Fin 6)
    (hk : validDir W H v k) : dartDir (mkTriDart v k hk) = k := by
  revert hk
  refine fin6_cases (P := fun k => ∀ hk, dartDir (mkTriDart v k hk) = k) ?_ ?_ ?_ ?_ ?_ ?_ k
  · intro hk
    simp only [mkTriDart, dartDir]
    rw [if_pos (by trivial)]
  · intro hk
    simp only [mkTriDart, dartDir]
    rw [if_neg (by omega), if_pos (by trivial)]
  · intro hk
    simp only [mkTriDart, dartDir]
    rw [if_neg (by omega), if_neg (by omega), if_pos (by trivial)]
  · intro hk
    have hk' : 0 < v.1.1 := hk
    simp only [mkTriDart, dartDir]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, trivial⟩]
  · intro hk
    have hk' : 0 < v.1.1 ∧ 0 < v.2.1 := hk
    simp only [mkTriDart, dartDir]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega)]
  · intro hk
    have hk' : 0 < v.2.1 := hk
    simp only [mkTriDart, dartDir]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]

private lemma mkTriDart_dartDir {W H : ℕ} (d : (triGrid W H).Dart) :
    mkTriDart d.fst (dartDir d) (dartDir_valid d) = d := by
  have hadj := d.adj
  apply SimpleGraph.Dart.ext
  apply Prod.ext
  · exact mkTriDart_fst d.fst (dartDir d) (dartDir_valid d)
  · unfold dartDir
    split_ifs with h0 h1 h2 h3 h4
    · exact Prod.ext (Fin.ext h0.1) (Fin.ext h0.2)
    · exact Prod.ext (Fin.ext h1.1) (Fin.ext h1.2)
    · exact Prod.ext (Fin.ext h2.1) (Fin.ext h2.2)
    · exact Prod.ext (Fin.ext (by change d.fst.1.1 - 1 = d.snd.1.1; omega)) (Fin.ext h3.2)
    · exact Prod.ext (Fin.ext (by change d.fst.1.1 - 1 = d.snd.1.1; omega))
        (Fin.ext (by change d.fst.2.1 - 1 = d.snd.2.1; omega))
    · rcases hadj with h | h | h | h | h | h
      · exact absurd h h0
      · exact absurd h h3
      · exact absurd h h2
      · exact Prod.ext (Fin.ext h.1) (Fin.ext (by change d.fst.2.1 - 1 = d.snd.2.1; omega))
      · exact absurd h h1
      · exact absurd h h4

/-- Two darts of `triGrid W H` with the same source vertex and direction are equal. -/
private lemma triDart_ext {W H : ℕ} {d₁ d₂ : (triGrid W H).Dart}
    (hfst : d₁.fst = d₂.fst) (hdir : dartDir d₁ = dartDir d₂) : d₁ = d₂ := by
  rw [← mkTriDart_dartDir d₁, ← mkTriDart_dartDir d₂]
  have h : ∀ {v₁ v₂ : Fin W × Fin H} {k₁ k₂ : Fin 6}
      (h1 : validDir W H v₁ k₁) (h2 : validDir W H v₂ k₂),
      v₁ = v₂ → k₁ = k₂ → mkTriDart v₁ k₁ h1 = mkTriDart v₂ k₂ h2 := by
    rintro v₁ _ k₁ _ h1 h2 rfl rfl; rfl
  exact h _ _ hfst hdir

private lemma dartDir_symm_mkTriDart {W H : ℕ} (v : Fin W × Fin H) (k : Fin 6)
    (hk : validDir W H v k) :
    dartDir (mkTriDart v k hk).symm = k + 3 := by
  revert hk
  refine fin6_cases
    (P := fun k => ∀ hk, dartDir (mkTriDart v k hk).symm = k + 3) ?_ ?_ ?_ ?_ ?_ ?_ k
  · intro hk
    simp only [mkTriDart, dartDir, SimpleGraph.Dart.symm, Prod.swap]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by trivial)]
    rfl
  · intro hk
    simp only [mkTriDart, dartDir, SimpleGraph.Dart.symm, Prod.swap]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by trivial)]
    rfl
  · intro hk
    simp only [mkTriDart, dartDir, SimpleGraph.Dart.symm, Prod.swap]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
    rfl
  · intro hk
    have hk' : 0 < v.1.1 := hk
    simp only [mkTriDart, dartDir, SimpleGraph.Dart.symm, Prod.swap]
    rw [if_pos ⟨by omega, trivial⟩]
    rfl
  · intro hk
    have hk' : 0 < v.1.1 ∧ 0 < v.2.1 := hk
    simp only [mkTriDart, dartDir, SimpleGraph.Dart.symm, Prod.swap]
    rw [if_neg (by omega), if_pos (by omega)]
    rfl
  · intro hk
    have hk' : 0 < v.2.1 := hk
    simp only [mkTriDart, dartDir, SimpleGraph.Dart.symm, Prod.swap]
    rw [if_neg (by omega), if_neg (by omega), if_pos ⟨trivial, by omega⟩]
    rfl

private lemma dartDir_symm {W H : ℕ} (d : (triGrid W H).Dart) :
    dartDir d.symm = dartDir d + 3 := by
  conv_lhs => rw [← mkTriDart_dartDir d]
  exact dartDir_symm_mkTriDart d.fst (dartDir d) (dartDir_valid d)

/-- The CCW rotation permutation on darts of `triGrid W H`. -/
private def triRotPerm (W H : ℕ) : Equiv.Perm (triGrid W H).Dart where
  toFun d :=
    mkTriDart d.fst (nextPred6 (validDir W H d.fst) (dartDir d))
      (nextPred6_spec _ (dartDir_valid d))
  invFun d :=
    mkTriDart d.fst (prevPred6 (validDir W H d.fst) (dartDir d))
      (prevPred6_spec _ (dartDir_valid d))
  left_inv d := by
    apply triDart_ext
    · rw [mkTriDart_fst, mkTriDart_fst]
    · rw [dartDir_mkTriDart, mkTriDart_fst, dartDir_mkTriDart]
      exact prevPred6_nextPred6 (validDir W H d.fst) (dartDir_valid d)
  right_inv d := by
    apply triDart_ext
    · rw [mkTriDart_fst, mkTriDart_fst]
    · rw [dartDir_mkTriDart, mkTriDart_fst, dartDir_mkTriDart]
      exact nextPred6_prevPred6 (validDir W H d.fst) (dartDir_valid d)

/-- The CCW rotation system `[E, NE, N, W, SW, S]` on `triGrid W H`. -/
private def triRotSystem (W H : ℕ) : RotationSystem (triGrid W H) where
  rotation := triRotPerm W H
  stays_at_vertex d := mkTriDart_fst _ _ _
  one_vertex_cycle := by
    intro d e hfst
    have hiter : ∀ m : ℕ, ((triRotPerm W H ^ m) d).fst = d.fst ∧
        dartDir ((triRotPerm W H ^ m) d) = (nextPred6 (validDir W H d.fst))^[m] (dartDir d) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply']
        have hf : (triRotPerm W H ((triRotPerm W H ^ m) d)).fst = ((triRotPerm W H ^ m) d).fst :=
          mkTriDart_fst _ _ _
        have hd : dartDir (triRotPerm W H ((triRotPerm W H ^ m) d)) =
            nextPred6 (validDir W H ((triRotPerm W H ^ m) d).fst)
              (dartDir ((triRotPerm W H ^ m) d)) :=
          dartDir_mkTriDart _ _ _
        rw [hf, hd, ih.1, ih.2]
        exact ⟨rfl, rfl⟩
    have he_val : validDir W H d.fst (dartDir e) := hfst ▸ dartDir_valid e
    obtain ⟨m, hm⟩ := nextPred6_iterate_reaches (validDir W H d.fst) 6 (dartDir d) (dartDir e)
      (by omega) he_val
    refine ⟨(m : ℤ), ?_⟩
    rw [zpow_natCast]
    exact triDart_ext ((hiter m).1.trans hfst) ((hiter m).2.trans hm)

/-- Explicit formula for `nextAroundFace` of `triRotSystem W H`. -/
private lemma triRotSystem_nextAroundFace {W H : ℕ} (d : (triGrid W H).Dart) :
    (triRotSystem W H).nextAroundFace d =
      mkTriDart d.snd (prevPred6 (validDir W H d.snd) (dartDir d + 3))
        (prevPred6_spec _ (by rw [← dartDir_symm]; exact dartDir_valid d.symm)) := by
  apply triDart_ext
  · change ((triRotPerm W H).symm d.symm).fst = _
    rw [mkTriDart_fst]
    exact mkTriDart_fst _ _ _
  · change dartDir ((triRotPerm W H).symm d.symm) = _
    rw [dartDir_mkTriDart]
    change dartDir
      (mkTriDart d.symm.fst (prevPred6 (validDir W H d.symm.fst) (dartDir d.symm)) _) = _
    rw [dartDir_mkTriDart, dartDir_symm]
    rfl

/-! ### Explicit Face Classification for `2 ≤ W, 2 ≤ H` -/

/-- The `2 (W - 1) (H - 1) + 1` faces of `triGrid W H` (`2 ≤ W, 2 ≤ H`):
lower-right triangles `Sum.inl (i, j)`, upper-left triangles `Sum.inr (Sum.inl (i, j))`,
and the single outer boundary face `Sum.inr (Sum.inr ())`. -/
private abbrev TriFaceIdx (W H : ℕ) :=
  (Fin (W - 1) × Fin (H - 1)) ⊕ (Fin (W - 1) × Fin (H - 1)) ⊕ Unit

/-- Assign each dart of `triGrid W H` to its face index. -/
private def dartFaceId {W H : ℕ} (d : (triGrid W H).Dart) : TriFaceIdx W H :=
  match hdir : dartDir d with
  | ⟨0, _⟩ =>
    if hj : d.fst.2.1 + 1 < H then
      Sum.inl
        (⟨d.fst.1.1, by
            have hv := dartDir_valid d; rw [hdir] at hv
            change d.fst.1.1 + 1 < W at hv; omega⟩,
         ⟨d.fst.2.1, by omega⟩)
    else Sum.inr (Sum.inr ())
  | ⟨1, _⟩ =>
    Sum.inr (Sum.inl
      (⟨d.fst.1.1, by
          have hv := dartDir_valid d; rw [hdir] at hv
          change d.fst.1.1 + 1 < W ∧ d.fst.2.1 + 1 < H at hv; omega⟩,
       ⟨d.fst.2.1, by
          have hv := dartDir_valid d; rw [hdir] at hv
          change d.fst.1.1 + 1 < W ∧ d.fst.2.1 + 1 < H at hv; omega⟩))
  | ⟨2, _⟩ =>
    if hi : 0 < d.fst.1.1 then
      Sum.inl
        (⟨d.fst.1.1 - 1, by have := d.fst.1.2; omega⟩,
         ⟨d.fst.2.1, by
            have hv := dartDir_valid d; rw [hdir] at hv
            change d.fst.2.1 + 1 < H at hv; omega⟩)
    else Sum.inr (Sum.inr ())
  | ⟨3, _⟩ =>
    if hj : 0 < d.fst.2.1 then
      Sum.inr (Sum.inl
        (⟨d.fst.1.1 - 1, by
            have hv := dartDir_valid d; rw [hdir] at hv
            change 0 < d.fst.1.1 at hv; have := d.fst.1.2; omega⟩,
         ⟨d.fst.2.1 - 1, by have := d.fst.2.2; omega⟩))
    else Sum.inr (Sum.inr ())
  | ⟨4, _⟩ =>
    Sum.inl
      (⟨d.fst.1.1 - 1, by
          have hv := dartDir_valid d; rw [hdir] at hv
          change 0 < d.fst.1.1 ∧ 0 < d.fst.2.1 at hv; have := d.fst.1.2; omega⟩,
       ⟨d.fst.2.1 - 1, by
          have hv := dartDir_valid d; rw [hdir] at hv
          change 0 < d.fst.1.1 ∧ 0 < d.fst.2.1 at hv; have := d.fst.2.2; omega⟩)
  | ⟨5, _⟩ =>
    if hi : d.fst.1.1 + 1 < W then
      Sum.inr (Sum.inl
        (⟨d.fst.1.1, by omega⟩,
         ⟨d.fst.2.1 - 1, by
            have hv := dartDir_valid d; rw [hdir] at hv
            change 0 < d.fst.2.1 at hv; have := d.fst.2.2; omega⟩))
    else Sum.inr (Sum.inr ())

/-! Concrete evaluation lemmas for `dartFaceId` on `mkTriDart`. -/

private lemma dartFaceId_mk0_in {W H : ℕ} (v : Fin W × Fin H) (hk : validDir W H v 0)
    (hj : v.2.1 + 1 < H) :
    dartFaceId (mkTriDart v 0 hk) =
      Sum.inl (⟨v.1.1, by change v.1.1 + 1 < W at hk; omega⟩, ⟨v.2.1, by omega⟩) := by
  unfold dartFaceId
  split
  · simp [mkTriDart_fst, hj]
  all_goals
    rename_i h; rw [dartDir_mkTriDart] at h
    have := congrArg Fin.val h; dsimp at this; omega

private lemma dartFaceId_mk0_out {W H : ℕ} (v : Fin W × Fin H) (hk : validDir W H v 0)
    (hj : ¬ v.2.1 + 1 < H) :
    dartFaceId (mkTriDart v 0 hk) = Sum.inr (Sum.inr ()) := by
  unfold dartFaceId
  split
  · simp [mkTriDart_fst, hj]
  all_goals
    rename_i h; rw [dartDir_mkTriDart] at h
    have := congrArg Fin.val h; dsimp at this; omega

private lemma dartFaceId_mk1 {W H : ℕ} (v : Fin W × Fin H) (hk : validDir W H v 1) :
    dartFaceId (mkTriDart v 1 hk) =
      Sum.inr (Sum.inl (⟨v.1.1, by change v.1.1 + 1 < W ∧ v.2.1 + 1 < H at hk; omega⟩,
                        ⟨v.2.1, by change v.1.1 + 1 < W ∧ v.2.1 + 1 < H at hk; omega⟩)) := by
  unfold dartFaceId
  split
  · rename_i h; rw [dartDir_mkTriDart] at h; have := congrArg Fin.val h; dsimp at this; omega
  · rfl
  all_goals
    rename_i h; rw [dartDir_mkTriDart] at h
    have := congrArg Fin.val h; dsimp at this; omega

private lemma dartFaceId_mk2_in {W H : ℕ} (v : Fin W × Fin H) (hk : validDir W H v 2)
    (hi : 0 < v.1.1) :
    dartFaceId (mkTriDart v 2 hk) =
      Sum.inl (⟨v.1.1 - 1, by have := v.1.2; omega⟩,
               ⟨v.2.1, by change v.2.1 + 1 < H at hk; omega⟩) := by
  unfold dartFaceId
  split
  · rename_i h; rw [dartDir_mkTriDart] at h; have := congrArg Fin.val h; dsimp at this; omega
  · rename_i h; rw [dartDir_mkTriDart] at h; have := congrArg Fin.val h; dsimp at this; omega
  · simp [mkTriDart_fst, hi]
  all_goals
    rename_i h; rw [dartDir_mkTriDart] at h
    have := congrArg Fin.val h; dsimp at this; omega

private lemma dartFaceId_mk2_out {W H : ℕ} (v : Fin W × Fin H) (hk : validDir W H v 2)
    (hi : ¬ 0 < v.1.1) :
    dartFaceId (mkTriDart v 2 hk) = Sum.inr (Sum.inr ()) := by
  unfold dartFaceId
  split
  · rename_i h; rw [dartDir_mkTriDart] at h; have := congrArg Fin.val h; dsimp at this; omega
  · rename_i h; rw [dartDir_mkTriDart] at h; have := congrArg Fin.val h; dsimp at this; omega
  · simp [mkTriDart_fst, hi]
  all_goals
    rename_i h; rw [dartDir_mkTriDart] at h
    have := congrArg Fin.val h; dsimp at this; omega

private lemma dartFaceId_mk3_in {W H : ℕ} (v : Fin W × Fin H) (hk : validDir W H v 3)
    (hj : 0 < v.2.1) :
    dartFaceId (mkTriDart v 3 hk) =
      Sum.inr (Sum.inl (⟨v.1.1 - 1, by change 0 < v.1.1 at hk; have := v.1.2; omega⟩,
                        ⟨v.2.1 - 1, by have := v.2.2; omega⟩)) := by
  unfold dartFaceId
  split
  · rename_i h; rw [dartDir_mkTriDart] at h; have := congrArg Fin.val h; dsimp at this; omega
  · rename_i h; rw [dartDir_mkTriDart] at h; have := congrArg Fin.val h; dsimp at this; omega
  · rename_i h; rw [dartDir_mkTriDart] at h; have := congrArg Fin.val h; dsimp at this; omega
  · simp [mkTriDart_fst, hj]
  all_goals
    rename_i h; rw [dartDir_mkTriDart] at h
    have := congrArg Fin.val h; dsimp at this; omega

private lemma dartFaceId_mk3_out {W H : ℕ} (v : Fin W × Fin H) (hk : validDir W H v 3)
    (hj : ¬ 0 < v.2.1) :
    dartFaceId (mkTriDart v 3 hk) = Sum.inr (Sum.inr ()) := by
  unfold dartFaceId
  split
  · rename_i h; rw [dartDir_mkTriDart] at h; have := congrArg Fin.val h; dsimp at this; omega
  · rename_i h; rw [dartDir_mkTriDart] at h; have := congrArg Fin.val h; dsimp at this; omega
  · rename_i h; rw [dartDir_mkTriDart] at h; have := congrArg Fin.val h; dsimp at this; omega
  · simp [mkTriDart_fst, hj]
  all_goals
    rename_i h; rw [dartDir_mkTriDart] at h
    have := congrArg Fin.val h; dsimp at this; omega

private lemma dartFaceId_mk4 {W H : ℕ} (v : Fin W × Fin H) (hk : validDir W H v 4) :
    dartFaceId (mkTriDart v 4 hk) =
      Sum.inl (⟨v.1.1 - 1, by change 0 < v.1.1 ∧ 0 < v.2.1 at hk; have := v.1.2; omega⟩,
               ⟨v.2.1 - 1, by change 0 < v.1.1 ∧ 0 < v.2.1 at hk; have := v.2.2; omega⟩) := by
  unfold dartFaceId
  split
  · rename_i h; rw [dartDir_mkTriDart] at h; have := congrArg Fin.val h; dsimp at this; omega
  · rename_i h; rw [dartDir_mkTriDart] at h; have := congrArg Fin.val h; dsimp at this; omega
  · rename_i h; rw [dartDir_mkTriDart] at h; have := congrArg Fin.val h; dsimp at this; omega
  · rename_i h; rw [dartDir_mkTriDart] at h; have := congrArg Fin.val h; dsimp at this; omega
  · rfl
  · rename_i h; rw [dartDir_mkTriDart] at h; have := congrArg Fin.val h; dsimp at this; omega

private lemma dartFaceId_mk5_in {W H : ℕ} (v : Fin W × Fin H) (hk : validDir W H v 5)
    (hi : v.1.1 + 1 < W) :
    dartFaceId (mkTriDart v 5 hk) =
      Sum.inr (Sum.inl (⟨v.1.1, by omega⟩,
                        ⟨v.2.1 - 1, by change 0 < v.2.1 at hk; have := v.2.2; omega⟩)) := by
  unfold dartFaceId
  split
  · rename_i h; rw [dartDir_mkTriDart] at h; have := congrArg Fin.val h; dsimp at this; omega
  · rename_i h; rw [dartDir_mkTriDart] at h; have := congrArg Fin.val h; dsimp at this; omega
  · rename_i h; rw [dartDir_mkTriDart] at h; have := congrArg Fin.val h; dsimp at this; omega
  · rename_i h; rw [dartDir_mkTriDart] at h; have := congrArg Fin.val h; dsimp at this; omega
  · rename_i h; rw [dartDir_mkTriDart] at h; have := congrArg Fin.val h; dsimp at this; omega
  · simp [mkTriDart_fst, hi]

private lemma dartFaceId_mk5_out {W H : ℕ} (v : Fin W × Fin H) (hk : validDir W H v 5)
    (hi : ¬ v.1.1 + 1 < W) :
    dartFaceId (mkTriDart v 5 hk) = Sum.inr (Sum.inr ()) := by
  unfold dartFaceId
  split
  · rename_i h; rw [dartDir_mkTriDart] at h; have := congrArg Fin.val h; dsimp at this; omega
  · rename_i h; rw [dartDir_mkTriDart] at h; have := congrArg Fin.val h; dsimp at this; omega
  · rename_i h; rw [dartDir_mkTriDart] at h; have := congrArg Fin.val h; dsimp at this; omega
  · rename_i h; rw [dartDir_mkTriDart] at h; have := congrArg Fin.val h; dsimp at this; omega
  · rename_i h; rw [dartDir_mkTriDart] at h; have := congrArg Fin.val h; dsimp at this; omega
  · simp [mkTriDart_fst, hi]

/-- Helper: concrete evaluation of `nextAroundFace` on `mkTriDart v k hk`. -/
private lemma nextAroundFace_mkTriDart_eq {W H : ℕ}
    {v w : Fin W × Fin H} {k k' : Fin 6}
    (hk : validDir W H v k) (hk' : validDir W H w k')
    (hsnd : (mkTriDart v k hk).snd = w)
    (hprev : prevPred6 (validDir W H w) (k + 3) = k') :
    (triRotSystem W H).nextAroundFace (mkTriDart v k hk) = mkTriDart w k' hk' := by
  rw [triRotSystem_nextAroundFace]
  apply triDart_ext
  · rw [mkTriDart_fst, mkTriDart_fst, hsnd]
  · rw [dartDir_mkTriDart, dartDir_mkTriDart, dartDir_mkTriDart, hsnd, hprev]

private lemma prevPred6_step1 {P : Fin 6 → Prop} [DecidablePred P] {k : Fin 6}
    (h1 : P (k + 5)) : prevPred6 P k = k + 5 := by
  simp [prevPred6, h1]

private lemma prevPred6_step3 {P : Fin 6 → Prop} [DecidablePred P] {k : Fin 6}
    (h1 : ¬ P (k + 5)) (h2 : ¬ P (k + 4)) (h3 : P (k + 3)) : prevPred6 P k = k + 3 := by
  simp [prevPred6, h1, h2, h3]

private lemma prevPred6_step4 {P : Fin 6 → Prop} [DecidablePred P] {k : Fin 6}
    (h1 : ¬ P (k + 5)) (h2 : ¬ P (k + 4)) (h3 : ¬ P (k + 3)) (h4 : P (k + 2)) :
    prevPred6 P k = k + 2 := by
  simp [prevPred6, h1, h2, h3, h4]

private lemma prevPred6_step5 {P : Fin 6 → Prop} [DecidablePred P] {k : Fin 6}
    (h1 : ¬ P (k + 5)) (h2 : ¬ P (k + 4)) (h3 : ¬ P (k + 3)) (h4 : ¬ P (k + 2))
    (h5 : P (k + 1)) : prevPred6 P k = k + 1 := by
  simp [prevPred6, h1, h2, h3, h4, h5]

/-- `nextAroundFace` steps for lower-right triangle `L(i, j)` (`i + 1 < W, j + 1 < H`). -/
private lemma triGrid_lowerTri_step1 {W H : ℕ} (i j : ℕ) (hi : i + 1 < W) (hj : j + 1 < H) :
    (triRotSystem W H).nextAroundFace
      (mkTriDart (⟨i, by omega⟩, ⟨j, by omega⟩) 0 hi) =
      mkTriDart (⟨i + 1, hi⟩, ⟨j, by omega⟩) 2 hj := by
  apply nextAroundFace_mkTriDart_eq _ _ rfl
  exact prevPred6_step1 hj

private lemma triGrid_lowerTri_step2 {W H : ℕ} (i j : ℕ) (hi : i + 1 < W) (hj : j + 1 < H) :
    (triRotSystem W H).nextAroundFace
      (mkTriDart (⟨i + 1, hi⟩, ⟨j, by omega⟩) 2 hj) =
      mkTriDart (⟨i + 1, hi⟩, ⟨j + 1, hj⟩) 4 (by change 0 < i + 1 ∧ 0 < j + 1; omega) := by
  apply nextAroundFace_mkTriDart_eq _ _ rfl
  exact prevPred6_step1 (by change 0 < i + 1 ∧ 0 < j + 1; omega)

private lemma triGrid_lowerTri_step3 {W H : ℕ} (i j : ℕ) (hi : i + 1 < W) (hj : j + 1 < H) :
    (triRotSystem W H).nextAroundFace
      (mkTriDart (⟨i + 1, hi⟩, ⟨j + 1, hj⟩) 4 (by change 0 < i + 1 ∧ 0 < j + 1; omega)) =
      mkTriDart (⟨i, by omega⟩, ⟨j, by omega⟩) 0 hi := by
  apply nextAroundFace_mkTriDart_eq _ _ (by ext <;> simp [mkTriDart])
  exact prevPred6_step1 hi

/-- `nextAroundFace` steps for upper-left triangle `U(i, j)` (`i + 1 < W, j + 1 < H`). -/
private lemma triGrid_upperTri_step1 {W H : ℕ} (i j : ℕ) (hi : i + 1 < W) (hj : j + 1 < H) :
    (triRotSystem W H).nextAroundFace
      (mkTriDart (⟨i, by omega⟩, ⟨j, by omega⟩) 1 ⟨hi, hj⟩) =
      mkTriDart (⟨i + 1, hi⟩, ⟨j + 1, hj⟩) 3 (by change 0 < i + 1; omega) := by
  apply nextAroundFace_mkTriDart_eq _ _ rfl
  exact prevPred6_step1 (by change 0 < i + 1; omega)

private lemma triGrid_upperTri_step2 {W H : ℕ} (i j : ℕ) (hi : i + 1 < W) (hj : j + 1 < H) :
    (triRotSystem W H).nextAroundFace
      (mkTriDart (⟨i + 1, hi⟩, ⟨j + 1, hj⟩) 3 (by change 0 < i + 1; omega)) =
      mkTriDart (⟨i, by omega⟩, ⟨j + 1, hj⟩) 5 (by change 0 < j + 1; omega) := by
  apply nextAroundFace_mkTriDart_eq _ _ (by ext <;> simp [mkTriDart])
  exact prevPred6_step1 (by change 0 < j + 1; omega)

private lemma triGrid_upperTri_step3 {W H : ℕ} (i j : ℕ) (hi : i + 1 < W) (hj : j + 1 < H) :
    (triRotSystem W H).nextAroundFace
      (mkTriDart (⟨i, by omega⟩, ⟨j + 1, hj⟩) 5 (by change 0 < j + 1; omega)) =
      mkTriDart (⟨i, by omega⟩, ⟨j, by omega⟩) 1 ⟨hi, hj⟩ := by
  apply nextAroundFace_mkTriDart_eq _ _ (by ext <;> simp [mkTriDart])
  exact prevPred6_step1 ⟨hi, hj⟩

/-- `nextAroundFace` along the outer boundary (`2 ≤ W, 2 ≤ H`). -/
private lemma triGrid_outer_bottom_step {W H : ℕ} (i : ℕ) (hi0 : 0 < i) (hiW : i + 1 < W)
    (hH : 2 ≤ H) :
    (triRotSystem W H).nextAroundFace
      (mkTriDart (⟨i + 1, hiW⟩, ⟨0, by omega⟩) 3 (by change 0 < i + 1; omega)) =
      mkTriDart (⟨i, by omega⟩, ⟨0, by omega⟩) 3 hi0 := by
  apply nextAroundFace_mkTriDart_eq _ _ (by ext <;> simp [mkTriDart])
  exact prevPred6_step3 (by change ¬ (0 < 0); omega) (by change ¬ (0 < i ∧ 0 < 0); omega) hi0

private lemma triGrid_outer_bottom_corner {W H : ℕ} (hW : 2 ≤ W) (hH : 2 ≤ H) :
    (triRotSystem W H).nextAroundFace
      (mkTriDart (⟨1, by omega⟩, ⟨0, by omega⟩) 3 (by change 0 < 1; omega)) =
      mkTriDart (⟨0, by omega⟩, ⟨0, by omega⟩) 2 (by change 0 + 1 < H; omega) := by
  apply nextAroundFace_mkTriDart_eq _ _ (by ext <;> simp [mkTriDart])
  exact prevPred6_step4 (by change ¬ (0 < 0); omega) (by change ¬ (0 < 0 ∧ 0 < 0); omega)
    (by change ¬ (0 < 0); omega) (by change 0 + 1 < H; omega)

private lemma triGrid_outer_left_step {W H : ℕ} (j : ℕ) (hjH : j + 2 < H) (hW : 2 ≤ W) :
    (triRotSystem W H).nextAroundFace
      (mkTriDart (⟨0, by omega⟩, ⟨j, by omega⟩) 2 (by change j + 1 < H; omega)) =
      mkTriDart (⟨0, by omega⟩, ⟨j + 1, by omega⟩) 2 (by change j + 1 + 1 < H; omega) := by
  apply nextAroundFace_mkTriDart_eq _ _ rfl
  exact prevPred6_step3 (by change ¬ (0 < 0 ∧ 0 < j + 1); omega)
    (by change ¬ (0 < 0); omega) (by change j + 1 + 1 < H; omega)

private lemma triGrid_outer_left_corner {W H : ℕ} (hW : 2 ≤ W) (hH : 2 ≤ H) :
    (triRotSystem W H).nextAroundFace
      (mkTriDart (⟨0, by omega⟩, ⟨H - 2, by omega⟩) 2 (by change H - 2 + 1 < H; omega)) =
      mkTriDart (⟨0, by omega⟩, ⟨H - 1, by omega⟩) 0 (by change 0 + 1 < W; omega) := by
  apply nextAroundFace_mkTriDart_eq _ _ (by ext <;> (simp [mkTriDart]; try omega))
  exact prevPred6_step5 (by change ¬ (0 < 0 ∧ 0 < H - 1); omega)
    (by change ¬ (0 < 0); omega) (by change ¬ (H - 1 + 1 < H); omega)
    (by change ¬ (0 + 1 < W ∧ H - 1 + 1 < H); omega) (by change 0 + 1 < W; omega)

private lemma triGrid_outer_top_step {W H : ℕ} (i : ℕ) (hiW : i + 2 < W) (hH : 2 ≤ H) :
    (triRotSystem W H).nextAroundFace
      (mkTriDart (⟨i, by omega⟩, ⟨H - 1, by omega⟩) 0 (by change i + 1 < W; omega)) =
      mkTriDart (⟨i + 1, by omega⟩, ⟨H - 1, by omega⟩) 0 (by change i + 1 + 1 < W; omega) := by
  apply nextAroundFace_mkTriDart_eq _ _ rfl
  exact prevPred6_step3 (by change ¬ (H - 1 + 1 < H); omega)
    (by change ¬ (i + 1 + 1 < W ∧ H - 1 + 1 < H); omega) (by change i + 1 + 1 < W; omega)

private lemma triGrid_outer_top_corner {W H : ℕ} (hW : 2 ≤ W) (hH : 2 ≤ H) :
    (triRotSystem W H).nextAroundFace
      (mkTriDart (⟨W - 2, by omega⟩, ⟨H - 1, by omega⟩) 0 (by change W - 2 + 1 < W; omega)) =
      mkTriDart (⟨W - 1, by omega⟩, ⟨H - 1, by omega⟩) 5 (by change 0 < H - 1; omega) := by
  apply nextAroundFace_mkTriDart_eq _ _ (by ext <;> (simp [mkTriDart]; try omega))
  exact prevPred6_step4 (by change ¬ (H - 1 + 1 < H); omega)
    (by change ¬ (W - 1 + 1 < W ∧ H - 1 + 1 < H); omega)
    (by change ¬ (W - 1 + 1 < W); omega) (by change 0 < H - 1; omega)

private lemma triGrid_outer_right_step {W H : ℕ} (j : ℕ) (hj0 : 0 < j) (hjH : j + 1 < H)
    (hW : 2 ≤ W) :
    (triRotSystem W H).nextAroundFace
      (mkTriDart (⟨W - 1, by omega⟩, ⟨j + 1, hjH⟩) 5 (by change 0 < j + 1; omega)) =
      mkTriDart (⟨W - 1, by omega⟩, ⟨j, by omega⟩) 5 hj0 := by
  apply nextAroundFace_mkTriDart_eq _ _ (by ext <;> simp [mkTriDart])
  exact prevPred6_step3 (by change ¬ (W - 1 + 1 < W ∧ j + 1 < H); omega)
    (by change ¬ (W - 1 + 1 < W); omega) hj0

private lemma triGrid_outer_right_corner {W H : ℕ} (hW : 2 ≤ W) (hH : 2 ≤ H) :
    (triRotSystem W H).nextAroundFace
      (mkTriDart (⟨W - 1, by omega⟩, ⟨1, by omega⟩) 5 (by change 0 < 1; omega)) =
      mkTriDart (⟨W - 1, by omega⟩, ⟨0, by omega⟩) 3 (by change 0 < W - 1; omega) := by
  apply nextAroundFace_mkTriDart_eq _ _ (by ext <;> simp [mkTriDart])
  exact prevPred6_step5 (by change ¬ (W - 1 + 1 < W ∧ 0 + 1 < H); omega)
    (by change ¬ (W - 1 + 1 < W); omega) (by change ¬ (0 < 0); omega)
    (by change ¬ (0 < W - 1 ∧ 0 < 0); omega) (by change 0 < W - 1; omega)

private lemma dartFaceId_nextAroundFace_mk {W H : ℕ} (hW : 2 ≤ W) (hH : 2 ≤ H)
    (v : Fin W × Fin H) (k : Fin 6) (hk : validDir W H v k) :
    dartFaceId ((triRotSystem W H).nextAroundFace (mkTriDart v k hk)) =
      dartFaceId (mkTriDart v k hk) := by
  rcases v with ⟨⟨i, hiW⟩, ⟨j, hjH⟩⟩
  revert hk
  refine fin6_cases
    (P := fun k => ∀ hk,
      dartFaceId ((triRotSystem W H).nextAroundFace (mkTriDart (⟨i, hiW⟩, ⟨j, hjH⟩) k hk)) =
        dartFaceId (mkTriDart (⟨i, hiW⟩, ⟨j, hjH⟩) k hk))
    ?_ ?_ ?_ ?_ ?_ ?_ k
  · -- k = 0 (E)
    intro hk
    have hk' : i + 1 < W := hk
    by_cases hj : j + 1 < H
    · rw [triGrid_lowerTri_step1 i j hk' hj, dartFaceId_mk2_in _ _ (by change 0 < i + 1; omega),
          dartFaceId_mk0_in _ _ hj]
      simp
    · have hj_eq : j = H - 1 := by omega
      subst hj_eq
      by_cases hi2 : i + 2 < W
      · rw [triGrid_outer_top_step i hi2 hH, dartFaceId_mk0_out _ _ hj, dartFaceId_mk0_out _ _ hj]
      · have hi_eq : i = W - 2 := by omega
        subst hi_eq
        rw [triGrid_outer_top_corner hW hH,
            dartFaceId_mk5_out _ _ (by change ¬ (W - 1 + 1 < W); omega),
            dartFaceId_mk0_out _ _ hj]
  · -- k = 1 (NE)
    intro hk
    have hk' : i + 1 < W ∧ j + 1 < H := hk
    rw [triGrid_upperTri_step1 i j hk'.1 hk'.2, dartFaceId_mk3_in _ _ (by change 0 < j + 1; omega),
        dartFaceId_mk1]
    simp
  · -- k = 2 (N)
    intro hk
    have hk' : j + 1 < H := hk
    by_cases hi : 0 < i
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [triGrid_lowerTri_step2 i' j hiW hk', dartFaceId_mk4,
          dartFaceId_mk2_in _ _ (by change 0 < i' + 1; omega)]
      simp
    · have hi_eq : i = 0 := by omega
      subst hi_eq
      by_cases hj2 : j + 2 < H
      · rw [triGrid_outer_left_step j hj2 hW, dartFaceId_mk2_out _ _ (by change ¬ (0 < 0); omega),
            dartFaceId_mk2_out _ _ (by change ¬ (0 < 0); omega)]
      · have hj_eq : j = H - 2 := by omega
        subst hj_eq
        rw [triGrid_outer_left_corner hW hH,
            dartFaceId_mk0_out _ _ (by change ¬ (H - 1 + 1 < H); omega),
            dartFaceId_mk2_out _ _ (by change ¬ (0 < 0); omega)]
  · -- k = 3 (W)
    intro hk
    have hk' : 0 < i := hk
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    by_cases hj : 0 < j
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [triGrid_upperTri_step2 i' j' hiW hjH, dartFaceId_mk5_in _ _ (by change i' + 1 < W; omega),
          dartFaceId_mk3_in _ _ (by change 0 < j' + 1; omega)]
      simp
    · have hj_eq : j = 0 := by omega
      subst hj_eq
      by_cases hi'0 : 0 < i'
      · rw [triGrid_outer_bottom_step i' hi'0 hiW hH,
            dartFaceId_mk3_out _ _ (by change ¬ (0 < 0); omega),
            dartFaceId_mk3_out _ _ (by change ¬ (0 < 0); omega)]
      · have hi'_eq : i' = 0 := by omega
        subst hi'_eq
        rw [triGrid_outer_bottom_corner hW hH,
            dartFaceId_mk2_out _ _ (by change ¬ (0 < 0); omega),
            dartFaceId_mk3_out _ _ (by change ¬ (0 < 0); omega)]
  · -- k = 4 (SW)
    intro hk
    have hk' : 0 < i ∧ 0 < j := hk
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [triGrid_lowerTri_step3 i' j' hiW hjH, dartFaceId_mk0_in _ _ hjH, dartFaceId_mk4]
    simp
  · -- k = 5 (S)
    intro hk
    have hk' : 0 < j := hk
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    by_cases hi : i + 1 < W
    · rw [triGrid_upperTri_step3 i j' hi hjH, dartFaceId_mk1, dartFaceId_mk5_in _ _ hi]
      simp
    · have hi_eq : i = W - 1 := by omega
      subst hi_eq
      by_cases hj'0 : 0 < j'
      · rw [triGrid_outer_right_step j' hj'0 hjH hW,
            dartFaceId_mk5_out _ _ (by change ¬ (W - 1 + 1 < W); omega),
            dartFaceId_mk5_out _ _ (by change ¬ (W - 1 + 1 < W); omega)]
      · have hj'_eq : j' = 0 := by omega
        subst hj'_eq
        rw [triGrid_outer_right_corner hW hH,
            dartFaceId_mk3_out _ _ (by change ¬ (0 < 0); omega),
            dartFaceId_mk5_out _ _ (by change ¬ (W - 1 + 1 < W); omega)]

/-- `dartFaceId` is invariant under `nextAroundFace` when `2 ≤ W, 2 ≤ H`. -/
private lemma dartFaceId_nextAroundFace {W H : ℕ} (hW : 2 ≤ W) (hH : 2 ≤ H)
    (d : (triGrid W H).Dart) :
    dartFaceId ((triRotSystem W H).nextAroundFace d) = dartFaceId d := by
  rw [← mkTriDart_dartDir d]
  exact dartFaceId_nextAroundFace_mk hW hH d.fst (dartDir d) (dartDir_valid d)

/-- Canonical representative dart for each face index (`2 ≤ W, 2 ≤ H`). -/
private def faceRepDart {W H : ℕ} (hW : 2 ≤ W) (hH : 2 ≤ H) :
    TriFaceIdx W H → (triGrid W H).Dart
  | Sum.inl (i, j) =>
      mkTriDart (⟨i.1, by omega⟩, ⟨j.1, by omega⟩) 0 (by change i.1 + 1 < W; omega)
  | Sum.inr (Sum.inl (i, j)) =>
      mkTriDart (⟨i.1, by omega⟩, ⟨j.1, by omega⟩) 1
        (by change i.1 + 1 < W ∧ j.1 + 1 < H; omega)
  | Sum.inr (Sum.inr ()) =>
      mkTriDart (⟨0, by omega⟩, ⟨0, by omega⟩) 2 (by change 0 + 1 < H; omega)

private lemma dartFaceId_faceRepDart {W H : ℕ} (hW : 2 ≤ W) (hH : 2 ≤ H)
    (f : TriFaceIdx W H) :
    dartFaceId (faceRepDart hW hH f) = f := by
  rcases f with ⟨i, j⟩ | ⟨i, j⟩ | ⟨⟩
  · dsimp [faceRepDart]
    rw [dartFaceId_mk0_in _ _ (by change j.1 + 1 < H; omega)]
  · dsimp [faceRepDart]
    rw [dartFaceId_mk1]
  · dsimp [faceRepDart]
    rw [dartFaceId_mk2_out _ _ (by change ¬ (0 < 0); omega)]

private lemma sameCycle_faceRepDart_mk {W H : ℕ} (hW : 2 ≤ W) (hH : 2 ≤ H)
    (v : Fin W × Fin H) (k : Fin 6) (hk : validDir W H v k) :
    (triRotSystem W H).nextAroundFace.SameCycle (mkTriDart v k hk)
      (faceRepDart hW hH (dartFaceId (mkTriDart v k hk))) := by
  let f := (triRotSystem W H).nextAroundFace
  have hstep : ∀ a b, f a = b → f.SameCycle a b := fun a b h => ⟨1, by simpa using h⟩
  let repOuter : (triGrid W H).Dart :=
    mkTriDart (⟨0, by omega⟩, ⟨0, by omega⟩) 2 (by change 0 + 1 < H; omega)
  have hbot : ∀ i (hi : 0 < i) (hiW : i < W),
      f.SameCycle (mkTriDart (⟨i, hiW⟩, ⟨0, by omega⟩) 3 hi) repOuter := by
    intro i
    induction i with
    | zero => intro hi; omega
    | succ i ih =>
      intro _ hiW
      by_cases hi0 : 0 < i
      · exact (hstep _ _ (triGrid_outer_bottom_step i hi0 hiW hH)).trans (ih hi0 (by omega))
      · have hi_eq : i = 0 := by omega
        subst hi_eq
        exact hstep _ _ (triGrid_outer_bottom_corner hW hH)
  have hright : ∀ j (hj : 0 < j) (hjH : j < H),
      f.SameCycle (mkTriDart (⟨W - 1, by omega⟩, ⟨j, hjH⟩) 5 hj) repOuter := by
    intro j
    induction j with
    | zero => intro hj; omega
    | succ j ih =>
      intro _ hjH
      by_cases hj0 : 0 < j
      · exact (hstep _ _ (triGrid_outer_right_step j hj0 hjH hW)).trans (ih hj0 (by omega))
      · have hj_eq : j = 0 := by omega
        subst hj_eq
        exact (hstep _ _ (triGrid_outer_right_corner hW hH)).trans
          (hbot (W - 1) (by omega) (by omega))
  have htop : ∀ m (i : ℕ) (hiW : i + 1 < W), W - 1 - i ≤ m →
      f.SameCycle (mkTriDart (⟨i, by omega⟩, ⟨H - 1, by omega⟩) 0 hiW) repOuter := by
    intro m
    induction m with
    | zero => intro i hiW hm; omega
    | succ m ih =>
      intro i hiW hm
      by_cases hi2 : i + 2 < W
      · exact (hstep _ _ (triGrid_outer_top_step i hi2 hH)).trans (ih (i + 1) hi2 (by omega))
      · have hi_eq : i = W - 2 := by omega
        subst hi_eq
        exact (hstep _ _ (triGrid_outer_top_corner hW hH)).trans
          (hright (H - 1) (by omega) (by omega))
  have hleft : ∀ m (j : ℕ) (hjH : j + 1 < H), H - 1 - j ≤ m →
      f.SameCycle (mkTriDart (⟨0, by omega⟩, ⟨j, by omega⟩) 2 hjH) repOuter := by
    intro m
    induction m with
    | zero => intro j hjH hm; omega
    | succ m ih =>
      intro j hjH hm
      by_cases hj2 : j + 2 < H
      · exact (hstep _ _ (triGrid_outer_left_step j hj2 hW)).trans (ih (j + 1) hj2 (by omega))
      · have hj_eq : j = H - 2 := by omega
        subst hj_eq
        exact (hstep _ _ (triGrid_outer_left_corner hW hH)).trans
          (htop W 0 (by omega) (by omega))
  rcases v with ⟨⟨i, hiW⟩, ⟨j, hjH⟩⟩
  revert hk
  refine fin6_cases
    (P := fun k => ∀ hk,
      (triRotSystem W H).nextAroundFace.SameCycle (mkTriDart (⟨i, hiW⟩, ⟨j, hjH⟩) k hk)
        (faceRepDart hW hH (dartFaceId (mkTriDart (⟨i, hiW⟩, ⟨j, hjH⟩) k hk))))
    ?_ ?_ ?_ ?_ ?_ ?_ k
  · -- k = 0 (E)
    intro hk
    have hk' : i + 1 < W := hk
    by_cases hj : j + 1 < H
    · rw [dartFaceId_mk0_in _ _ hj]
      exact Equiv.Perm.SameCycle.refl _ _
    · have hj_eq : j = H - 1 := by omega
      subst hj_eq
      rw [dartFaceId_mk0_out _ _ hj]
      exact htop W i hk' (by omega)
  · -- k = 1 (NE)
    intro hk
    rw [dartFaceId_mk1]
    exact Equiv.Perm.SameCycle.refl _ _
  · -- k = 2 (N)
    intro hk
    have hk' : j + 1 < H := hk
    by_cases hi : 0 < i
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [dartFaceId_mk2_in _ _ (by change 0 < i' + 1; omega)]
      exact (hstep _ _ (triGrid_lowerTri_step2 i' j hiW hk')).trans
        (hstep _ _ (triGrid_lowerTri_step3 i' j hiW hk'))
    · have hi_eq : i = 0 := by omega
      subst hi_eq
      rw [dartFaceId_mk2_out _ _ (by change ¬ (0 < 0); omega)]
      exact hleft H j hk' (by omega)
  · -- k = 3 (W)
    intro hk
    have hk' : 0 < i := hk
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    by_cases hj : 0 < j
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [dartFaceId_mk3_in _ _ (by change 0 < j' + 1; omega)]
      exact (hstep _ _ (triGrid_upperTri_step2 i' j' hiW hjH)).trans
        (hstep _ _ (triGrid_upperTri_step3 i' j' hiW hjH))
    · have hj_eq : j = 0 := by omega
      subst hj_eq
      rw [dartFaceId_mk3_out _ _ (by change ¬ (0 < 0); omega)]
      exact hbot (i' + 1) (by omega) hiW
  · -- k = 4 (SW)
    intro hk
    have hk' : 0 < i ∧ 0 < j := hk
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [dartFaceId_mk4]
    exact hstep _ _ (triGrid_lowerTri_step3 i' j' hiW hjH)
  · -- k = 5 (S)
    intro hk
    have hk' : 0 < j := hk
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    by_cases hi : i + 1 < W
    · rw [dartFaceId_mk5_in _ _ hi]
      exact hstep _ _ (triGrid_upperTri_step3 i j' hi hjH)
    · have hi_eq : i = W - 1 := by omega
      subst hi_eq
      rw [dartFaceId_mk5_out _ _ (by change ¬ (W - 1 + 1 < W); omega)]
      exact hright (j' + 1) (by omega) hjH

/-- Every dart is in the same `nextAroundFace` cycle as `faceRepDart (dartFaceId d)`. -/
private lemma sameCycle_faceRepDart {W H : ℕ} (hW : 2 ≤ W) (hH : 2 ≤ H)
    (d : (triGrid W H).Dart) :
    (triRotSystem W H).nextAroundFace.SameCycle d (faceRepDart hW hH (dartFaceId d)) := by
  rw [← mkTriDart_dartDir d]
  exact sameCycle_faceRepDart_mk hW hH d.fst (dartDir d) (dartDir_valid d)

/-- Exact face count of `triRotSystem W H` for `2 ≤ W, 2 ≤ H`. -/
private lemma triRotSystem_card_face {W H : ℕ} (hW : 2 ≤ W) (hH : 2 ≤ H) :
    Nat.card (triRotSystem W H).Face = 2 * (W - 1) * (H - 1) + 1 := by
  have hinv_zpow : ∀ (z : ℤ) (d : (triGrid W H).Dart),
      dartFaceId (((triRotSystem W H).nextAroundFace ^ z) d) = dartFaceId d := by
    intro z
    induction z using Int.induction_on with
    | zero => intro d; simp
    | succ n ih =>
      intro d
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, Equiv.Perm.mul_apply, zpow_one]
      rw [dartFaceId_nextAroundFace hW hH, ih]
    | pred n ih =>
      intro d
      have h1 : dartFaceId ((triRotSystem W H).nextAroundFace
          (((triRotSystem W H).nextAroundFace ^ (-(n : ℤ) - 1)) d)) =
          dartFaceId (((triRotSystem W H).nextAroundFace ^ (-(n : ℤ) - 1)) d) :=
        dartFaceId_nextAroundFace hW hH _
      have h2 : (triRotSystem W H).nextAroundFace
          (((triRotSystem W H).nextAroundFace ^ (-(n : ℤ) - 1)) d) =
          ((triRotSystem W H).nextAroundFace ^ (-(n : ℤ))) d := by
        rw [← Equiv.Perm.mul_apply, ← zpow_one_add, show 1 + (-(n : ℤ) - 1) = -(n : ℤ) by ring]
      rw [h2, ih] at h1
      exact h1.symm
  let e : (triRotSystem W H).Face ≃ TriFaceIdx W H :=
    { toFun := Quotient.lift dartFaceId (by
        intro d₁ d₂ ⟨z, hz⟩
        rw [← hz, hinv_zpow])
      invFun := fun f => Quotient.mk _ (faceRepDart hW hH f)
      left_inv := fun q => by
        induction q using Quotient.inductionOn with
        | h d =>
          exact Quotient.sound (sameCycle_faceRepDart hW hH d).symm
      right_inv := fun f => dartFaceId_faceRepDart hW hH f }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  simp only [TriFaceIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  ring

/-- Connectedness of `triGrid W H` for `1 ≤ W, 1 ≤ H`. -/
private lemma triGrid_connected {W H : ℕ} (hW : 1 ≤ W) (hH : 1 ≤ H) :
    (triGrid W H).Connected := by
  haveI : Nonempty (Fin W × Fin H) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  refine SimpleGraph.Connected.mk fun p q => ?_
  suffices h0 : ∀ r : Fin W × Fin H, (triGrid W H).Reachable r (⟨0, by omega⟩, ⟨0, by omega⟩) by
    exact (h0 p).trans (h0 q).symm
  rintro ⟨⟨i, hiW⟩, ⟨j, hjH⟩⟩
  have hcol : ∀ (a : ℕ) (ha : a < W),
      (triGrid W H).Reachable (⟨a, ha⟩, ⟨j, hjH⟩) (⟨0, by omega⟩, ⟨j, hjH⟩) := by
    intro a
    induction a with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ a ih =>
      intro ha
      have hadj : (triGrid W H).Adj (⟨a + 1, ha⟩, ⟨j, hjH⟩) (⟨a, by omega⟩, ⟨j, hjH⟩) :=
        Or.inr (Or.inl ⟨rfl, rfl⟩)
      exact hadj.reachable.trans (ih (by omega))
  have hrow : ∀ (b : ℕ) (hb : b < H),
      (triGrid W H).Reachable (⟨0, by omega⟩, ⟨b, hb⟩) (⟨0, by omega⟩, ⟨0, by omega⟩) := by
    intro b
    induction b with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ b ih =>
      intro hb
      have hadj : (triGrid W H).Adj (⟨0, by omega⟩, ⟨b + 1, hb⟩) (⟨0, by omega⟩, ⟨b, by omega⟩) :=
        Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      exact hadj.reachable.trans (ih (by omega))
  exact (hcol i hiW).trans (hrow j hjH)

/-- No vertex of `triGrid W H` is isolated when `2 ≤ W, 2 ≤ H`. -/
private lemma triGrid_not_isolated {W H : ℕ} (hW : 2 ≤ W) (_hH : 2 ≤ H)
    (v : Fin W × Fin H) : ¬ (triGrid W H).IsIsolated v := by
  intro hiso
  by_cases hi : v.1.1 + 1 < W
  · exact hiso (⟨v.1.1 + 1, hi⟩, v.2) (Or.inl ⟨rfl, rfl⟩)
  · exact hiso (⟨v.1.1 - 1, by omega⟩, v.2) (Or.inr (Or.inl ⟨by dsimp; omega, rfl⟩))

/-- Exact edge count of `triGrid W H` via explicit partition into horizontal, vertical, and
diagonal edges. -/
private lemma triGrid_card_edgeSet {W H : ℕ} (hW : 1 ≤ W) (hH : 1 ≤ H) :
    Nat.card (triGrid W H).edgeSet = (W - 1) * H + W * (H - 1) + (W - 1) * (H - 1) := by
  let EdgeIdx := (Fin (W - 1) × Fin H) ⊕ (Fin W × Fin (H - 1)) ⊕ (Fin (W - 1) × Fin (H - 1))
  let toEdge : EdgeIdx → (triGrid W H).edgeSet
    | Sum.inl (i, j) =>
        ⟨s((⟨i.1, by omega⟩, j), (⟨i.1 + 1, by omega⟩, j)), Or.inl ⟨rfl, rfl⟩⟩
    | Sum.inr (Sum.inl (i, j)) =>
        ⟨s((i, ⟨j.1, by omega⟩), (i, ⟨j.1 + 1, by omega⟩)), Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    | Sum.inr (Sum.inr (i, j)) =>
        ⟨s((⟨i.1, by omega⟩, ⟨j.1, by omega⟩), (⟨i.1 + 1, by omega⟩, ⟨j.1 + 1, by omega⟩)),
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
  have hinj : Function.Injective toEdge := by
    intro a b hab
    have hval := congrArg Subtype.val hab
    rcases a with ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩ | ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩ | ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩ <;>
    rcases b with ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩ | ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩ | ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩ <;>
    · simp only [toEdge, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Fin.mk.injEq] at hval
      rcases hval with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
        (first | (congr 1; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
               | (congr 2; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
               | omega)
  have hsurj : Function.Surjective toEdge := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ p q =>
      rcases p with ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩
      rcases q with ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩
      change _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _ at he
      dsimp at he
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨Sum.inl (⟨i₁, by omega⟩, ⟨j₁, hj₁⟩), Subtype.ext ?_⟩
        simp [toEdge, h1, h2]
      · refine ⟨Sum.inl (⟨i₂, by omega⟩, ⟨j₂, hj₂⟩), Subtype.ext ?_⟩
        simp [toEdge, Sym2.eq, Sym2.rel_iff', h1, h2]
      · refine ⟨Sum.inr (Sum.inl (⟨i₁, hi₁⟩, ⟨j₁, by omega⟩)), Subtype.ext ?_⟩
        simp [toEdge, h1, h2]
      · refine ⟨Sum.inr (Sum.inl (⟨i₂, hi₂⟩, ⟨j₂, by omega⟩)), Subtype.ext ?_⟩
        simp [toEdge, Sym2.eq, Sym2.rel_iff', h1, h2]
      · refine ⟨Sum.inr (Sum.inr (⟨i₁, by omega⟩, ⟨j₁, by omega⟩)), Subtype.ext ?_⟩
        simp [toEdge, h1, h2]
      · refine ⟨Sum.inr (Sum.inr (⟨i₂, by omega⟩, ⟨j₂, by omega⟩)), Subtype.ext ?_⟩
        simp [toEdge, Sym2.eq, Sym2.rel_iff', h1, h2]
  rw [← Nat.card_congr (Equiv.ofBijective toEdge ⟨hinj, hsurj⟩), Nat.card_eq_fintype_card]
  simp only [EdgeIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- `triGrid W H` is planar for `2 ≤ W, 2 ≤ H`. -/
private theorem triGrid_isPlanar_ge_two (W H : ℕ) (hW : 2 ≤ W) (hH : 2 ≤ H) :
    IsPlanar (triGrid W H) := by
  refine ⟨triRotSystem W H, 0, le_rfl, ?_⟩
  have hW1 : 1 ≤ W := by omega
  have hH1 : 1 ≤ H := by omega
  have hV : Fintype.card (Fin W × Fin H) = W * H := by simp
  have hE : Nat.card (triGrid W H).edgeSet = (W - 1) * H + W * (H - 1) + (W - 1) * (H - 1) :=
    triGrid_card_edgeSet hW1 hH1
  have hFace : Nat.card (triRotSystem W H).Face = 2 * (W - 1) * (H - 1) + 1 :=
    triRotSystem_card_face hW hH
  have hIso : Nat.card {v : Fin W × Fin H // (triGrid W H).IsIsolated v} = 0 := by
    haveI : IsEmpty {v : Fin W × Fin H // (triGrid W H).IsIsolated v} :=
      ⟨fun ⟨v, hv⟩ => triGrid_not_isolated hW hH v hv⟩
    exact Nat.card_eq_zero.mpr (Or.inl ‹_›)
  have hCC : Nat.card (triGrid W H).ConnectedComponent = 1 := by
    have hconn := triGrid_connected hW1 hH1
    haveI : Unique (triGrid W H).ConnectedComponent :=
      { default := (triGrid W H).connectedComponentMk (⟨0, by omega⟩, ⟨0, by omega⟩)
        uniq := fun c => by
          induction c using SimpleGraph.ConnectedComponent.ind with
          | h v => exact SimpleGraph.ConnectedComponent.eq.mpr (hconn v _) }
    exact Nat.card_unique
  rw [RotationSystem.numberOfFaces, hV, hE, hFace, hIso, hCC]
  zify [hW1, hH1]
  ring

end TriGridPlanar

/-- Every triangulated grid `triGrid W H` (`1 ≤ W, 1 ≤ H`) is planar (`IsPlanar`). -/
theorem triGrid_isPlanar (W H : ℕ) (hW : 1 ≤ W) (hH : 1 ≤ H) :
    IsPlanar (triGrid W H) := by
  have _ : 1 ≤ W ∧ 1 ≤ H := ⟨hW, hH⟩
  let W' := max 2 W
  let H' := max 2 H
  have hP : IsPlanar (triGrid W' H') :=
    triGrid_isPlanar_ge_two W' H' (le_max_left 2 W) (le_max_left 2 H)
  let ι : (Fin W × Fin H) ↪ (Fin W' × Fin H') :=
    { toFun := fun p => (Fin.castLE (le_max_right 2 W) p.1, Fin.castLE (le_max_right 2 H) p.2)
      inj' := by
        rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
        simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castLE] at h
        exact Prod.ext (Fin.ext h.1) (Fin.ext h.2) }
  have hcomap : (triGrid W' H').comap ι = triGrid W H := by
    ext p q
    rfl
  rw [← hcomap]
  exact hP.comap ι

/-! ## Section 2: Compactness & Connectedness of 2D Mixed Objects and Branch Unions -/

section PlanarGeometry

/-- Continuous surjection `ℝ → Metric.sphere c r` in `ℝ²`. -/
private noncomputable def circleMap2 (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  c + WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]

private lemma continuous_circleMap2 (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    Continuous (circleMap2 c r) := by
  unfold circleMap2
  refine continuous_const.add ?_
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_const.mul Real.continuous_cos
  · exact continuous_const.mul Real.continuous_sin

private lemma norm_sq_euclid2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma range_circleMap2 (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    Set.range (circleMap2 c r) = Metric.sphere c r := by
  ext x
  simp only [Set.mem_range, Metric.mem_sphere, dist_eq_norm]
  constructor
  · rintro ⟨θ, rfl⟩
    have hsub : circleMap2 c r θ - c = WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ] := by
      unfold circleMap2; abel
    rw [hsub]
    have hsq : ‖(WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
        r ^ 2 := by
      rw [norm_sq_euclid2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsc := Real.cos_sq_add_sin_sq θ
      nlinarith
    have hnn : 0 ≤ ‖(WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ] : EuclideanSpace ℝ (Fin 2))‖ :=
      norm_nonneg _
    nlinarith
  · intro hnorm
    have hsq : (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 = r ^ 2 := by
      have h1 := norm_sq_euclid2 (x - c)
      rw [hnorm] at h1
      simpa [PiLp.sub_apply] using h1.symm
    let u : ℝ := (x 0 - c 0) / r
    let v : ℝ := (x 1 - c 1) / r
    have huv : u ^ 2 + v ^ 2 = 1 := by
      dsimp [u, v]
      field_simp [ne_of_gt hr]
      linarith
    have hu_le : u ≤ 1 := by nlinarith
    have hu_ge : -1 ≤ u := by nlinarith
    by_cases hv : 0 ≤ v
    · refine ⟨Real.arccos u, ?_⟩
      have hcos : Real.cos (Real.arccos u) = u := Real.cos_arccos hu_ge hu_le
      have hsin : Real.sin (Real.arccos u) = v := by
        rw [Real.sin_arccos, show 1 - u ^ 2 = v ^ 2 by linarith, Real.sqrt_sq hv]
      ext i
      fin_cases i
      · simp only [circleMap2, PiLp.add_apply, hcos]
        dsimp [u]; field_simp [ne_of_gt hr]; ring
      · simp only [circleMap2, PiLp.add_apply, hsin]
        dsimp [v]; field_simp [ne_of_gt hr]; ring
    · refine ⟨-Real.arccos u, ?_⟩
      have hcos : Real.cos (-Real.arccos u) = u := by
        rw [Real.cos_neg, Real.cos_arccos hu_ge hu_le]
      have hsin : Real.sin (-Real.arccos u) = v := by
        rw [Real.sin_neg, Real.sin_arccos, show 1 - u ^ 2 = (-v) ^ 2 by linarith,
          Real.sqrt_sq (by linarith)]
        ring
      ext i
      fin_cases i
      · simp only [circleMap2, PiLp.add_apply, hcos]
        dsimp [u]; field_simp [ne_of_gt hr]; ring
      · simp only [circleMap2, PiLp.add_apply, hsin]
        dsimp [v]; field_simp [ne_of_gt hr]; ring

private lemma isCompact_mixedObj2 (isBall : Bool) (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    IsCompact (mixedObj isBall c r) := by
  cases isBall with
  | true => exact isCompact_closedBall c r
  | false => exact isCompact_sphere c r

private lemma isConnected_mixedObj2 (isBall : Bool) (c : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 < r) :
    IsConnected (mixedObj isBall c r) := by
  cases isBall with
  | true =>
    exact (convex_closedBall c r).isConnected (Metric.nonempty_closedBall.mpr hr.le)
  | false =>
    change IsConnected (Metric.sphere c r)
    rw [← range_circleMap2 c hr, ← Set.image_univ]
    exact isConnected_univ.image _ (continuous_circleMap2 c r).continuousOn

/-- A connected branch set `B` in a geometric intersection graph has a connected union. -/
private lemma isConnected_branchUnion {n : ℕ} {Γ : SimpleGraph (Fin n)}
    (obj : Fin n → Set (EuclideanSpace ℝ (Fin 2)))
    (hconn_obj : ∀ v, IsConnected (obj v))
    (hadj_obj : ∀ u v, Γ.Adj u v → (obj u ∩ obj v).Nonempty)
    {B : Finset (Fin n)} (hB_ne : B.Nonempty)
    (hB_conn : (Γ.induce {v : Fin n | v ∈ B}).Connected) :
    IsConnected (⋃ v ∈ B, obj v) := by
  set U : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ v ∈ B, obj v
  obtain ⟨v₀, hv₀⟩ := hB_ne
  have hU_ne : U.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := (hconn_obj v₀).nonempty
    exact ⟨x₀, Set.mem_biUnion hv₀ hx₀⟩
  refine ⟨hU_ne, ?_⟩
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro F₁ F₂ hF₁ hF₂ hcov hdisj
  have hobj_sub : ∀ v ∈ B, obj v ⊆ F₁ ∨ obj v ⊆ F₂ := by
    intro v hv
    have hv_sub : obj v ⊆ F₁ ∪ F₂ := (Set.subset_biUnion_of_mem hv).trans hcov
    have hv_disj : obj v ∩ (F₁ ∩ F₂) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hxv, hxF⟩
      have hxU : x ∈ U := Set.mem_biUnion hv hxv
      have hmem : x ∈ U ∩ (F₁ ∩ F₂) := ⟨hxU, hxF⟩
      rw [hdisj] at hmem
      exact hmem
    exact (isPreconnected_iff_subset_of_disjoint_closed.mp (hconn_obj v).isPreconnected)
      F₁ F₂ hF₁ hF₂ hv_sub hv_disj
  have hwalk_prop : ∀ {s t : {v : Fin n // v ∈ B}}
      (_ : (Γ.induce {v : Fin n | v ∈ B}).Walk s t),
      obj s.1 ⊆ F₁ → obj t.1 ⊆ F₁ := by
    intro s t w
    induction w with
    | nil => exact id
    | @cons a b c hab _ ih =>
      intro ha
      apply ih
      rcases hobj_sub b.1 b.2 with hb1 | hb2
      · exact hb1
      · exfalso
        obtain ⟨z, hza, hzb⟩ := hadj_obj a.1 b.1 hab
        have hzU : z ∈ U := Set.mem_biUnion a.2 hza
        have hzF : z ∈ F₁ ∩ F₂ := ⟨ha hza, hb2 hzb⟩
        have hmem : z ∈ U ∩ (F₁ ∩ F₂) := ⟨hzU, hzF⟩
        rw [hdisj] at hmem
        exact hmem
  rcases hobj_sub v₀ hv₀ with hv₀1 | hv₀2
  · left
    refine Set.iUnion₂_subset fun v hv => ?_
    obtain ⟨w⟩ := hB_conn ⟨v₀, hv₀⟩ ⟨v, hv⟩
    exact hwalk_prop w hv₀1
  · right
    have hwalk_prop2 : ∀ {s t : {v : Fin n // v ∈ B}}
        (_ : (Γ.induce {v : Fin n | v ∈ B}).Walk s t),
        obj s.1 ⊆ F₂ → obj t.1 ⊆ F₂ := by
      intro s t w
      induction w with
      | nil => exact id
      | @cons a b c hab _ ih =>
        intro ha
        apply ih
        rcases hobj_sub b.1 b.2 with hb1 | hb2
        · exfalso
          obtain ⟨z, hza, hzb⟩ := hadj_obj a.1 b.1 hab
          have hzU : z ∈ U := Set.mem_biUnion a.2 hza
          have hzF : z ∈ F₁ ∩ F₂ := ⟨hb1 hzb, ha hza⟩
          have hmem : z ∈ U ∩ (F₁ ∩ F₂) := ⟨hzU, hzF⟩
          rw [hdisj] at hmem
          exact hmem
        · exact hb2
    refine Set.iUnion₂_subset fun v hv => ?_
    obtain ⟨w⟩ := hB_conn ⟨v₀, hv₀⟩ ⟨v, hv⟩
    exact hwalk_prop2 w hv₀2

/-- Positive separation distance between two disjoint nonempty compact sets in a metric space. -/
private lemma exists_pos_dist_of_disjoint_isCompact {X : Type*} [MetricSpace X]
    {K₁ K₂ : Set X} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hne₁ : K₁.Nonempty) (hne₂ : K₂.Nonempty) (hdisj : Disjoint K₁ K₂) :
    ∃ δ > 0, ∀ x ∈ K₁, ∀ y ∈ K₂, δ ≤ dist x y := by
  have hprod : IsCompact (K₁ ×ˢ K₂) := hK₁.prod hK₂
  have hprod_ne : (K₁ ×ˢ K₂).Nonempty := hne₁.prod hne₂
  have hcont : Continuous (fun p : X × X => dist p.1 p.2) :=
    continuous_fst.dist continuous_snd
  obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmin⟩ := hprod.exists_isMinOn hprod_ne hcont.continuousOn
  have hne : x₀ ≠ y₀ := fun h => Set.disjoint_left.mp hdisj hx₀ (h ▸ hy₀)
  refine ⟨dist x₀ y₀, dist_pos.mpr hne, fun x hx y hy => ?_⟩
  exact hmin (Set.mk_mem_prod hx hy)

/-! ## Section 3: Sheared-Brick Tiling and Reduction to a `K_5` Minor of `triGrid` -/

/-- Sheared rectangular brick `(i, j)` of side `ε` shifted by `-(j/2) ε` horizontally. -/
private def shearedBrick (x₀ y₀ ε : ℝ) (i j : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | x₀ + ((i : ℝ) - (j : ℝ) / 2) * ε ≤ p 0 ∧
       p 0 ≤ x₀ + ((i : ℝ) + 1 - (j : ℝ) / 2) * ε ∧
       y₀ + (j : ℝ) * ε ≤ p 1 ∧
       p 1 ≤ y₀ + ((j : ℝ) + 1) * ε}

private lemma isClosed_shearedBrick (x₀ y₀ ε : ℝ) (i j : ℕ) :
    IsClosed (shearedBrick x₀ y₀ ε i j) := by
  have hc0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) => p 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
  have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) => p 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
  unfold shearedBrick
  exact (isClosed_le continuous_const hc0).inter
    ((isClosed_le hc0 continuous_const).inter
      ((isClosed_le continuous_const hc1).inter (isClosed_le hc1 continuous_const)))

private lemma shearedBrick_dist_le {x₀ y₀ ε : ℝ} (hε : 0 < ε) {i j : ℕ}
    {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ shearedBrick x₀ y₀ ε i j) (hq : q ∈ shearedBrick x₀ y₀ ε i j) :
    dist p q ≤ 2 * ε := by
  rcases hp with ⟨hp0l, hp0u, hp1l, hp1u⟩
  rcases hq with ⟨hq0l, hq0u, hq1l, hq1u⟩
  have hdx1 : p 0 - q 0 ≤ ε := by linarith
  have hdx2 : q 0 - p 0 ≤ ε := by linarith
  have hdy1 : p 1 - q 1 ≤ ε := by linarith
  have hdy2 : q 1 - p 1 ≤ ε := by linarith
  have hsq : dist p q ^ 2 ≤ (2 * ε) ^ 2 := by
    rw [dist_eq_norm, norm_sq_euclid2]
    simp only [PiLp.sub_apply]
    nlinarith
  have hdnn : 0 ≤ dist p q := dist_nonneg
  nlinarith

/-- Two sheared bricks intersect only if their grid indices are equal or adjacent in `triGrid`. -/
private lemma shearedBrick_inter_imp_eq_or_adj {W H : ℕ} {x₀ y₀ ε : ℝ} (hε : 0 < ε)
    {p q : Fin W × Fin H}
    (h : (shearedBrick x₀ y₀ ε p.1.1 p.2.1 ∩ shearedBrick x₀ y₀ ε q.1.1 q.2.1).Nonempty) :
    p = q ∨ (triGrid W H).Adj p q := by
  obtain ⟨z, ⟨hp0l, hp0u, hp1l, hp1u⟩, ⟨hq0l, hq0u, hq1l, hq1u⟩⟩ := h
  have hj12 : (p.2.1 : ℝ) ≤ (q.2.1 : ℝ) + 1 := by
    have : (p.2.1 : ℝ) * ε ≤ ((q.2.1 : ℝ) + 1) * ε := by linarith
    exact le_of_mul_le_mul_right this hε
  have hj21 : (q.2.1 : ℝ) ≤ (p.2.1 : ℝ) + 1 := by
    have : (q.2.1 : ℝ) * ε ≤ ((p.2.1 : ℝ) + 1) * ε := by linarith
    exact le_of_mul_le_mul_right this hε
  have hj12' : p.2.1 ≤ q.2.1 + 1 := by exact_mod_cast hj12
  have hj21' : q.2.1 ≤ p.2.1 + 1 := by exact_mod_cast hj21
  have hcase_j : p.2.1 = q.2.1 ∨ p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1 := by omega
  rcases hcase_j with hjeq | hjup | hjdn
  · have hi12 : (p.1.1 : ℝ) ≤ (q.1.1 : ℝ) + 1 := by
      have : ((p.1.1 : ℝ) - (p.2.1 : ℝ) / 2) * ε ≤ ((q.1.1 : ℝ) + 1 - (q.2.1 : ℝ) / 2) * ε := by
        linarith
      have h' := le_of_mul_le_mul_right this hε
      rw [hjeq] at h'
      linarith
    have hi21 : (q.1.1 : ℝ) ≤ (p.1.1 : ℝ) + 1 := by
      have : ((q.1.1 : ℝ) - (q.2.1 : ℝ) / 2) * ε ≤ ((p.1.1 : ℝ) + 1 - (p.2.1 : ℝ) / 2) * ε := by
        linarith
      have h' := le_of_mul_le_mul_right this hε
      rw [hjeq] at h'
      linarith
    have hi12' : p.1.1 ≤ q.1.1 + 1 := by exact_mod_cast hi12
    have hi21' : q.1.1 ≤ p.1.1 + 1 := by exact_mod_cast hi21
    have hcase_i : p.1.1 = q.1.1 ∨ p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1 := by omega
    rcases hcase_i with hieq | hiup | hidn
    · exact Or.inl (Prod.ext (Fin.ext hieq) (Fin.ext hjeq))
    · exact Or.inr (Or.inl ⟨hiup, hjeq⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hidn, hjeq⟩))
  · have hqj : (q.2.1 : ℝ) = (p.2.1 : ℝ) + 1 := by exact_mod_cast hjup.symm
    have hi12 : 2 * (p.1.1 : ℝ) ≤ 2 * (q.1.1 : ℝ) + 1 := by
      have : ((p.1.1 : ℝ) - (p.2.1 : ℝ) / 2) * ε ≤ ((q.1.1 : ℝ) + 1 - (q.2.1 : ℝ) / 2) * ε := by
        linarith
      have h' := le_of_mul_le_mul_right this hε
      linarith
    have hi21 : 2 * (q.1.1 : ℝ) ≤ 2 * (p.1.1 : ℝ) + 3 := by
      have : ((q.1.1 : ℝ) - (q.2.1 : ℝ) / 2) * ε ≤ ((p.1.1 : ℝ) + 1 - (p.2.1 : ℝ) / 2) * ε := by
        linarith
      have h' := le_of_mul_le_mul_right this hε
      linarith
    have hi12' : 2 * p.1.1 ≤ 2 * q.1.1 + 1 := by exact_mod_cast hi12
    have hi21' : 2 * q.1.1 ≤ 2 * p.1.1 + 3 := by exact_mod_cast hi21
    have hcase_i : p.1.1 = q.1.1 ∨ p.1.1 + 1 = q.1.1 := by omega
    rcases hcase_i with hieq | hiup
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hieq, hjup⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hiup, hjup⟩)))))
  · have hpj : (p.2.1 : ℝ) = (q.2.1 : ℝ) + 1 := by exact_mod_cast hjdn.symm
    have hi21 : 2 * (q.1.1 : ℝ) ≤ 2 * (p.1.1 : ℝ) + 1 := by
      have : ((q.1.1 : ℝ) - (q.2.1 : ℝ) / 2) * ε ≤ ((p.1.1 : ℝ) + 1 - (p.2.1 : ℝ) / 2) * ε := by
        linarith
      have h' := le_of_mul_le_mul_right this hε
      linarith
    have hi12 : 2 * (p.1.1 : ℝ) ≤ 2 * (q.1.1 : ℝ) + 3 := by
      have : ((p.1.1 : ℝ) - (p.2.1 : ℝ) / 2) * ε ≤ ((q.1.1 : ℝ) + 1 - (q.2.1 : ℝ) / 2) * ε := by
        linarith
      have h' := le_of_mul_le_mul_right this hε
      linarith
    have hi21' : 2 * q.1.1 ≤ 2 * p.1.1 + 1 := by exact_mod_cast hi21
    have hi12' : 2 * p.1.1 ≤ 2 * q.1.1 + 3 := by exact_mod_cast hi12
    have hcase_i : p.1.1 = q.1.1 ∨ q.1.1 + 1 = p.1.1 := by omega
    rcases hcase_i with hieq | hidn
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hieq, hjdn⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hidn, hjdn⟩)))))

/-- Covering of `[-R, R]²` by `Fin W × Fin H` sheared bricks. -/
private lemma shearedBrick_covers_box {R ε : ℝ} (_hR : 0 < R) (hε : 0 < ε) :
    let H := Nat.ceil (2 * R / ε) + 2
    let W := Nat.ceil (2 * R / ε) + H + 2
    ∀ z : EuclideanSpace ℝ (Fin 2), -R ≤ z 0 → z 0 ≤ R → -R ≤ z 1 → z 1 ≤ R →
      ∃ p : Fin W × Fin H, z ∈ shearedBrick (-R) (-R) ε p.1.1 p.2.1 := by
  intro H W z hz0l hz0u hz1l hz1u
  set c := Nat.ceil (2 * R / ε)
  have hc : 2 * R / ε ≤ (c : ℝ) := Nat.le_ceil _
  let j := Nat.floor ((z 1 - (-R)) / ε)
  have hj_nn : 0 ≤ (z 1 - (-R)) / ε := div_nonneg (by linarith) hε.le
  have hj_le : (j : ℝ) ≤ (z 1 - (-R)) / ε := Nat.floor_le hj_nn
  have hj_lt : (z 1 - (-R)) / ε < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hj_bound : j < H := by
    have h1 : (z 1 - (-R)) / ε ≤ 2 * R / ε := div_le_div_of_nonneg_right (by linarith) hε.le
    have h2 : (j : ℝ) < (H : ℝ) := by
      have : (H : ℝ) = (c : ℝ) + 2 := by simp [H, c]
      linarith
    exact_mod_cast h2
  let i := Nat.floor ((z 0 - (-R)) / ε + (j : ℝ) / 2)
  have hi_nn : 0 ≤ (z 0 - (-R)) / ε + (j : ℝ) / 2 := by
    have h1 : 0 ≤ (z 0 - (-R)) / ε := div_nonneg (by linarith) hε.le
    have h2 : 0 ≤ (j : ℝ) / 2 := by positivity
    linarith
  have hi_le : (i : ℝ) ≤ (z 0 - (-R)) / ε + (j : ℝ) / 2 := Nat.floor_le hi_nn
  have hi_lt : (z 0 - (-R)) / ε + (j : ℝ) / 2 < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hi_bound : i < W := by
    have h1 : (z 0 - (-R)) / ε ≤ 2 * R / ε := div_le_div_of_nonneg_right (by linarith) hε.le
    have h2 : (j : ℝ) ≤ (H : ℝ) := by exact_mod_cast hj_bound.le
    have h3 : (i : ℝ) < (W : ℝ) := by
      have : (W : ℝ) = (c : ℝ) + (H : ℝ) + 2 := by simp [W, c]
      linarith
    exact_mod_cast h3
  refine ⟨(⟨i, hi_bound⟩, ⟨j, hj_bound⟩), ?_, ?_, ?_, ?_⟩
  · have hmul : ((i : ℝ) - (j : ℝ) / 2) * ε ≤ ((z 0 - (-R)) / ε) * ε :=
      mul_le_mul_of_nonneg_right (by linarith) hε.le
    rw [div_mul_cancel₀ _ (ne_of_gt hε)] at hmul
    linarith
  · have hmul : ((z 0 - (-R)) / ε) * ε ≤ ((i : ℝ) + 1 - (j : ℝ) / 2) * ε :=
      mul_le_mul_of_nonneg_right (by linarith) hε.le
    rw [div_mul_cancel₀ _ (ne_of_gt hε)] at hmul
    linarith
  · have hmul : (j : ℝ) * ε ≤ ((z 1 - (-R)) / ε) * ε :=
      mul_le_mul_of_nonneg_right hj_le hε.le
    rw [div_mul_cancel₀ _ (ne_of_gt hε)] at hmul
    linarith
  · have hmul : ((z 1 - (-R)) / ε) * ε ≤ ((j : ℝ) + 1) * ε :=
      mul_le_mul_of_nonneg_right hj_lt.le hε.le
    rw [div_mul_cancel₀ _ (ne_of_gt hε)] at hmul
    linarith

/-- If a connected set `U ⊆ ⋃ p, shearedBrick p`, then the Finset `R` of bricks meeting `U` is
connected in `triGrid W H`. -/
private lemma brickRegion_connected {W H : ℕ} {x₀ y₀ ε : ℝ} (hε : 0 < ε)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsConnected U)
    (hcov : ∀ z ∈ U, ∃ p : Fin W × Fin H, z ∈ shearedBrick x₀ y₀ ε p.1.1 p.2.1)
    (R : Finset (Fin W × Fin H))
    (hR_iff : ∀ p, p ∈ R ↔ (shearedBrick x₀ y₀ ε p.1.1 p.2.1 ∩ U).Nonempty) :
    ((triGrid W H).induce {p : Fin W × Fin H | p ∈ R}).Connected := by
  classical
  obtain ⟨z₀, hz₀⟩ := hU.nonempty
  obtain ⟨p₀, hp₀⟩ := hcov z₀ hz₀
  have hp₀_mem : p₀ ∈ R := (hR_iff p₀).mpr ⟨z₀, hp₀, hz₀⟩
  haveI : Nonempty {p : Fin W × Fin H | p ∈ R} := ⟨⟨p₀, hp₀_mem⟩⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  by_contra hnot
  let A : Finset (Fin W × Fin H) :=
    R.filter fun p => ∃ hp : p ∈ R, ((triGrid W H).induce {q | q ∈ R}).Reachable a ⟨p, hp⟩
  let B : Finset (Fin W × Fin H) :=
    R.filter fun p => ¬ ∃ hp : p ∈ R, ((triGrid W H).induce {q | q ∈ R}).Reachable a ⟨p, hp⟩
  let FA : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ p ∈ A, shearedBrick x₀ y₀ ε p.1.1 p.2.1
  let FB : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ p ∈ B, shearedBrick x₀ y₀ ε p.1.1 p.2.1
  have hFA_closed : IsClosed FA := A.finite_toSet.isClosed_biUnion fun p _ =>
    isClosed_shearedBrick x₀ y₀ ε p.1.1 p.2.1
  have hFB_closed : IsClosed FB := B.finite_toSet.isClosed_biUnion fun p _ =>
    isClosed_shearedBrick x₀ y₀ ε p.1.1 p.2.1
  have hU_sub : U ⊆ FA ∪ FB := by
    intro z hz
    obtain ⟨p, hp⟩ := hcov z hz
    have hpR : p ∈ R := (hR_iff p).mpr ⟨z, hp, hz⟩
    by_cases hreach : ∃ h : p ∈ R, ((triGrid W H).induce {q | q ∈ R}).Reachable a ⟨p, h⟩
    · exact Or.inl (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hpR, hreach⟩) hp)
    · exact Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hpR, hreach⟩) hp)
  have hdisj : U ∩ (FA ∩ FB) = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, hzA, hzB⟩
    rcases Set.mem_iUnion₂.mp hzA with ⟨p, hpA, hzp⟩
    rcases Set.mem_iUnion₂.mp hzB with ⟨q, hqB, hzq⟩
    have hp_reach := (Finset.mem_filter.mp hpA).2
    have hq_mem : q ∈ R := (Finset.mem_filter.mp hqB).1
    have hq_nreach := (Finset.mem_filter.mp hqB).2
    rcases shearedBrick_inter_imp_eq_or_adj hε ⟨z, hzp, hzq⟩ with rfl | hadj
    · exact hq_nreach hp_reach
    · obtain ⟨hpR, hreach_p⟩ := hp_reach
      have hstep : ((triGrid W H).induce {r | r ∈ R}).Adj ⟨p, hpR⟩ ⟨q, hq_mem⟩ := hadj
      exact hq_nreach ⟨hq_mem, hreach_p.trans hstep.reachable⟩
  rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hU.isPreconnected)
      FA FB hFA_closed hFB_closed hU_sub hdisj with hU_FA | hU_FB
  · have hb_mem : b.1 ∈ B :=
      Finset.mem_filter.mpr ⟨b.2, fun ⟨_, hr⟩ => hnot hr⟩
    obtain ⟨z, hzb, hzU⟩ := (hR_iff b.1).mp b.2
    have hzFA : z ∈ FA := hU_FA hzU
    have hzFB : z ∈ FB := Set.mem_biUnion hb_mem hzb
    have hmem : z ∈ U ∩ (FA ∩ FB) := ⟨hzU, hzFA, hzFB⟩
    rw [hdisj] at hmem
    exact hmem
  · have ha_mem : a.1 ∈ A :=
      Finset.mem_filter.mpr ⟨a.2, ⟨a.2, SimpleGraph.Reachable.refl a⟩⟩
    obtain ⟨z, hza, hzU⟩ := (hR_iff a.1).mp a.2
    have hzFA : z ∈ FA := Set.mem_biUnion ha_mem hza
    have hzFB : z ∈ FB := hU_FB hzU
    have hmem : z ∈ U ∩ (FA ∩ FB) := ⟨hzU, hzFA, hzFB⟩
    rw [hdisj] at hmem
    exact hmem

/-- Walk prefix strictly before the first hit of a target set `T`: produces a connected subset
`P` containing the start vertex `u`, disjoint from `T`, with an edge from `P` to `T`. -/
private lemma walk_prefix_before_target {α : Type*} {G : SimpleGraph α}
    (T : Set α) {u v : α} (w : G.Walk u v) (hu : u ∉ T) (hv : v ∈ T) :
    ∃ (P : Set α), u ∈ P ∧ Disjoint P T ∧ (G.induce P).Connected ∧
      ∃ x ∈ P, ∃ y ∈ T, G.Adj x y := by
  induction w with
  | nil => exact absurd hv hu
  | @cons a b c hab w' ih =>
    by_cases hb : b ∈ T
    · refine ⟨{a}, Set.mem_singleton a, Set.disjoint_singleton_left.mpr hu, ?_,
        a, Set.mem_singleton a, b, hb, hab⟩
      haveI : Nonempty ({a} : Set α) := ⟨⟨a, Set.mem_singleton a⟩⟩
      refine SimpleGraph.Connected.mk fun x y => ?_
      have hx : x.1 = a := Set.mem_singleton_iff.mp x.2
      have hy : y.1 = a := Set.mem_singleton_iff.mp y.2
      have hxy : x = y := Subtype.ext (hx.trans hy.symm)
      rw [hxy]
    · obtain ⟨P', hbP', hdisj', hconn', x, hxP', y, hyT, hxy⟩ := ih hb hv
      let P : Set α := insert a P'
      refine ⟨P, Set.mem_insert a P',
        Set.disjoint_insert_left.mpr ⟨hu, hdisj'⟩, ?_,
        x, Set.mem_insert_of_mem a hxP', y, hyT, hxy⟩
      haveI : Nonempty P := ⟨⟨a, Set.mem_insert a P'⟩⟩
      let ι : P' → P := fun z => ⟨z.1, Set.mem_insert_of_mem a z.2⟩
      have hlift : ∀ z₁ z₂ : P',
          (G.induce P).Reachable (ι z₁) (ι z₂) := by
        intro z₁ z₂
        obtain ⟨q⟩ := hconn' z₁ z₂
        let f : G.induce P' →g G.induce P :=
          { toFun := ι, map_rel' := fun h => h }
        exact ⟨q.map f⟩
      have hab' : (G.induce P).Adj ⟨a, Set.mem_insert a P'⟩ (ι ⟨b, hbP'⟩) := hab
      have hto_a : ∀ z : P,
          (G.induce P).Reachable z ⟨a, Set.mem_insert a P'⟩ := by
        rintro ⟨z, hz⟩
        rcases Set.mem_insert_iff.mp hz with rfl | hzP'
        · exact SimpleGraph.Reachable.refl _
        · exact (hlift ⟨z, hzP'⟩ ⟨b, hbP'⟩).trans hab'.symm.reachable
      exact SimpleGraph.Connected.mk fun z₁ z₂ => (hto_a z₁).trans (hto_a z₂).symm

/-- A region-intersection model of `K_5^{(1)}` in a graph `G` yields a `K_5` minor of `G`. -/
private lemma isGraphMinor_K5_of_subdiv1Regions {α : Type*} {G : SimpleGraph α}
    (R : Fin (subdiv1Card 5) → Finset α)
    (hR_ne : ∀ a, (R a).Nonempty)
    (hR_conn : ∀ a, (G.induce {v : α | v ∈ R a}).Connected)
    (hR_adj : ∀ a b, (subdiv1Clique 5).Adj a b → ((R a : Set α) ∩ (R b : Set α)).Nonempty)
    (hR_disj : ∀ a b, a ≠ b → ¬ (subdiv1Clique 5).Adj a b → Disjoint (R a) (R b)) :
    IsGraphMinor (SimpleGraph.completeGraph (Fin 5)) G := by
  let vIdx : Fin 5 → Fin (subdiv1Card 5) := fun i => subdiv1Equiv 5 (Sum.inl i)
  let eIdx : Subdiv1Pair 5 → Fin (subdiv1Card 5) := fun p => subdiv1Equiv 5 (Sum.inr p)
  have hVV_disj : ∀ i j : Fin 5, i ≠ j → Disjoint (R (vIdx i)) (R (vIdx j)) := by
    intro i j hij
    apply hR_disj
    · intro h
      have := (subdiv1Equiv 5).injective h
      exact hij (Sum.inl.inj this)
    · change ¬ (subdiv1CliqueRaw 5).Adj ((subdiv1Equiv 5).symm (subdiv1Equiv 5 (Sum.inl i)))
        ((subdiv1Equiv 5).symm (subdiv1Equiv 5 (Sum.inl j)))
      simp [subdiv1CliqueRaw]
  have hEE_disj : ∀ p q : Subdiv1Pair 5, p ≠ q → Disjoint (R (eIdx p)) (R (eIdx q)) := by
    intro p q hpq
    apply hR_disj
    · intro h
      have := (subdiv1Equiv 5).injective h
      exact hpq (Sum.inr.inj this)
    · change ¬ (subdiv1CliqueRaw 5).Adj ((subdiv1Equiv 5).symm (subdiv1Equiv 5 (Sum.inr p)))
        ((subdiv1Equiv 5).symm (subdiv1Equiv 5 (Sum.inr q)))
      simp [subdiv1CliqueRaw]
  have hVE_disj : ∀ (i : Fin 5) (p : Subdiv1Pair 5),
      i ≠ p.1.1 → i ≠ p.1.2 → Disjoint (R (vIdx i)) (R (eIdx p)) := by
    intro i p h1 h2
    apply hR_disj
    · intro h
      have h' := (subdiv1Equiv 5).injective h
      cases h'
    · change ¬ (subdiv1CliqueRaw 5).Adj ((subdiv1Equiv 5).symm (subdiv1Equiv 5 (Sum.inl i)))
        ((subdiv1Equiv 5).symm (subdiv1Equiv 5 (Sum.inr p)))
      simp [subdiv1CliqueRaw, h1, h2]
  have hVE_adj1 : ∀ p : Subdiv1Pair 5,
      ((R (vIdx p.1.1) : Set α) ∩ (R (eIdx p) : Set α)).Nonempty := by
    intro p
    apply hR_adj
    change (subdiv1CliqueRaw 5).Adj ((subdiv1Equiv 5).symm (subdiv1Equiv 5 (Sum.inl p.1.1)))
      ((subdiv1Equiv 5).symm (subdiv1Equiv 5 (Sum.inr p)))
    simp [subdiv1CliqueRaw]
  have hVE_adj2 : ∀ p : Subdiv1Pair 5,
      ((R (vIdx p.1.2) : Set α) ∩ (R (eIdx p) : Set α)).Nonempty := by
    intro p
    apply hR_adj
    change (subdiv1CliqueRaw 5).Adj ((subdiv1Equiv 5).symm (subdiv1Equiv 5 (Sum.inl p.1.2)))
      ((subdiv1Equiv 5).symm (subdiv1Equiv 5 (Sum.inr p)))
    simp [subdiv1CliqueRaw]
  have hQ_exists : ∀ p : Subdiv1Pair 5,
      ∃ Q : Set α,
        Q ⊆ (R (eIdx p) : Set α) ∧
        (Q ∩ (R (vIdx p.1.1) : Set α)).Nonempty ∧
        Disjoint Q (R (vIdx p.1.2) : Set α) ∧
        (G.induce Q).Connected ∧
        ∃ x ∈ Q, ∃ y ∈ (R (vIdx p.1.2) : Set α), G.Adj x y := by
    intro p
    obtain ⟨u, huV, huE⟩ := hVE_adj1 p
    obtain ⟨v, hvV, hvE⟩ := hVE_adj2 p
    obtain ⟨w⟩ := hR_conn (eIdx p) ⟨u, huE⟩ ⟨v, hvE⟩
    let T : Set {z : α // z ∈ R (eIdx p)} := {z | z.1 ∈ R (vIdx p.1.2)}
    have huT : (⟨u, huE⟩ : {z : α // z ∈ R (eIdx p)}) ∉ T := by
      intro hmem
      exact Finset.disjoint_left.mp (hVV_disj p.1.1 p.1.2 (ne_of_lt p.2)) huV hmem
    have hvT : (⟨v, hvE⟩ : {z : α // z ∈ R (eIdx p)}) ∈ T := hvV
    obtain ⟨P, huP, hdisjP, hconnP, ⟨x, hxE⟩, hxP, ⟨y, hyE⟩, hyT, hxy⟩ :=
      walk_prefix_before_target T w huT hvT
    let Q : Set α := Subtype.val '' P
    refine ⟨Q, ?_, ?_, ?_, ?_, x, ⟨⟨x, hxE⟩, hxP, rfl⟩, y, hyT, hxy⟩
    · rintro _ ⟨⟨z, hzE⟩, _, rfl⟩
      exact hzE
    · exact ⟨u, ⟨⟨u, huE⟩, huP, rfl⟩, huV⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨z, hzP, rfl⟩ hzV2
      exact Set.disjoint_left.mp hdisjP hzP hzV2
    · haveI : Nonempty Q := ⟨⟨u, ⟨⟨u, huE⟩, huP, rfl⟩⟩⟩
      refine SimpleGraph.Connected.mk fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_
      rcases ha with ⟨a', ha'P, rfl⟩
      rcases hb with ⟨b', hb'P, rfl⟩
      obtain ⟨q⟩ := hconnP ⟨a', ha'P⟩ ⟨b', hb'P⟩
      let f : ((G.induce {z : α | z ∈ R (eIdx p)}).induce P) →g (G.induce Q) :=
        { toFun := fun z => ⟨z.1.1, ⟨z.1, z.2, rfl⟩⟩
          map_rel' := fun h => h }
      exact ⟨q.map f⟩
  choose Q hQ_sub hQ_meet hQ_disj hQ_conn hQ_edge using hQ_exists
  let branch : Fin 5 → Set α := fun i =>
    (R (vIdx i) : Set α) ∪ ⋃ (p : Subdiv1Pair 5) (_ : p.1.1 = i), Q p
  refine ⟨branch, ?_, ?_, ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    rcases hzi with hziV | hziQ
    · rcases hzj with hzjV | hzjQ
      · exact Finset.disjoint_left.mp (hVV_disj i j hij) hziV hzjV
      · rcases Set.mem_iUnion₂.mp hzjQ with ⟨q, hq1, hzq⟩
        by_cases hiq2 : i = q.1.2
        · subst hiq2
          exact Set.disjoint_left.mp (hQ_disj q) hzq hziV
        · exact Finset.disjoint_left.mp (hVE_disj i q (hq1 ▸ hij) hiq2) hziV (hQ_sub q hzq)
    · rcases Set.mem_iUnion₂.mp hziQ with ⟨p, hp1, hzp⟩
      rcases hzj with hzjV | hzjQ
      · by_cases hjp2 : j = p.1.2
        · subst hjp2
          exact Set.disjoint_left.mp (hQ_disj p) hzp hzjV
        · exact Finset.disjoint_left.mp (hVE_disj j p (hp1 ▸ hij.symm) hjp2) hzjV (hQ_sub p hzp)
      · rcases Set.mem_iUnion₂.mp hzjQ with ⟨q, hq1, hzq⟩
        have hpq : p ≠ q := fun h => hij (hp1.symm.trans ((congrArg (fun r => r.1.1) h).trans hq1))
        exact Finset.disjoint_left.mp (hEE_disj p q hpq) (hQ_sub p hzp) (hQ_sub q hzq)
  · intro i
    obtain ⟨z₀, hz₀⟩ := hR_ne (vIdx i)
    have hz₀_b : z₀ ∈ branch i := Or.inl hz₀
    haveI : Nonempty (branch i) := ⟨⟨z₀, hz₀_b⟩⟩
    have hliftV : ∀ u v : {z : α // z ∈ R (vIdx i)},
        (G.induce (branch i)).Reachable ⟨u.1, Or.inl u.2⟩ ⟨v.1, Or.inl v.2⟩ := by
      intro u v
      obtain ⟨w⟩ := hR_conn (vIdx i) u v
      let f : G.induce {z : α | z ∈ R (vIdx i)} →g G.induce (branch i) :=
        { toFun := fun z => ⟨z.1, Or.inl z.2⟩, map_rel' := fun h => h }
      exact ⟨w.map f⟩
    have hto_z0 : ∀ z : branch i,
        (G.induce (branch i)).Reachable z ⟨z₀, hz₀_b⟩ := by
      rintro ⟨z, hz⟩
      rcases hz with hzV | hzQ
      · exact hliftV ⟨z, hzV⟩ ⟨z₀, hz₀⟩
      · rcases Set.mem_iUnion₂.mp hzQ with ⟨p, hp1, hzp⟩
        obtain ⟨u, huQ, huV⟩ := hQ_meet p
        have huV' : u ∈ R (vIdx i) := hp1 ▸ huV
        have hliftQ : (G.induce (branch i)).Reachable
            ⟨z, Or.inr (Set.mem_biUnion hp1 hzp)⟩
            ⟨u, Or.inr (Set.mem_biUnion hp1 huQ)⟩ := by
          obtain ⟨w⟩ := hQ_conn p ⟨z, hzp⟩ ⟨u, huQ⟩
          let f : G.induce (Q p) →g G.induce (branch i) :=
            { toFun := fun r => ⟨r.1, Or.inr (Set.mem_biUnion hp1 r.2)⟩, map_rel' := fun h => h }
          exact ⟨w.map f⟩
        have heq_u : (⟨u, Or.inr (Set.mem_biUnion hp1 huQ)⟩ : branch i) = ⟨u, Or.inl huV'⟩ := rfl
        exact (hliftQ.trans (heq_u ▸ hliftV ⟨u, huV'⟩ ⟨z₀, hz₀⟩))
    exact SimpleGraph.Connected.mk fun a b => (hto_z0 a).trans (hto_z0 b).symm
  · intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · let p : Subdiv1Pair 5 := ⟨(i, j), hlt⟩
      obtain ⟨x, hxQ, y, hyV, hxy⟩ := hQ_edge p
      exact ⟨x, Or.inr (Set.mem_biUnion rfl hxQ), y, Or.inl hyV, hxy⟩
    · let p : Subdiv1Pair 5 := ⟨(j, i), hgt⟩
      obtain ⟨x, hxQ, y, hyV, hxy⟩ := hQ_edge p
      exact ⟨y, Or.inl hyV, x, Or.inr (Set.mem_biUnion rfl hxQ), hxy.symm⟩

end PlanarGeometry

/-! ## Section 4: Main Theorem & Corollaries -/

/-- **Unconditional `K_5^{(1)}`-Induced-Minor-Freeness of 2D Mixed Disk–Circle Graphs:**
Every 2D mixed ball–sphere graph (`IsMixedBallSphereGraph 2 Γ`) excludes the 1-subdivision
`K_5^{(1)}` as an induced minor (with ZERO nesting height, ZERO ply, and ZERO topology axioms). -/
theorem mixedBallSphere2_isK5SubdivInducedMinorFree {n : ℕ} {Γ : SimpleGraph (Fin n)}
    (hΓ : IsMixedBallSphereGraph 2 Γ) :
    IsKSubdivInducedMinorFree 5 Γ := by
  classical
  obtain ⟨_, isBall, c, r, hr, hadj⟩ := hΓ
  intro ⟨B, hB_ne, hB_disj, hB_conn, hB_adj⟩
  let obj : Fin n → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun v => mixedObj (isBall v) (c v) (r v)
  let U : Fin (subdiv1Card 5) → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun a => ⋃ v ∈ B a, obj v
  have hU_compact : ∀ a, IsCompact (U a) := fun a =>
    (B a).finite_toSet.isCompact_biUnion fun v _ => isCompact_mixedObj2 (isBall v) (c v) (r v)
  have hU_conn : ∀ a, IsConnected (U a) := fun a =>
    isConnected_branchUnion obj (fun v => isConnected_mixedObj2 (isBall v) (c v) (hr v))
      (fun u v huv => ((hadj u v).mp huv).2) (hB_ne a) (hB_conn a)
  have hU_inter_iff : ∀ a b, a ≠ b → ((U a ∩ U b).Nonempty ↔ (subdiv1Clique 5).Adj a b) := by
    intro a b hab
    rw [hB_adj a b hab]
    constructor
    · rintro ⟨z, hza, hzb⟩
      rcases Set.mem_iUnion₂.mp hza with ⟨u, hu, hzu⟩
      rcases Set.mem_iUnion₂.mp hzb with ⟨v, hv, hzv⟩
      have huv : u ≠ v := fun h => Finset.disjoint_left.mp (hB_disj a b hab) hu (h ▸ hv)
      exact ⟨u, hu, v, hv, (hadj u v).mpr ⟨huv, ⟨z, hzu, hzv⟩⟩⟩
    · rintro ⟨u, hu, v, hv, huv⟩
      obtain ⟨z, hzu, hzv⟩ := ((hadj u v).mp huv).2
      exact ⟨z, Set.mem_biUnion hu hzu, Set.mem_biUnion hv hzv⟩
  let nonAdjPairs : Finset (Fin (subdiv1Card 5) × Fin (subdiv1Card 5)) :=
    Finset.univ.filter fun ab => ab.1 ≠ ab.2 ∧ ¬ (subdiv1Clique 5).Adj ab.1 ab.2
  have hpair_gap : ∀ ab : Fin (subdiv1Card 5) × Fin (subdiv1Card 5),
      ab ∈ nonAdjPairs →
      ∃ δ > 0, ∀ x ∈ U ab.1, ∀ y ∈ U ab.2, δ ≤ dist x y := by
    intro ab hab
    obtain ⟨hne, hnadj⟩ := (Finset.mem_filter.mp hab).2
    have hdisj_U : Disjoint (U ab.1) (U ab.2) := by
      rw [Set.disjoint_iff_inter_eq_empty]
      by_contra hne_inter
      exact hnadj ((hU_inter_iff ab.1 ab.2 hne).mp (Set.nonempty_iff_ne_empty.mpr hne_inter))
    exact exists_pos_dist_of_disjoint_isCompact (hU_compact ab.1) (hU_compact ab.2)
      (hU_conn ab.1).nonempty (hU_conn ab.2).nonempty hdisj_U
  let δfn : Fin (subdiv1Card 5) × Fin (subdiv1Card 5) → ℝ := fun ab =>
    if h : ab ∈ nonAdjPairs then Classical.choose (hpair_gap ab h) else 1
  have hδfn_pos : ∀ ab, 0 < δfn ab := by
    intro ab
    dsimp [δfn]
    split_ifs with h
    · exact (Classical.choose_spec (hpair_gap ab h)).1
    · norm_num
  have hδfn_le : ∀ ab ∈ nonAdjPairs, ∀ x ∈ U ab.1, ∀ y ∈ U ab.2, δfn ab ≤ dist x y := by
    intro ab h x hx y hy
    simp only [δfn, dif_pos h]
    exact (Classical.choose_spec (hpair_gap ab h)).2 x hx y hy
  have hne_pairs : (Finset.univ : Finset (Fin (subdiv1Card 5) × Fin (subdiv1Card 5))).Nonempty := by
    have h0 : Subdiv1Vert 5 := Sum.inl ⟨0, by omega⟩
    exact ⟨(subdiv1Equiv 5 h0, subdiv1Equiv 5 h0), Finset.mem_univ _⟩
  let η : ℝ := Finset.univ.inf' hne_pairs δfn
  have hη_pos : 0 < η := by
    rw [Finset.lt_inf'_iff]
    intro ab _
    exact hδfn_pos ab
  have hη_gap : ∀ a b, a ≠ b → ¬ (subdiv1Clique 5).Adj a b →
      ∀ x ∈ U a, ∀ y ∈ U b, η ≤ dist x y := by
    intro a b hab hnadj x hx y hy
    have hmem : (a, b) ∈ nonAdjPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hnadj⟩
    exact (Finset.inf'_le δfn (Finset.mem_univ (a, b))).trans (hδfn_le (a, b) hmem x hx y hy)
  let Rbox : ℝ := 1 + ∑ v : Fin n, (‖c v‖ + r v)
  have hRbox_pos : 0 < Rbox := by
    have hsum_nn : 0 ≤ ∑ v : Fin n, (‖c v‖ + r v) :=
      Finset.sum_nonneg fun v _ => add_nonneg (norm_nonneg _) (hr v).le
    linarith
  have hU_in_box : ∀ a, ∀ z ∈ U a, -Rbox ≤ z 0 ∧ z 0 ≤ Rbox ∧ -Rbox ≤ z 1 ∧ z 1 ≤ Rbox := by
    intro a z hz
    rcases Set.mem_iUnion₂.mp hz with ⟨v, _, hzv⟩
    have hdist : dist z (c v) ≤ r v :=
      Metric.mem_closedBall.mp (mixedObj_subset_closedBall (isBall v) (c v) (r v) hzv)
    have hnorm_z : ‖z‖ ≤ ‖c v‖ + r v := by
      have htri : ‖z‖ ≤ ‖z - c v‖ + ‖c v‖ := by
        simpa [sub_add_cancel] using norm_add_le (z - c v) (c v)
      rw [← dist_eq_norm] at htri
      linarith
    have hv_le : ‖c v‖ + r v ≤ ∑ w : Fin n, (‖c w‖ + r w) :=
      Finset.single_le_sum (fun w _ => add_nonneg (norm_nonneg _) (hr w).le) (Finset.mem_univ v)
    have hzR : ‖z‖ ≤ Rbox := by linarith
    have h0 : |z 0| ≤ ‖z‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0
    have h1 : |z 1| ≤ ‖z‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 1
    exact ⟨by linarith [(abs_le.mp (h0.trans hzR)).1],
           by linarith [(abs_le.mp (h0.trans hzR)).2],
           by linarith [(abs_le.mp (h1.trans hzR)).1],
           by linarith [(abs_le.mp (h1.trans hzR)).2]⟩
  let ε : ℝ := η / 3
  have hε_pos : 0 < ε := by positivity
  let H := Nat.ceil (2 * Rbox / ε) + 2
  let W := Nat.ceil (2 * Rbox / ε) + H + 2
  have hcov_U : ∀ a, ∀ z ∈ U a,
      ∃ p : Fin W × Fin H, z ∈ shearedBrick (-Rbox) (-Rbox) ε p.1.1 p.2.1 := by
    intro a z hz
    obtain ⟨h1, h2, h3, h4⟩ := hU_in_box a z hz
    exact shearedBrick_covers_box hRbox_pos hε_pos z h1 h2 h3 h4
  let reg : Fin (subdiv1Card 5) → Finset (Fin W × Fin H) := fun a =>
    Finset.univ.filter fun p => (shearedBrick (-Rbox) (-Rbox) ε p.1.1 p.2.1 ∩ U a).Nonempty
  have hminor : IsGraphMinor (SimpleGraph.completeGraph (Fin 5)) (triGrid W H) := by
    refine isGraphMinor_K5_of_subdiv1Regions reg ?_ ?_ ?_ ?_
    · intro a
      obtain ⟨z, hz⟩ := (hU_conn a).nonempty
      obtain ⟨p, hp⟩ := hcov_U a z hz
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, ⟨z, hp, hz⟩⟩⟩
    · intro a
      exact brickRegion_connected hε_pos (hU_conn a) (hcov_U a) (reg a) (fun p => by
        simp [reg])
    · intro a b hab
      have hne : a ≠ b := (subdiv1Clique 5).ne_of_adj hab
      obtain ⟨z, hza, hzb⟩ := (hU_inter_iff a b hne).mpr hab
      obtain ⟨p, hp⟩ := hcov_U a z hza
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, ⟨z, hp, hza⟩⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ p, ⟨z, hp, hzb⟩⟩⟩
    · intro a b hab hnadj
      rw [Finset.disjoint_left]
      intro p hpa hpb
      obtain ⟨x, hxp, hxa⟩ := (Finset.mem_filter.mp hpa).2
      obtain ⟨y, hyp, hyb⟩ := (Finset.mem_filter.mp hpb).2
      have hle : dist x y ≤ 2 * ε := shearedBrick_dist_le hε_pos hxp hyp
      have hge : η ≤ dist x y := hη_gap a b hab hnadj x hxa y hyb
      dsimp [ε] at hle
      linarith
  exact isPlanar_isK5MinorFree (triGrid_isPlanar W H (by omega) (by omega)) hminor

/-- Every 2D disk graph (`IsBallGraph 2 Γ`) excludes `K_5^{(1)}` as an induced minor. -/
theorem ballGraph2_isK5SubdivInducedMinorFree {n : ℕ} {Γ : SimpleGraph (Fin n)}
    (hΓ : IsBallGraph 2 Γ) :
    IsKSubdivInducedMinorFree 5 Γ :=
  mixedBallSphere2_isK5SubdivInducedMinorFree hΓ.isMixedBallSphereGraph

/-- Every 2D hollow-circle graph (`IsSphereGraph 2 Γ`) excludes `K_5^{(1)}` as an induced minor. -/
theorem sphereGraph2_isK5SubdivInducedMinorFree {n : ℕ} {Γ : SimpleGraph (Fin n)}
    (hΓ : IsSphereGraph 2 Γ) :
    IsKSubdivInducedMinorFree 5 Γ :=
  mixedBallSphere2_isK5SubdivInducedMinorFree hΓ.isMixedBallSphereGraph

/-- `K_5^{(1)}` has exactly `15` vertices (`5` branch vertices + `10` edge-subdivision vertices). -/
theorem subdiv1Card_five : subdiv1Card 5 = 15 := by
  unfold subdiv1Card Subdiv1Vert Subdiv1Pair
  rw [Fintype.card_sum, Fintype.card_fin]
  have h10 : Fintype.card {p : Fin 5 × Fin 5 // p.1 < p.2} = 10 := by decide
  omega

/-- `K_5^{(1)}` has exactly `20` edges. -/
theorem subdiv1Clique_five_edges [Fintype (subdiv1Clique 5).edgeSet] :
    (subdiv1Clique 5).edgeFinset.card = 20 := by
  classical
  have hcard_eq : (subdiv1Clique 5).edgeFinset.card = Nat.card (subdiv1Clique 5).edgeSet := by
    rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset]
    convert Set.toFinset_card (subdiv1Clique 5).edgeSet
  rw [hcard_eq]
  let iso : subdiv1CliqueRaw 5 ≃g subdiv1Clique 5 :=
    { toEquiv := subdiv1Equiv 5
      map_rel_iff' := by
        intro u v
        change (subdiv1CliqueRaw 5).Adj ((subdiv1Equiv 5).symm (subdiv1Equiv 5 u))
          ((subdiv1Equiv 5).symm (subdiv1Equiv 5 v)) ↔ (subdiv1CliqueRaw 5).Adj u v
        simp }
  have hedge_equiv : (subdiv1CliqueRaw 5).edgeSet ≃ (subdiv1Clique 5).edgeSet :=
    iso.mapEdgeSet
  rw [← Nat.card_congr hedge_equiv]
  let toEdge : Subdiv1Pair 5 × Bool → (subdiv1CliqueRaw 5).edgeSet := fun ⟨p, b⟩ =>
    if b then ⟨s(Sum.inl p.1.1, Sum.inr p), Or.inl rfl⟩
    else ⟨s(Sum.inl p.1.2, Sum.inr p), Or.inr rfl⟩
  have hinj : Function.Injective toEdge := by
    rintro ⟨p₁, b₁⟩ ⟨p₂, b₂⟩ h
    have hval := congrArg Subtype.val h
    cases b₁ <;> cases b₂
    · simp only [toEdge, Bool.false_eq_true, ↓reduceIte, Sym2.eq, Sym2.rel_iff', Prod.swap,
        Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false] at hval
      exact Prod.ext hval.2 rfl
    · simp only [toEdge, Bool.false_eq_true, ↓reduceIte, Sym2.eq, Sym2.rel_iff', Prod.swap,
        Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false] at hval
      rcases hval with ⟨h1, rfl⟩
      exact absurd h1 (ne_of_gt p₁.2)
    · simp only [toEdge, ↓reduceIte, Bool.false_eq_true, Sym2.eq, Sym2.rel_iff', Prod.swap,
        Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false] at hval
      rcases hval with ⟨h1, rfl⟩
      exact absurd h1 (ne_of_lt p₁.2)
    · simp only [toEdge, ↓reduceIte, Sym2.eq, Sym2.rel_iff', Prod.swap,
        Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false] at hval
      exact Prod.ext hval.2 rfl
  have hsurj : Function.Surjective toEdge := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      cases u with
      | inl a =>
        cases v with
        | inl b => exact False.elim he
        | inr p =>
          rcases he with rfl | rfl
          · exact ⟨⟨p, true⟩, Subtype.ext rfl⟩
          · exact ⟨⟨p, false⟩, Subtype.ext rfl⟩
      | inr p =>
        cases v with
        | inl a =>
          rcases he with rfl | rfl
          · refine ⟨⟨p, true⟩, Subtype.ext ?_⟩
            simp [toEdge, Sym2.eq_swap]
          · refine ⟨⟨p, false⟩, Subtype.ext ?_⟩
            simp [toEdge, Sym2.eq_swap]
        | inr q => exact False.elim he
  rw [← Nat.card_congr (Equiv.ofBijective toEdge ⟨hinj, hsurj⟩), Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_bool]
  have h10 : Fintype.card (Subdiv1Pair 5) = 10 := by decide
  omega

end Formalgo.Algorithms.DirectedSpectralCuts.Math
