import Jacobians.Monodromy.HolomorphicPrimitives

/-!
# Algebra of primitive-continuation path integrals

The vendor development defines the integral of a holomorphic one-form
along an arbitrary continuous path by analytic continuation of local
primitives.  It proves homotopy invariance and the special case of
appending one path contained in a primitive disk.  Here we prove the
full concatenation law by concatenating two arbitrary primitive chains.

This is needed for the cellular period comparison because polygonal edge
paths are naturally continuous and piecewise analytic, with corners at
the cellular vertices.
-/

noncomputable section

open scoped Manifold ContDiff Topology unitInterval
open Set

namespace SdpBounds
namespace PathPrimitiveAlgebra

open Jacobians

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

private theorem trans_extend_left_scaled
    {x₀ x y : X} (p : Path x₀ x) (q : Path x y)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (p.trans q).extend (r / 2) = p.extend r := by
  rw [Jacobians.trans_extend_left p q (by linarith) (by linarith)]
  congr 1
  ring

private theorem trans_extend_right_scaled
    {x₀ x y : X} (p : Path x₀ x) (q : Path x y)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (p.trans q).extend ((r + 1) / 2) = q.extend r := by
  rcases eq_or_lt_of_le hr0 with rfl | hr
  · rw [show ((0 : ℝ) + 1) / 2 = 1 / 2 by ring,
      Jacobians.trans_extend_left p q (by norm_num) (by norm_num),
      show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      Path.extend_one, Path.extend_zero]
  · rw [Jacobians.trans_extend_right p q (by linarith) (by linarith)]
    congr 1
    ring

/-- Primitive-continuation integrals add under concatenation of arbitrary
continuous paths. -/
theorem pathPrimValue_trans
    (η : HolomorphicOneForms X)
    {x₀ x y : X} (p : Path x₀ x) (q : Path x y) :
    pathPrimValue η (p.trans q).extend
        (p.trans q).continuous_extend.continuousOn =
      pathPrimValue η p.extend p.continuous_extend.continuousOn +
        pathPrimValue η q.extend q.continuous_extend.continuousOn := by
  classical
  obtain ⟨Cp⟩ :=
    exists_primitiveChain η (γ := p.extend)
      p.continuous_extend.continuousOn
  obtain ⟨Cq⟩ :=
    exists_primitiveChain η (γ := q.extend)
      q.continuous_extend.continuousOn
  let t : ℕ → ℝ := fun k =>
    if k ≤ Cp.n then Cp.t k / 2
    else (Cq.t (k - Cp.n) + 1) / 2
  have ht_zero : t 0 = 0 := by
    simp [t, Cp.t_zero]
  have ht_stab : ∀ k, Cp.n + Cq.n ≤ k → t k = 1 := by
    intro k hk
    have hnp : Cp.n < k := by
      have := Cq.n_pos
      omega
    simp only [t, if_neg (not_le.mpr hnp)]
    have hq : Cq.n ≤ k - Cp.n := by omega
    rw [Cq.t_stab _ hq]
    ring
  have ht_mono : Monotone t := by
    intro a b hab
    by_cases hb : b ≤ Cp.n
    · simp only [t, if_pos (hab.trans hb), if_pos hb]
      exact div_le_div_of_nonneg_right (Cp.mono hab) (by norm_num)
    · by_cases ha : a ≤ Cp.n
      · simp only [t, if_pos ha, if_neg hb]
        have hp1 := Cp.t_le_one a
        have hq0 := Cq.t_nonneg (b - Cp.n)
        linarith
      · simp only [t, if_neg ha, if_neg hb]
        have hsub : a - Cp.n ≤ b - Cp.n :=
          Nat.sub_le_sub_right hab Cp.n
        have hm := Cq.mono hsub
        linarith
  let Ct : PrimitiveChain η (p.trans q).extend :=
    { n := Cp.n + Cq.n
      t := t
      t_zero := ht_zero
      t_stab := ht_stab
      mono := ht_mono
      U := fun k =>
        if k < Cp.n then Cp.U k else Cq.U (k - Cp.n)
      F := fun k =>
        if k < Cp.n then Cp.F k else Cq.F (k - Cp.n)
      isOpen := fun k => by
        split_ifs with hk
        · exact Cp.isOpen k
        · exact Cq.isOpen (k - Cp.n)
      prim := fun k => by
        split_ifs with hk
        · exact Cp.prim k
        · exact Cq.prim (k - Cp.n)
      covers := fun k s hs => by
        by_cases hk : k < Cp.n
        · simp only [if_pos hk]
          have hk1 : k + 1 ≤ Cp.n := Nat.succ_le_of_lt hk
          change s ∈ Set.Icc (t k) (t (k + 1)) at hs
          simp only [t, if_pos hk.le, if_pos hk1] at hs
          rw [Jacobians.trans_extend_left p q
            (by linarith [Cp.t_nonneg k, hs.1])
            (by linarith [Cp.t_le_one (k + 1), hs.2])]
          exact Cp.covers k (2 * s)
            ⟨by linarith [hs.1], by linarith [hs.2]⟩
        · simp only [if_neg hk]
          have hkle : Cp.n ≤ k := Nat.le_of_not_gt hk
          let j := k - Cp.n
          have htk :
              t k = (Cq.t j + 1) / 2 := by
            by_cases hEq : k = Cp.n
            · subst k
              simp [t, j, Cp.t_stab Cp.n le_rfl, Cq.t_zero]
            · have hlt : Cp.n < k := lt_of_le_of_ne hkle (Ne.symm hEq)
              simp [t, j, not_le.mpr hlt]
          have htk1 :
              t (k + 1) = (Cq.t (j + 1) + 1) / 2 := by
            have hlt : Cp.n < k + 1 := by omega
            simp only [t, if_neg (not_le.mpr hlt)]
            congr 2
            dsimp only [j]
            exact congrArg Cq.t (Nat.succ_sub hkle)
          change s ∈ Set.Icc (t k) (t (k + 1)) at hs
          rw [htk, htk1] at hs
          have hr0 : 0 ≤ 2 * s - 1 := by
            linarith [Cq.t_nonneg j, hs.1]
          have hr1 : 2 * s - 1 ≤ 1 := by
            linarith [Cq.t_le_one (j + 1), hs.2]
          have heq :
              (p.trans q).extend s =
                q.extend (2 * s - 1) := by
            have hsform : s = ((2 * s - 1) + 1) / 2 := by ring
            exact (congrArg (p.trans q).extend hsform).trans
              (trans_extend_right_scaled p q hr0 hr1)
          rw [heq]
          exact Cq.covers j (2 * s - 1)
            ⟨by linarith [hs.1], by linarith [hs.2]⟩ }
  rw [pathPrimValue_eq η _ Ct, pathPrimValue_eq η _ Cp,
    pathPrimValue_eq η _ Cq]
  change
    (∑ k ∈ Finset.range (Cp.n + Cq.n),
      (Ct.F k ((p.trans q).extend (Ct.t (k + 1))) -
        Ct.F k ((p.trans q).extend (Ct.t k)))) =
      Cp.value + Cq.value
  rw [Finset.sum_range_add]
  congr 1
  · rw [PrimitiveChain.value]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k < Cp.n := Finset.mem_range.mp hk
    have hk1 : k + 1 ≤ Cp.n := Nat.succ_le_of_lt hkn
    change
      (if k < Cp.n then Cp.F k else Cq.F (k - Cp.n))
          ((p.trans q).extend (t (k + 1))) -
        (if k < Cp.n then Cp.F k else Cq.F (k - Cp.n))
          ((p.trans q).extend (t k)) =
        Cp.F k (p.extend (Cp.t (k + 1))) -
          Cp.F k (p.extend (Cp.t k))
    simp only [if_pos hkn, t, if_pos hk1, if_pos hkn.le,
      trans_extend_left_scaled p q
        (Cp.t_nonneg (k + 1)) (Cp.t_le_one (k + 1)),
      trans_extend_left_scaled p q
        (Cp.t_nonneg k) (Cp.t_le_one k)]
  · rw [PrimitiveChain.value]
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j < Cq.n := Finset.mem_range.mp hj
    have hnp : ¬Cp.n + j < Cp.n := by omega
    have htj :
        t (Cp.n + j) = (Cq.t j + 1) / 2 := by
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simp [t, Cp.t_stab Cp.n le_rfl, Cq.t_zero]
      · have hnot : ¬Cp.n + j ≤ Cp.n := by omega
        simp [t, hnot]
    have htj1 :
        t (Cp.n + j + 1) =
          (Cq.t (j + 1) + 1) / 2 := by
      have hnot : ¬Cp.n + j + 1 ≤ Cp.n := by omega
      simp only [t, if_neg hnot]
      rw [show Cp.n + j + 1 = Cp.n + (j + 1) by omega,
        Nat.add_sub_cancel_left]
    change
      (if Cp.n + j < Cp.n then Cp.F (Cp.n + j)
        else Cq.F (Cp.n + j - Cp.n))
          ((p.trans q).extend (t (Cp.n + j + 1))) -
        (if Cp.n + j < Cp.n then Cp.F (Cp.n + j)
          else Cq.F (Cp.n + j - Cp.n))
          ((p.trans q).extend (t (Cp.n + j))) =
        Cq.F j (q.extend (Cq.t (j + 1))) -
          Cq.F j (q.extend (Cq.t j))
    rw [if_neg hnp, Nat.add_sub_cancel_left, htj, htj1,
      trans_extend_right_scaled p q
        (Cq.t_nonneg (j + 1)) (Cq.t_le_one (j + 1)),
      trans_extend_right_scaled p q
        (Cq.t_nonneg j) (Cq.t_le_one j)]

/-- The primitive-continuation integral of a constant path is zero. -/
@[simp] theorem pathPrimValue_refl
    (η : HolomorphicOneForms X) (x : X) :
    pathPrimValue η (Path.refl x).extend
      (Path.refl x).continuous_extend.continuousOn = 0 := by
  obtain ⟨U, F, hU, hxU, _hUpc, hF⟩ :=
    exists_isLocalPrimitiveOn η x
  let C : PrimitiveChain η (Path.refl x).extend :=
    { n := 1
      t := fun k => if k = 0 then 0 else 1
      t_zero := by simp
      t_stab := fun k hk => by
        rw [if_neg (by omega)]
      mono := by
        intro a b hab
        by_cases ha : a = 0
        · subst a
          dsimp
          split_ifs <;> norm_num
        · have hb : b ≠ 0 := by omega
          simp [ha, hb]
      U := fun _ => U
      F := fun _ => F
      isOpen := fun _ => hU
      prim := fun _ => hF
      covers := fun _ s _ => by
        simpa using hxU }
  rw [pathPrimValue_eq η _ C]
  simp [C, PrimitiveChain.value]

/-- Reversing a continuous path negates its primitive-continuation
integral. -/
theorem pathPrimValue_symm
    (η : HolomorphicOneForms X)
    {x y : X} (p : Path x y) :
    pathPrimValue η p.symm.extend
        p.symm.continuous_extend.continuousOn =
      -pathPrimValue η p.extend
        p.continuous_extend.continuousOn := by
  have hhom :=
    pathPrimValue_eq_of_homotopic η (Path.Homotopic.trans_symm p)
  rw [pathPrimValue_trans, pathPrimValue_refl] at hhom
  linear_combination hhom

/-- The primitive-continuation integral only depends on the restriction of
the totalized curve to `[0,1]`. -/
theorem pathPrimValue_congr_Icc
    (η : HolomorphicOneForms X)
    {γ₁ γ₂ : ℝ → X}
    (hγ₁ : ContinuousOn γ₁ (Set.Icc 0 1))
    (hγ₂ : ContinuousOn γ₂ (Set.Icc 0 1))
    (h : Set.EqOn γ₁ γ₂ (Set.Icc 0 1)) :
    pathPrimValue η γ₁ hγ₁ = pathPrimValue η γ₂ hγ₂ := by
  obtain ⟨C₁⟩ := exists_primitiveChain η hγ₁
  let C₂ : PrimitiveChain η γ₂ :=
    { n := C₁.n
      t := C₁.t
      t_zero := C₁.t_zero
      t_stab := C₁.t_stab
      mono := C₁.mono
      U := C₁.U
      F := C₁.F
      isOpen := C₁.isOpen
      prim := C₁.prim
      covers := fun i s hs => by
        rw [← h ⟨C₁.t_nonneg i |>.trans hs.1,
          hs.2.trans (C₁.t_le_one (i + 1))⟩]
        exact C₁.covers i s hs }
  rw [pathPrimValue_eq η hγ₁ C₁,
    pathPrimValue_eq η hγ₂ C₂]
  rw [PrimitiveChain.value, PrimitiveChain.value]
  apply Finset.sum_congr rfl
  intro i hi
  have hiN : i < C₁.n := Finset.mem_range.mp hi
  change
    C₁.F i (γ₁ (C₁.t (i + 1))) -
        C₁.F i (γ₁ (C₁.t i)) =
      C₁.F i (γ₂ (C₁.t (i + 1))) -
        C₁.F i (γ₂ (C₁.t i))
  rw [h ⟨C₁.t_nonneg (i + 1), C₁.t_le_one (i + 1)⟩,
    h ⟨C₁.t_nonneg i, C₁.t_le_one i⟩]

/-- Retyping the endpoints of a path does not change its
primitive-continuation integral. -/
theorem pathPrimValue_cast
    (η : HolomorphicOneForms X)
    {x y x' y' : X} (p : Path x y)
    (hx : x' = x) (hy : y' = y) :
    pathPrimValue η (p.cast hx hy).extend
        (p.cast hx hy).continuous_extend.continuousOn =
      pathPrimValue η p.extend
        p.continuous_extend.continuousOn := by
  apply pathPrimValue_congr_Icc
  intro t ht
  rw [Path.extend_cast]

end PathPrimitiveAlgebra
end SdpBounds
