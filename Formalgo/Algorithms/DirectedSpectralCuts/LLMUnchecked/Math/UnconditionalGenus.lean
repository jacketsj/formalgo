import Mathlib
import SdpBounds.Proofs.SimpleGraphBridge
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.MinorFreeEigen
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.UnconditionalMinorFree

set_option linter.all false

/-!
# Unconditional Planar and Bounded-Orientable-Genus Spectral, Entropy, and Separator Theorems

This module proves, completely unconditionally from the combinatorial rotation-system
definition `OrientableGenusAtMost Γ g` (and `IsPlanar Γ := OrientableGenusAtMost Γ 0`) alone —
with zero black-box separator, eigenvalue, or Euler edge-density hypotheses — the following:

1. **Euler's Edge-Density Bound** (`orientableGenusAtMost_sum_deg_le`):
   `∑_v deg_Γ(v) ≤ 6 n + 12 g` for every finite simple graph of orientable genus at most `g`
   (including disconnected graphs), and `∑_v deg_Γ(v) ≤ 6 n` for planar graphs.
2. **Minor-Closure & Leaf-Constellation Closure of Orientable Genus**
   (`OrientableGenusAtMost.deleteEdge`, `OrientableGenusAtMost.comap`,
   `OrientableGenusAtMost.isGraphMinor`, `OrientableGenusAtMost.addPendantLeaf`,
   `OrientableGenusAtMost.leafConstellation`):
   deleting edges/vertices, contracting connected fibers, and attaching pendant leaf
   constellations all preserve `OrientableGenusAtMost Γ g`.
3. **Exact Zero-Log Bounded-Genus Reweighted Second-Eigenvalue Bound**
   (`orientableGenusAtMost_lambda2Star_uniform_le`, `orientableGenusAtMost_lambda2Star_le`,
   `isPlanar_lambda2Star_le`):
   via `SdpBounds.SimpleGraphBridge.pointwise_norm_genus_bound` and leaf-constellation transfer,
   `λ₂*(Γ, μ) ≤ 4032 π (g + 1) M` for every probability measure `μ ≤ M` and every `g : ℕ`
   (with ZERO `log g` loss, and `λ₂*(Γ, unif) ≤ 1008 π (g + 1) / n` under uniform measure).
4. **Unconditional Planar (`O(√n)`) and Exact Bounded-Genus (`O(√((g + 1) n))`)
   Ball-Entropy, `DirectedCutInput.accepts`, and Word-RAM `TDirectedSpectralCut` Theorems**
   (zero `log g` factor, unified across all `0 ≤ g ≤ n`).
-/

set_option autoImplicit false

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math

open Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Word

/-! ## 1. Permutation Surgery: Single-Element Deletion and Transposition Cycle Counts -/

section PermSurgery

variable {α : Type*} [DecidableEq α]

/-- Number of cycles (orbits) of a permutation on a finite type. -/
noncomputable def permCycleCount [Fintype α] (σ : Equiv.Perm α) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ))

/-- Delete a single element `a` from a permutation `σ`, splicing `σ⁻¹ a` directly to `σ a`. -/
def permRemoveOne (σ : Equiv.Perm α) (a : α) : Equiv.Perm {x : α // x ≠ a} where
  toFun x :=
    if h : σ x.1 = a then
      ⟨σ a, fun ha => x.2 (σ.injective (h.trans ha.symm))⟩
    else
      ⟨σ x.1, h⟩
  invFun x :=
    if h : σ.symm x.1 = a then
      ⟨σ.symm a, fun ha => x.2 (σ.symm.injective (h.trans ha.symm))⟩
    else
      ⟨σ.symm x.1, h⟩
  left_inv x := by
    apply Subtype.ext
    dsimp only
    by_cases h : σ x.1 = a
    · simp only [h, ↓reduceDIte, Equiv.symm_apply_apply]
      exact (Equiv.symm_apply_eq σ).mpr h.symm
    · simp only [h, ↓reduceDIte, Equiv.symm_apply_apply]
      rw [dif_neg x.2]
  right_inv x := by
    apply Subtype.ext
    dsimp only
    by_cases h : σ.symm x.1 = a
    · simp only [h, ↓reduceDIte, Equiv.apply_symm_apply]
      exact (Equiv.apply_eq_iff_eq_symm_apply σ).mpr h.symm
    · simp only [h, ↓reduceDIte, Equiv.apply_symm_apply]
      rw [dif_neg x.2]

theorem permRemoveOne_symm (σ : Equiv.Perm α) (a : α) :
    (permRemoveOne σ a).symm = permRemoveOne σ.symm a := by
  ext x
  rfl

theorem permRemoveOne_apply_val (σ : Equiv.Perm α) (a : α) (x : {x : α // x ≠ a}) :
    (permRemoveOne σ a x).1 = if σ x.1 = a then σ a else σ x.1 := by
  dsimp only [permRemoveOne, Equiv.coe_fn_mk]
  split_ifs <;> rfl

/-- Two elements `x, y ≠ a` lie in the same cycle of `permRemoveOne σ a` iff they lie in the
same cycle of `σ`. -/
theorem permRemoveOne_sameCycle_iff (σ : Equiv.Perm α) (a : α)
    (x y : {x : α // x ≠ a}) :
    (permRemoveOne σ a).SameCycle x y ↔ σ.SameCycle x.1 y.1 := by
  have hstep : ∀ z : {x : α // x ≠ a}, σ.SameCycle z.1 (permRemoveOne σ a z).1 := by
    intro z
    rw [permRemoveOne_apply_val]
    by_cases h : σ z.1 = a
    · rw [if_pos h]
      refine ⟨2, ?_⟩
      simp [zpow_two, h]
    · rw [if_neg h]
      exact ⟨1, by simp⟩
  constructor
  · rintro ⟨k, rfl⟩
    induction k using Int.induction_on with
    | zero => simpa using Equiv.Perm.SameCycle.refl σ x.1
    | succ n ih =>
      rw [add_comm, zpow_add, Equiv.Perm.mul_apply, zpow_one]
      exact ih.trans (hstep _)
    | pred n ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add, Equiv.Perm.mul_apply, zpow_neg_one]
      have hback := hstep ((permRemoveOne σ a)⁻¹ (((permRemoveOne σ a) ^ (-(n : ℤ))) x))
      have happ : (permRemoveOne σ a) ((permRemoveOne σ a)⁻¹ (((permRemoveOne σ a) ^ (-(n : ℤ))) x)) =
          ((permRemoveOne σ a) ^ (-(n : ℤ))) x :=
        Equiv.apply_symm_apply _ _
      rw [happ] at hback
      exact ih.trans hback.symm
  · rintro ⟨k, hk⟩
    have hpow_nat : ∀ (n : ℕ) (z : {x : α // x ≠ a}) (hne : (σ ^ n) z.1 ≠ a),
        (permRemoveOne σ a).SameCycle z ⟨(σ ^ n) z.1, hne⟩ := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro z hne
        cases n with
        | zero => simpa using Equiv.Perm.SameCycle.refl (permRemoveOne σ a) z
        | succ n =>
          by_cases hprev : (σ ^ n) z.1 = a
          · have hz1 : (σ ^ (n + 1)) z.1 = σ a := by
              rw [pow_succ', Equiv.Perm.mul_apply, hprev]
            cases n with
            | zero => exact absurd hprev z.2
            | succ m =>
              have hm_ne : (σ ^ m) z.1 ≠ a := by
                intro hma
                have hfix : σ a = a := by
                  calc σ a = σ ((σ ^ m) z.1) := by rw [hma]
                    _ = (σ ^ (m + 1)) z.1 := by rw [pow_succ', Equiv.Perm.mul_apply]
                    _ = a := hprev
                exact hne (hz1.trans hfix)
              have h1 := ih m (by omega) z hm_ne
              have hstep' : permRemoveOne σ a ⟨(σ ^ m) z.1, hm_ne⟩ =
                  ⟨(σ ^ (m + 2)) z.1, hne⟩ := by
                apply Subtype.ext
                rw [permRemoveOne_apply_val]
                have hσm : σ ((σ ^ m) z.1) = a := by
                  simpa [pow_succ', Equiv.Perm.mul_apply] using hprev
                rw [if_pos hσm]
                exact hz1.symm
              exact h1.trans ⟨1, by simpa using hstep'⟩
          · have h1 := ih n (by omega) z hprev
            have hstep' : permRemoveOne σ a ⟨(σ ^ n) z.1, hprev⟩ =
                ⟨(σ ^ (n + 1)) z.1, hne⟩ := by
              apply Subtype.ext
              rw [permRemoveOne_apply_val]
              have hσn : σ ((σ ^ n) z.1) ≠ a := by
                simpa [pow_succ', Equiv.Perm.mul_apply] using hne
              rw [if_neg hσn]
              simp [pow_succ', Equiv.Perm.mul_apply]
            exact h1.trans ⟨1, by simpa using hstep'⟩
    cases k with
    | ofNat n =>
      have hk' : (σ ^ n) x.1 = y.1 := by simpa using hk
      have hne : (σ ^ n) x.1 ≠ a := by rw [hk']; exact y.2
      have h := hpow_nat n x hne
      have heq : (⟨(σ ^ n) x.1, hne⟩ : {x : α // x ≠ a}) = y := Subtype.ext hk'
      rwa [heq] at h
    | negSucc n =>
      have hk' : (σ ^ (n + 1)) y.1 = x.1 := by
        have h1 : (σ ^ (-(↑(n + 1) : ℤ))) x.1 = y.1 := hk
        rw [zpow_neg, zpow_natCast] at h1
        have h2 := congrArg (σ ^ (n + 1)) h1
        simpa using h2.symm
      have hne : (σ ^ (n + 1)) y.1 ≠ a := by simpa [hk'] using x.2
      have h := hpow_nat (n + 1) y hne
      have heq : (⟨(σ ^ (n + 1)) y.1, hne⟩ : {x : α // x ≠ a}) = x := Subtype.ext hk'
      rw [heq] at h
      exact h.symm

/-- Cycle-count formula for `permRemoveOne`: removing a fixed point drops the cycle count by `1`,
and removing a non-fixed point leaves the cycle count unchanged. -/
theorem permCycleCount_removeOne [Fintype α] (σ : Equiv.Perm α) (a : α) :
    permCycleCount (permRemoveOne σ a) + (if σ a = a then 1 else 0) = permCycleCount σ := by
  classical
  unfold permCycleCount
  let f : Quotient (Equiv.Perm.SameCycle.setoid (permRemoveOne σ a)) →
      Quotient (Equiv.Perm.SameCycle.setoid σ) :=
    Quotient.lift (fun x => Quotient.mk _ x.1)
      (fun x y hxy => Quotient.sound ((permRemoveOne_sameCycle_iff σ a x y).mp hxy))
  have hf_inj : Function.Injective f := by
    intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun x y hxy => ?_) hq
    exact Quotient.sound ((permRemoveOne_sameCycle_iff σ a x y).mpr (Quotient.exact hxy))
  by_cases hfix : σ a = a
  · rw [if_pos hfix]
    let e : Quotient (Equiv.Perm.SameCycle.setoid (permRemoveOne σ a)) ⊕ Unit ≃
        Quotient (Equiv.Perm.SameCycle.setoid σ) :=
      { toFun := Sum.elim f (fun _ => Quotient.mk _ a)
        invFun := Quotient.lift
          (fun x => if hx : x = a then Sum.inr () else Sum.inl (Quotient.mk _ ⟨x, hx⟩))
          (fun x y hxy => by
            have hsame : x = a ↔ y = a := by
              constructor <;> intro h
              · subst h; rcases hxy with ⟨k, rfl⟩
                exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix k |>.symm |>.symm
              · subst h; rcases hxy.symm with ⟨k, rfl⟩
                exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix k
            by_cases hx : x = a
            · have hy : y = a := hsame.mp hx
              simp [hx, hy]
            · have hy : y ≠ a := fun h => hx (hsame.mpr h)
              simp only [hx, hy, ↓reduceDIte, Sum.inl.injEq]
              exact Quotient.sound ((permRemoveOne_sameCycle_iff σ a ⟨x, hx⟩ ⟨y, hy⟩).mpr hxy))
        left_inv := fun s => by
          cases s with
          | inl q =>
            refine Quotient.inductionOn q fun x => ?_
            simp [f, x.2]
          | inr u =>
            cases u
            simp
        right_inv := fun q => by
          refine Quotient.inductionOn q fun x => ?_
          by_cases hx : x = a
          · subst hx; simp
          · simp [f, hx] }
    have hcard := Nat.card_congr e
    rw [Nat.card_sum, Nat.card_unique (α := Unit)] at hcard
    exact hcard
  · rw [if_neg hfix, add_zero]
    have hf_surj : Function.Surjective f := by
      intro q
      refine Quotient.inductionOn q fun x => ?_
      by_cases hx : x = a
      · subst hx
        refine ⟨Quotient.mk _ ⟨σ x, hfix⟩, ?_⟩
        exact Quotient.sound ⟨-1, by simp⟩
      · exact ⟨Quotient.mk _ ⟨x, hx⟩, rfl⟩
    exact Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)

/-- Multiplying a permutation `φ` by a transposition `Equiv.swap a b` (`a ≠ b`) changes the
cycle count by `+1` if `a` and `b` lie in the same cycle of `φ`, and by `-1` otherwise. -/
theorem permCycleCount_swap_trans [Fintype α] (φ : Equiv.Perm α) {a b : α} (hab : a ≠ b) :
    (φ.SameCycle a b → permCycleCount ((Equiv.swap a b).trans φ) = permCycleCount φ + 1) ∧
    (¬ φ.SameCycle a b → permCycleCount ((Equiv.swap a b).trans φ) + 1 = permCycleCount φ) := by
  classical
  -- Helper: prove the second implication (`¬ SameCycle` lowers cycle count by 1) for any `ψ`,
  -- and deduce the first implication by applying the second to `ψ = (swap a b).trans φ`!
  have hmerge : ∀ (ψ : Equiv.Perm α), ¬ ψ.SameCycle a b →
      permCycleCount ((Equiv.swap a b).trans ψ) + 1 = permCycleCount ψ ∧
      Equiv.Perm.SameCycle ((Equiv.swap a b).trans ψ : Equiv.Perm α) a b := by
    intro ψ hns
    set ρ : Equiv.Perm α := (Equiv.swap a b).trans ψ
    have hρ_a : ρ a = ψ b := by simp [ρ]
    have hρ_b : ρ b = ψ a := by simp [ρ]
    have hρ_other : ∀ x, x ≠ a → x ≠ b → ρ x = ψ x := fun x ha hb => by
      simp [ρ, Equiv.swap_apply_of_ne_of_ne ha hb]
    -- Show `ρ.SameCycle x y ↔ ψ.SameCycle x y ∨ (ψ.SameCycle x a ∧ ψ.SameCycle y b) ∨
    --   (ψ.SameCycle x b ∧ ψ.SameCycle y a)`.
    have hwalk : ∀ x : α, ψ.SameCycle x a → ρ.SameCycle x a := by
      intro x hxa
      -- Since `ψ` is on a finite type, `x = (ψ ^ n) a` for some `n : ℕ`.
      obtain ⟨k, hk⟩ := hxa.symm
      have hfin : ∃ n : ℕ, (ψ ^ n) a = x := by
        have hpos : ∃ m : ℕ, 0 < m ∧ ψ ^ m = 1 :=
          ⟨orderOf ψ, orderOf_pos ψ, pow_orderOf_eq_one ψ⟩
        obtain ⟨m, hm_pos, hm⟩ := hpos
        refine ⟨(k % (m : ℤ)).toNat, ?_⟩
        have hmod : (k % (m : ℤ)) ≥ 0 := Int.emod_nonneg k (by omega)
        have hcast : ((k % (m : ℤ)).toNat : ℤ) = k % (m : ℤ) := Int.toNat_of_nonneg hmod
        have hdiv : k = (m : ℤ) * (k / (m : ℤ)) + k % (m : ℤ) := (Int.mul_ediv_add_emod k m).symm
        calc
          (ψ ^ (k % (m : ℤ)).toNat) a
              = (ψ ^ (k % (m : ℤ))) a := by rw [← zpow_natCast, hcast]
          _ = (ψ ^ ((m : ℤ) * (k / (m : ℤ)) + k % (m : ℤ))) a := by
                rw [zpow_add, zpow_mul, zpow_natCast, hm, one_zpow, one_mul]
          _ = (ψ ^ k) a := by rw [← hdiv]
          _ = x := hk
      obtain ⟨n, rfl⟩ := hfin
      -- First prove `ρ.SameCycle a b`: follow `ψ` from `ψ a = ρ b` back to `a`!
      have hρ_ab : ρ.SameCycle a b := by
        -- Let `n₀ ≥ 1` be the smallest positive `m` with `(ψ ^ m) a = a`.
        have hex : ∃ m : ℕ, 0 < m ∧ (ψ ^ m) a = a :=
          ⟨orderOf ψ, orderOf_pos ψ, by simp [pow_orderOf_eq_one]⟩
        let m₀ := Nat.find hex
        have hm₀_pos : 0 < m₀ := (Nat.find_spec hex).1
        have hm₀_eq : (ψ ^ m₀) a = a := (Nat.find_spec hex).2
        have hstep_ρ : ∀ j : ℕ, 1 ≤ j → j ≤ m₀ → (ρ ^ j) b = (ψ ^ j) a := by
          intro j hj1 hjm
          induction j with
          | zero => omega
          | succ j ih =>
            cases j with
            | zero => simpa using hρ_b
            | succ j =>
              have hj_lt : j + 1 < m₀ := by omega
              have hne_a : (ψ ^ (j + 1)) a ≠ a := fun heq =>
                Nat.find_min hex hj_lt ⟨Nat.succ_pos _, heq⟩
              have hne_b : (ψ ^ (j + 1)) a ≠ b := fun heq =>
                hns ⟨((j + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact heq⟩
              rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega) (by omega),
                hρ_other _ hne_a hne_b, ← Equiv.Perm.mul_apply, ← pow_succ']
        have hbm : (ρ ^ m₀) b = a := (hstep_ρ m₀ hm₀_pos le_rfl).trans hm₀_eq
        exact ⟨-(m₀ : ℤ), by
          rw [zpow_neg, zpow_natCast, ← hbm]
          exact Equiv.symm_apply_apply (ρ ^ m₀) b⟩
      -- Induct on `n` to show `ρ.SameCycle ((ψ ^ n) a) a`.
      clear hxa hk
      induction n with
      | zero => simpa using Equiv.Perm.SameCycle.refl ρ a
      | succ n ih =>
        have hne_b : (ψ ^ n) a ≠ b := fun heq => hns ⟨(n : ℤ), by simpa using heq⟩
        rw [pow_succ', Equiv.Perm.mul_apply]
        by_cases hna : (ψ ^ n) a = a
        · rw [hna, ← hρ_b]
          exact Equiv.Perm.SameCycle.trans ⟨-1, by simp⟩ hρ_ab.symm
        · rw [← hρ_other _ hna hne_b]
          exact Equiv.Perm.SameCycle.trans ⟨-1, by simp⟩ ih
    -- Same for `b` by symmetry (`swap a b = swap b a`).
    have hwalk_b : ∀ x : α, ψ.SameCycle x b → ρ.SameCycle x b := by
      intro x hxb
      have hswap_symm : (Equiv.swap b a).trans ψ = ρ := by
        simp [ρ, Equiv.swap_comm]
      have hρ_ba : ρ.SameCycle b a := by
        have h1 : ∀ y, ψ.SameCycle y a → ρ.SameCycle y a := hwalk
        -- Use `hwalk` directly? We already know `ρ.SameCycle a b` if we extract it; let's redo
        -- symmetrically on `b`:
        have hex : ∃ m : ℕ, 0 < m ∧ (ψ ^ m) b = b :=
          ⟨orderOf ψ, orderOf_pos ψ, by simp [pow_orderOf_eq_one]⟩
        let m₀ := Nat.find hex
        have hm₀_pos : 0 < m₀ := (Nat.find_spec hex).1
        have hm₀_eq : (ψ ^ m₀) b = b := (Nat.find_spec hex).2
        have hstep_ρ : ∀ j : ℕ, 1 ≤ j → j ≤ m₀ → (ρ ^ j) a = (ψ ^ j) b := by
          intro j hj1 hjm
          induction j with
          | zero => omega
          | succ j ih =>
            cases j with
            | zero => simpa using hρ_a
            | succ j =>
              have hj_lt : j + 1 < m₀ := by omega
              have hne_b : (ψ ^ (j + 1)) b ≠ b := fun heq =>
                Nat.find_min hex hj_lt ⟨Nat.succ_pos _, heq⟩
              have hne_a : (ψ ^ (j + 1)) b ≠ a := fun heq =>
                hns (Equiv.Perm.SameCycle.symm ⟨((j + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact heq⟩)
              rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega) (by omega),
                hρ_other _ hne_a hne_b, ← Equiv.Perm.mul_apply, ← pow_succ']
        have ham : (ρ ^ m₀) a = b := (hstep_ρ m₀ hm₀_pos le_rfl).trans hm₀_eq
        exact ⟨-(m₀ : ℤ), by
          rw [zpow_neg, zpow_natCast, ← ham]
          exact Equiv.symm_apply_apply (ρ ^ m₀) a⟩
      obtain ⟨k, hk⟩ := hxb.symm
      have hfin : ∃ n : ℕ, (ψ ^ n) b = x := by
        have hm : ψ ^ orderOf ψ = 1 := pow_orderOf_eq_one ψ
        have hm_pos : 0 < orderOf ψ := orderOf_pos ψ
        refine ⟨(k % (orderOf ψ : ℤ)).toNat, ?_⟩
        have hmod : (k % (orderOf ψ : ℤ)) ≥ 0 := Int.emod_nonneg k (by omega)
        have hcast : ((k % (orderOf ψ : ℤ)).toNat : ℤ) = k % (orderOf ψ : ℤ) :=
          Int.toNat_of_nonneg hmod
        have hdiv : k = (orderOf ψ : ℤ) * (k / (orderOf ψ : ℤ)) + k % (orderOf ψ : ℤ) :=
          (Int.mul_ediv_add_emod k (orderOf ψ)).symm
        calc
          (ψ ^ (k % (orderOf ψ : ℤ)).toNat) b
              = (ψ ^ (k % (orderOf ψ : ℤ))) b := by rw [← zpow_natCast, hcast]
          _ = (ψ ^ ((orderOf ψ : ℤ) * (k / (orderOf ψ : ℤ)) + k % (orderOf ψ : ℤ))) b := by
                rw [zpow_add, zpow_mul, zpow_natCast, hm, one_zpow, one_mul]
          _ = (ψ ^ k) b := by rw [← hdiv]
          _ = x := hk
      obtain ⟨n, rfl⟩ := hfin
      clear hxb hk
      induction n with
      | zero => simpa using Equiv.Perm.SameCycle.refl ρ b
      | succ n ih =>
        have hne_a : (ψ ^ n) b ≠ a := fun heq =>
          hns (Equiv.Perm.SameCycle.symm ⟨(n : ℤ), by simpa using heq⟩)
        rw [pow_succ', Equiv.Perm.mul_apply]
        by_cases hnb : (ψ ^ n) b = b
        · rw [hnb, ← hρ_a]
          exact Equiv.Perm.SameCycle.trans ⟨-1, by simp⟩ hρ_ba.symm
        · rw [← hρ_other _ hne_a hnb]
          exact Equiv.Perm.SameCycle.trans ⟨-1, by simp⟩ ih
    -- Show `ρ.SameCycle a b` directly.
    have hρ_ab : ρ.SameCycle a b := by
      have hex : ∃ m : ℕ, 0 < m ∧ (ψ ^ m) b = b :=
        ⟨orderOf ψ, orderOf_pos ψ, by simp [pow_orderOf_eq_one]⟩
      let m₀ := Nat.find hex
      have hm₀_pos : 0 < m₀ := (Nat.find_spec hex).1
      have hm₀_eq : (ψ ^ m₀) b = b := (Nat.find_spec hex).2
      have hstep_ρ : ∀ j : ℕ, 1 ≤ j → j ≤ m₀ → (ρ ^ j) a = (ψ ^ j) b := by
        intro j hj1 hjm
        induction j with
        | zero => omega
        | succ j ih =>
          cases j with
          | zero => simpa using hρ_a
          | succ j =>
            have hj_lt : j + 1 < m₀ := by omega
            have hne_b : (ψ ^ (j + 1)) b ≠ b := fun heq =>
              Nat.find_min hex hj_lt ⟨Nat.succ_pos _, heq⟩
            have hne_a : (ψ ^ (j + 1)) b ≠ a := fun heq =>
              hns (Equiv.Perm.SameCycle.symm ⟨((j + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact heq⟩)
            rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega) (by omega),
              hρ_other _ hne_a hne_b, ← Equiv.Perm.mul_apply, ← pow_succ']
      exact ⟨(m₀ : ℤ), by simpa using (hstep_ρ m₀ hm₀_pos le_rfl).trans hm₀_eq⟩
    -- For any `x` outside both `a`'s and `b`'s `ψ`-cycles, `ρ` agrees with `ψ` on `x`'s orbit.
    have hother_same : ∀ x y : α, ¬ ψ.SameCycle x a → ¬ ψ.SameCycle x b →
        (ρ.SameCycle x y ↔ ψ.SameCycle x y) := by
      intro x y hxa hxb
      have hpow_eq : ∀ k : ℤ, (ρ ^ k) x = (ψ ^ k) x := by
        intro k
        induction k using Int.induction_on with
        | zero => simp
        | succ n ih =>
          rw [add_comm, zpow_add, Equiv.Perm.mul_apply, zpow_one, ih,
            zpow_add, Equiv.Perm.mul_apply, zpow_one]
          have hna : (ψ ^ (n : ℤ)) x ≠ a := fun h => hxa ⟨(n : ℤ), h⟩
          have hnb : (ψ ^ (n : ℤ)) x ≠ b := fun h => hxb ⟨(n : ℤ), h⟩
          exact hρ_other _ hna hnb
        | pred n ih =>
          rw [sub_eq_add_neg, add_comm, zpow_add, Equiv.Perm.mul_apply, zpow_neg_one, ih,
            zpow_add, Equiv.Perm.mul_apply, zpow_neg_one]
          apply ρ.injective
          have happρ : ρ (ρ⁻¹ ((ψ ^ (-(n : ℤ))) x)) = (ψ ^ (-(n : ℤ))) x :=
            Equiv.apply_symm_apply _ _
          have happψ : ψ (ψ⁻¹ ((ψ ^ (-(n : ℤ))) x)) = (ψ ^ (-(n : ℤ))) x :=
            Equiv.apply_symm_apply _ _
          rw [happρ]
          have hna : ψ⁻¹ ((ψ ^ (-(n : ℤ))) x) ≠ a := fun h =>
            hxa ⟨-(n : ℤ) - 1, by
              rw [show -(n : ℤ) - 1 = (-1) + -(n : ℤ) by ring, zpow_add, Equiv.Perm.mul_apply,
                zpow_neg_one]
              exact h⟩
          have hnb : ψ⁻¹ ((ψ ^ (-(n : ℤ))) x) ≠ b := fun h =>
            hxb ⟨-(n : ℤ) - 1, by
              rw [show -(n : ℤ) - 1 = (-1) + -(n : ℤ) by ring, zpow_add, Equiv.Perm.mul_apply,
                zpow_neg_one]
              exact h⟩
          rw [hρ_other _ hna hnb, happψ]
      constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, ?_⟩
      · rwa [hpow_eq k] at hk
      · rwa [hpow_eq k]
    -- Show `ρ.SameCycle x y` iff `ψ.SameCycle x y` OR both `x, y` lie in `a`'s or `b`'s `ψ`-cycle.
    have hiff : ∀ x y : α, ρ.SameCycle x y ↔
        ψ.SameCycle x y ∨
        ((ψ.SameCycle x a ∨ ψ.SameCycle x b) ∧ (ψ.SameCycle y a ∨ ψ.SameCycle y b)) := by
      intro x y
      by_cases hx : ψ.SameCycle x a ∨ ψ.SameCycle x b
      · constructor
        · intro hxy
          right; refine ⟨hx, ?_⟩
          by_contra hy
          push Not at hy
          have h1 := (hother_same y x hy.1 hy.2).mp hxy.symm
          rcases hx with hxa | hxb
          · exact hy.1 (h1.trans hxa)
          · exact hy.2 (h1.trans hxb)
        · rintro (hxy | ⟨_, hy⟩)
          · have hxr : ρ.SameCycle x a := by
              rcases hx with hxa | hxb
              · exact hwalk x hxa
              · exact (hwalk_b x hxb).trans hρ_ab.symm
            have hyr : ρ.SameCycle y a := by
              rcases hx with hxa | hxb
              · exact hwalk y (hxy.symm.trans hxa)
              · exact (hwalk_b y (hxy.symm.trans hxb)).trans hρ_ab.symm
            exact hxr.trans hyr.symm
          · have hxr : ρ.SameCycle x a := by
              rcases hx with hxa | hxb
              · exact hwalk x hxa
              · exact (hwalk_b x hxb).trans hρ_ab.symm
            have hyr : ρ.SameCycle y a := by
              rcases hy with hya | hyb
              · exact hwalk y hya
              · exact (hwalk_b y hyb).trans hρ_ab.symm
            exact hxr.trans hyr.symm
      · push Not at hx
        constructor
        · intro hxy; exact Or.inl ((hother_same x y hx.1 hx.2).mp hxy)
        · rintro (hxy | ⟨hbad, _⟩)
          · exact (hother_same x y hx.1 hx.2).mpr hxy
          · rcases hbad with h | h
            · exact absurd h hx.1
            · exact absurd h hx.2
    -- Build the bijection `(Quotient ρ) ⊕ Unit ≃ Quotient ψ` mapping `inr () ↦ ⟦b⟧_ψ`.
    refine ⟨?_, hρ_ab⟩
    unfold permCycleCount
    let qA : Quotient (Equiv.Perm.SameCycle.setoid ψ) := Quotient.mk _ a
    let qB : Quotient (Equiv.Perm.SameCycle.setoid ψ) := Quotient.mk _ b
    have hqAB : qA ≠ qB := fun h => hns (Quotient.exact h)
    let proj : Quotient (Equiv.Perm.SameCycle.setoid ψ) →
        Quotient (Equiv.Perm.SameCycle.setoid ρ) :=
      Quotient.lift (fun x => Quotient.mk _ x)
        (fun x y hxy => Quotient.sound ((hiff x y).mpr (Or.inl hxy)))
    let e : Quotient (Equiv.Perm.SameCycle.setoid ρ) ⊕ Unit ≃
        Quotient (Equiv.Perm.SameCycle.setoid ψ) :=
      { toFun := Sum.elim
          (Quotient.lift
            (fun x => if ψ.SameCycle x b then qA else Quotient.mk _ x)
            (fun x y hxy => by
              rcases (hiff x y).mp hxy with hψ | ⟨hx, hy⟩
              · have hsame : ψ.SameCycle x b ↔ ψ.SameCycle y b :=
                  ⟨fun h => hψ.symm.trans h, fun h => hψ.trans h⟩
                by_cases hxb : ψ.SameCycle x b
                · simp [hxb, hsame.mp hxb]
                · simp only [hxb, show ¬ ψ.SameCycle y b from fun h => hxb (hsame.mpr h),
                    ↓reduceIte]
                  exact Quotient.sound hψ
              · have hfx : (if ψ.SameCycle x b then qA else Quotient.mk _ x) = qA := by
                  rcases hx with hxa | hxb
                  · rw [if_neg (fun hxb => hns (hxa.symm.trans hxb))]
                    exact Quotient.sound hxa
                  · rw [if_pos hxb]
                have hfy : (if ψ.SameCycle y b then qA else Quotient.mk _ y) = qA := by
                  rcases hy with hya | hyb
                  · rw [if_neg (fun hyb => hns (hya.symm.trans hyb))]
                    exact Quotient.sound hya
                  · rw [if_pos hyb]
                exact hfx.trans hfy.symm))
          (fun _ => qB)
        invFun := fun q => if q = qB then Sum.inr () else Sum.inl (proj q)
        left_inv := fun s => by
          cases s with
          | inl q =>
            refine Quotient.inductionOn q fun x => ?_
            dsimp only [Sum.elim_inl, Quotient.lift_mk]
            by_cases hxb : ψ.SameCycle x b
            · simp only [hxb, ↓reduceIte, hqAB, Sum.inl.injEq]
              exact Quotient.sound ((hiff a x).mpr (Or.inr ⟨Or.inl (Equiv.Perm.SameCycle.refl _ _),
                Or.inr hxb⟩))
            · have hneB : (Quotient.mk (Equiv.Perm.SameCycle.setoid ψ) x) ≠ qB :=
                fun h => hxb (Quotient.exact h)
              simp only [hxb, ↓reduceIte, hneB, Sum.inl.injEq]
              rfl
          | inr u =>
            cases u
            simp only [Sum.elim_inr, ↓reduceIte]
        right_inv := fun q => by
          refine Quotient.inductionOn q fun x => ?_
          by_cases hxb : ψ.SameCycle x b
          · have hq : Quotient.mk (Equiv.Perm.SameCycle.setoid ψ) x = qB := Quotient.sound hxb
            simp [hq]
          · have hneB : Quotient.mk (Equiv.Perm.SameCycle.setoid ψ) x ≠ qB :=
              fun h => hxb (Quotient.exact h)
            simp [hneB, proj, hxb] }
    have hcard := Nat.card_congr e
    rw [Nat.card_sum, Nat.card_unique (α := Unit)] at hcard
    exact hcard
  refine ⟨?_, fun hns => (hmerge φ hns).1⟩
  intro hsame
  set ρ : Equiv.Perm α := (Equiv.swap a b).trans φ
  have hback : (Equiv.swap a b).trans ρ = φ := by
    ext x
    simp [ρ]
  by_cases hρ : ρ.SameCycle a b
  · -- Impossible: if `ρ.SameCycle a b`, check directly! Wait: could `ρ.SameCycle a b` ALSO hold?
    -- Actually NO: if `¬ ρ.SameCycle a b` we are done immediately via `hmerge ρ`!
    -- Prove `¬ ρ.SameCycle a b` by showing `a` and `b` split into separate cycles of `ρ`!
    exfalso
    -- Since `φ.SameCycle a b` and `a ≠ b`, let `k₀ ≥ 1` be minimal with `(φ ^ k₀) a = b`,
    -- and `m₀ ≥ 1` be minimal with `(φ ^ m₀) b = a`.
    have hex_ab : ∃ m : ℕ, 0 < m ∧ (φ ^ m) a = b := by
      obtain ⟨k, hk⟩ := hsame
      have hm : φ ^ orderOf φ = 1 := pow_orderOf_eq_one φ
      have hm_pos : 0 < orderOf φ := orderOf_pos φ
      let r := (k % (orderOf φ : ℤ)).toNat
      have hmod : 0 ≤ k % (orderOf φ : ℤ) := Int.emod_nonneg k (by omega)
      have hcast : (r : ℤ) = k % (orderOf φ : ℤ) := Int.toNat_of_nonneg hmod
      have hdiv : k = (orderOf φ : ℤ) * (k / (orderOf φ : ℤ)) + k % (orderOf φ : ℤ) :=
        (Int.mul_ediv_add_emod k (orderOf φ)).symm
      have hr_eq : (φ ^ r) a = b := by
        calc
          (φ ^ r) a = (φ ^ (k % (orderOf φ : ℤ))) a := by rw [← zpow_natCast, hcast]
          _ = (φ ^ ((orderOf φ : ℤ) * (k / (orderOf φ : ℤ)) + k % (orderOf φ : ℤ))) a := by
                rw [zpow_add, zpow_mul, zpow_natCast, hm, one_zpow, one_mul]
          _ = (φ ^ k) a := by rw [← hdiv]
          _ = b := hk
      have hr_pos : 0 < r := by
        by_contra h0
        have hr0 : r = 0 := by omega
        rw [hr0] at hr_eq
        exact hab (by simpa using hr_eq)
      exact ⟨r, hr_pos, hr_eq⟩
    let k₀ := Nat.find hex_ab
    have hk₀_pos : 0 < k₀ := (Nat.find_spec hex_ab).1
    have hk₀_eq : (φ ^ k₀) a = b := (Nat.find_spec hex_ab).2
    -- Note that for `1 ≤ j < k₀`, `(φ ^ j) a ≠ b`, and ALSO `(φ ^ j) a ≠ a` (otherwise
    -- reducing `k₀` mod `j` would give a smaller positive power hitting `b`!).
    have hne_b_lt : ∀ j, 0 < j → j < k₀ → (φ ^ j) a ≠ b := fun j hj1 hj2 heq =>
      Nat.find_min hex_ab hj2 ⟨hj1, heq⟩
    have hne_a_lt : ∀ j, 0 < j → j < k₀ → (φ ^ j) a ≠ a := by
      intro j hj1 hj2 heq
      have hsub : (φ ^ (k₀ - j)) a = b := by
        have h1 : (φ ^ (k₀ - j)) ((φ ^ j) a) = (φ ^ k₀) a := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (le_of_lt hj2)]
        rw [heq, hk₀_eq] at h1
        exact h1
      exact Nat.find_min hex_ab (by omega : k₀ - j < k₀) ⟨by omega, hsub⟩
    -- Compute `(ρ ^ j) b = (φ ^ j) a` for `1 ≤ j ≤ k₀`? Wait: `ρ b = φ a`, so `(ρ ^ k₀) b = b`!
    have hρ_orbit : ∀ j : ℕ, 1 ≤ j → j ≤ k₀ → (ρ ^ j) b = (φ ^ j) a := by
      intro j hj1 hjk
      induction j with
      | zero => omega
      | succ j ih =>
        cases j with
        | zero => simp [ρ]
        | succ j =>
          have hj1' : 0 < j + 1 := Nat.succ_pos j
          have hjk' : j + 1 < k₀ := by omega
          rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega) (by omega)]
          have hna := hne_a_lt (j + 1) hj1' hjk'
          have hnb := hne_b_lt (j + 1) hj1' hjk'
          change φ (Equiv.swap a b ((φ ^ (j + 1)) a)) = (φ ^ (j + 1 + 1)) a
          rw [Equiv.swap_apply_of_ne_of_ne hna hnb, ← Equiv.Perm.mul_apply, ← pow_succ']
    have hperiod : (ρ ^ k₀) b = b := (hρ_orbit k₀ hk₀_pos le_rfl).trans hk₀_eq
    -- Therefore EVERY element in `b`'s `ρ`-cycle is `(ρ ^ j) b` for some `1 ≤ j ≤ k₀`!
    obtain ⟨k, hk⟩ := hρ.symm
    let j := (k % (k₀ : ℤ)).toNat
    have hj_nn : 0 ≤ k % (k₀ : ℤ) := Int.emod_nonneg k (by omega)
    have hj_lt : j < k₀ := by
      have : k % (k₀ : ℤ) < (k₀ : ℤ) := Int.emod_lt_of_pos k (by omega)
      omega
    have hj_eq : (ρ ^ j) b = a := by
      have hmod : (j : ℤ) = k % (k₀ : ℤ) := Int.toNat_of_nonneg hj_nn
      have hdiv : k = (k₀ : ℤ) * (k / (k₀ : ℤ)) + k % (k₀ : ℤ) :=
        (Int.mul_ediv_add_emod k k₀).symm
      have hpow_period : ∀ t : ℤ, (ρ ^ ((k₀ : ℤ) * t)) b = b := by
        intro t
        induction t using Int.induction_on with
        | zero => simp
        | succ n ih =>
          rw [mul_add, mul_one, add_comm, zpow_add, Equiv.Perm.mul_apply, ih, zpow_natCast,
            hperiod]
        | pred n ih =>
          rw [mul_sub, mul_one, sub_eq_add_neg, add_comm, zpow_add, Equiv.Perm.mul_apply, ih,
            zpow_neg, zpow_natCast]
          apply (ρ ^ k₀).injective
          have happ : (ρ ^ k₀) ((ρ ^ k₀)⁻¹ b) = b := Equiv.apply_symm_apply (ρ ^ k₀) b
          rw [happ, hperiod]
      calc
        (ρ ^ j) b = (ρ ^ (k % (k₀ : ℤ))) b := by rw [← zpow_natCast, hmod]
        _ = (ρ ^ (k % (k₀ : ℤ))) ((ρ ^ ((k₀ : ℤ) * (k / (k₀ : ℤ)))) b) := by
              rw [hpow_period]
        _ = (ρ ^ (k % (k₀ : ℤ) + (k₀ : ℤ) * (k / (k₀ : ℤ)))) b := by
              rw [← Equiv.Perm.mul_apply, ← zpow_add]
        _ = (ρ ^ k) b := by rw [add_comm, ← hdiv]
        _ = a := hk
    cases hj : j with
    | zero =>
      rw [hj] at hj_eq
      exact hab (by simpa using hj_eq.symm)
    | succ j' =>
      rw [hj] at hj_eq hj_lt
      have h1 := hρ_orbit (j' + 1) (by omega) (by omega)
      exact hne_a_lt (j' + 1) (Nat.succ_pos j') hj_lt (h1.symm.trans hj_eq)
  · have h := (hmerge ρ hρ).1
    rw [hback] at h
    omega

end PermSurgery

/-! ## 2. Rotation Systems, `OrientableGenusAtMost`, `IsPlanar`, and Euler's Edge Bound -/

/-- A cyclic order of the oriented edges (darts) leaving every vertex of `G`. -/
structure RotationSystem {V : Type*} (G : SimpleGraph V) where
  rotation : Equiv.Perm G.Dart
  stays_at_vertex : ∀ d, (rotation d).fst = d.fst
  one_vertex_cycle : ∀ d e, d.fst = e.fst → rotation.SameCycle d e

/-- Reversing the direction of an oriented edge is a permutation. -/
def reverseDart {V : Type*} (G : SimpleGraph V) : Equiv.Perm G.Dart where
  toFun := SimpleGraph.Dart.symm
  invFun := SimpleGraph.Dart.symm
  left_inv := SimpleGraph.Dart.symm_involutive
  right_inv := SimpleGraph.Dart.symm_involutive

/-- One step along a face boundary: reverse the current dart, then move backward in the
cyclic order around the new vertex. -/
def RotationSystem.nextAroundFace {V : Type*} {G : SimpleGraph V}
    (R : RotationSystem G) : Equiv.Perm G.Dart :=
  (reverseDart G).trans R.rotation.symm

/-- A face boundary is one cycle of `nextAroundFace`. -/
abbrev RotationSystem.Face {V : Type*} {G : SimpleGraph V}
    (R : RotationSystem G) :=
  Quotient (Equiv.Perm.SameCycle.setoid R.nextAroundFace)

/-- Number of faces obtained by capping face-boundary cycles plus one disc per isolated vertex. -/
noncomputable def RotationSystem.numberOfFaces {V : Type*} {G : SimpleGraph V}
    (R : RotationSystem G) : ℕ :=
  Nat.card R.Face + Nat.card {v : V // G.IsIsolated v}

/-- `G` has orientable genus at most `g` if it admits a rotation system whose capped
orientable surface has genus `h ≤ g` by Euler's formula. -/
def OrientableGenusAtMost {V : Type*} [Fintype V] (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∃ R : RotationSystem G, ∃ h ≤ g,
    (Fintype.card V : ℤ) - Nat.card G.edgeSet + R.numberOfFaces =
      2 * Nat.card G.ConnectedComponent - 2 * h

/-- A finite simple graph is planar if it has orientable genus at most `0`. -/
def IsPlanar {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  OrientableGenusAtMost G 0

theorem RotationSystem.stays_at_vertex_symm {V : Type*} {G : SimpleGraph V}
    (R : RotationSystem G) (d : G.Dart) :
    (R.rotation.symm d).fst = d.fst := by
  have h := R.stays_at_vertex (R.rotation.symm d)
  simpa using h.symm

theorem RotationSystem.nextAroundFace_ne_self {V : Type*} {G : SimpleGraph V}
    (R : RotationSystem G) (d : G.Dart) :
    R.nextAroundFace d ≠ d := by
  intro h
  have hfst : (R.nextAroundFace d).fst = d.snd := by
    change (R.rotation.symm d.symm).fst = d.snd
    rw [R.stays_at_vertex_symm]
    rfl
  rw [h] at hfst
  exact G.ne_of_adj d.adj hfst

/-- In a simple graph, a dart `d` satisfies `nextAroundFace² d = d` iff `d` belongs to an
isolated `K_2` component (`d.fst` and `d.snd` have degree `1`). -/
theorem RotationSystem.nextAroundFace_sq_eq_iff {V : Type*} {G : SimpleGraph V}
    (R : RotationSystem G) (d : G.Dart) :
    R.nextAroundFace (R.nextAroundFace d) = d ↔
      R.rotation d = d ∧ R.rotation d.symm = d.symm := by
  constructor
  · intro h
    set e := R.nextAroundFace d
    have he_fst : e.fst = d.snd := by
      change (R.rotation.symm d.symm).fst = d.snd
      rw [R.stays_at_vertex_symm]; rfl
    have he_snd : e.snd = d.fst := by
      have h1 : (R.nextAroundFace e).fst = e.snd := by
        change (R.rotation.symm e.symm).fst = e.snd
        rw [R.stays_at_vertex_symm]; rfl
      rw [h] at h1
      exact h1.symm
    have he_eq : e = d.symm := by
      ext
      · exact he_fst
      · exact he_snd
    have hsymm_fix : R.rotation.symm d.symm = d.symm := he_eq
    have hd_fix : R.rotation.symm d = d := by
      have h2 : R.nextAroundFace d.symm = d := by rw [← he_eq]; exact h
      simpa [RotationSystem.nextAroundFace, reverseDart] using h2
    exact ⟨by simpa using (congrArg R.rotation hd_fix).symm,
      by simpa using (congrArg R.rotation hsymm_fix).symm⟩
  · rintro ⟨h1, h2⟩
    have h1' : R.rotation.symm d = d := by simpa using (congrArg R.rotation.symm h1).symm
    have h2' : R.rotation.symm d.symm = d.symm := by simpa using (congrArg R.rotation.symm h2).symm
    simp [RotationSystem.nextAroundFace, reverseDart, h1', h2']

/-- **Euler's Edge-Density Bound for Bounded Orientable Genus** (valid for ALL finite simple
graphs, including disconnected graphs):
`OrientableGenusAtMost G g → Nat.card G.edgeSet ≤ 3 * Fintype.card V + 6 * g`. -/
theorem orientableGenusAtMost_edgeSet_card_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} {g : ℕ} (hG : OrientableGenusAtMost G g) :
    Nat.card G.edgeSet ≤ 3 * Fintype.card V + 6 * g := by
  classical
  obtain ⟨R, h, hhg, heuler⟩ := hG
  haveI : Fintype G.Dart := Fintype.ofFinite G.Dart
  haveI : Fintype R.Face := Fintype.ofFinite R.Face
  haveI : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  haveI : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  -- Cardinality of the fiber of each face `f : R.Face`.
  let faceDarts : R.Face → Finset G.Dart := fun f =>
    Finset.univ.filter (fun d : G.Dart => Quotient.mk _ d = f)
  have hface_pos : ∀ f : R.Face, 2 ≤ (faceDarts f).card := by
    intro f
    refine Quotient.inductionOn f fun d => ?_
    have hd_mem : d ∈ faceDarts (Quotient.mk _ d) := by simp [faceDarts]
    have hnext_mem : R.nextAroundFace d ∈ faceDarts (Quotient.mk _ d) := by
      simp only [faceDarts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Quotient.sound ⟨-1, by simp⟩
    have hpair : ({d, R.nextAroundFace d} : Finset G.Dart) ⊆ faceDarts (Quotient.mk _ d) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hd_mem
      · exact hnext_mem
    have hcard2 : ({d, R.nextAroundFace d} : Finset G.Dart).card = 2 :=
      Finset.card_pair (R.nextAroundFace_ne_self d).symm
    exact hcard2 ▸ Finset.card_le_card hpair
  have hsum_faces : ∑ f : R.Face, (faceDarts f).card = Fintype.card G.Dart := by
    have hdisj : (Finset.univ : Finset R.Face).biUnion faceDarts = Finset.univ := by
      ext d
      simp [faceDarts]
    rw [← Finset.card_univ, ← hdisj, Finset.card_biUnion]
    intro f₁ _ f₂ _ hne
    change Disjoint (faceDarts f₁) (faceDarts f₂)
    rw [Finset.disjoint_left]
    intro d h1 h2
    simp only [faceDarts, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)
  have hdart_eq_two_edges : Fintype.card G.Dart = 2 * Nat.card G.edgeSet := by
    have h1 := G.sum_degrees_eq_twice_card_edges
    have hdart_deg : Fintype.card G.Dart = ∑ v : V, G.degree v := by
      let e : G.Dart ≃ Σ v : V, {u : V // G.Adj v u} :=
        { toFun := fun d => ⟨d.fst, ⟨d.snd, d.adj⟩⟩
          invFun := fun ⟨v, ⟨u, h⟩⟩ => ⟨(v, u), h⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e, Fintype.card_sigma]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.toFinset_card]
      rfl
    rw [hdart_deg, h1]
    congr 1
    rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset]
    convert Set.toFinset_card G.edgeSet
  -- Partition `R.Face` into length-2 faces `F2` and length-`≥ 3` faces `F3`.
  let F2 : Finset R.Face := Finset.univ.filter (fun f => (faceDarts f).card = 2)
  let F3 : Finset R.Face := Finset.univ.filter (fun f => 3 ≤ (faceDarts f).card)
  have hF23_card : F2.card + F3.card = Nat.card R.Face := by
    have hdisj : Disjoint F2 F3 := by
      rw [Finset.disjoint_left]
      intro f h1 h2
      simp only [F2, F3, Finset.mem_filter] at h1 h2
      omega
    have hunion : F2 ∪ F3 = Finset.univ := by
      ext f
      simp only [F2, F3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      have := hface_pos f
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Nat.card_eq_fintype_card]
  have hdart_lb : 2 * F2.card + 3 * F3.card ≤ 2 * Nat.card G.edgeSet := by
    rw [← hdart_eq_two_edges, ← hsum_faces]
    have hdisj : Disjoint F2 F3 := by
      rw [Finset.disjoint_left]
      intro f h1 h2
      simp only [F2, F3, Finset.mem_filter] at h1 h2
      omega
    have hunion : F2 ∪ F3 = Finset.univ := by
      ext f
      simp only [F2, F3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      have := hface_pos f
      omega
    rw [← hunion, Finset.sum_union hdisj]
    have h2 : 2 * F2.card ≤ ∑ f ∈ F2, (faceDarts f).card := by
      have : ∑ f ∈ F2, (faceDarts f).card = ∑ _f ∈ F2, 2 :=
        Finset.sum_congr rfl (fun f hf => (Finset.mem_filter.mp hf).2)
      rw [this, Finset.sum_const, smul_eq_mul, mul_comm]
    have h3 : 3 * F3.card ≤ ∑ f ∈ F3, (faceDarts f).card := by
      calc
        3 * F3.card = ∑ _f ∈ F3, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ f ∈ F3, (faceDarts f).card :=
              Finset.sum_le_sum (fun f hf => (Finset.mem_filter.mp hf).2)
    omega
  -- Every length-2 face corresponds to an isolated `K_2` component, giving an injection
  -- `{v // G.IsIsolated v} ⊕ F2 ↪ G.ConnectedComponent`.
  have hF2_rep : ∀ f : F2, ∃ d : G.Dart, Quotient.mk _ d = f.1 ∧
      R.rotation d = d ∧ R.rotation d.symm = d.symm := by
    intro ⟨f, hf⟩
    have hcard2 : (faceDarts f).card = 2 := (Finset.mem_filter.mp hf).2
    have hne : (faceDarts f).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨d, hd⟩ := hne
    have hq : Quotient.mk _ d = f := (Finset.mem_filter.mp hd).2
    have hpair_sub : ({d, R.nextAroundFace d} : Finset G.Dart) ⊆ faceDarts f := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hd
      · simp only [faceDarts, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hq]; exact Quotient.sound ⟨-1, by simp⟩
    have hpair_eq : ({d, R.nextAroundFace d} : Finset G.Dart) = faceDarts f :=
      Finset.eq_of_subset_of_card_le hpair_sub (by
        rw [hcard2, Finset.card_pair (R.nextAroundFace_ne_self d).symm])
    have h2mem : R.nextAroundFace (R.nextAroundFace d) ∈ faceDarts f := by
      simp only [faceDarts, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hq]; exact Quotient.sound ⟨-2, by simp [zpow_neg, zpow_two]⟩
    rw [← hpair_eq, Finset.mem_insert, Finset.mem_singleton] at h2mem
    have hsq : R.nextAroundFace (R.nextAroundFace d) = d := by
      rcases h2mem with h | h
      · exact h
      · exact absurd (R.nextAroundFace.injective h) (R.nextAroundFace_ne_self d)
    exact ⟨d, hq, (R.nextAroundFace_sq_eq_iff d).mp hsq⟩
  let repD : F2 → G.Dart := fun f => Classical.choose (hF2_rep f)
  have hrepD : ∀ f : F2, Quotient.mk _ (repD f) = f.1 ∧
      R.rotation (repD f) = repD f ∧ R.rotation (repD f).symm = (repD f).symm :=
    fun f => Classical.choose_spec (hF2_rep f)
  have hunique_dart : ∀ (d d' : G.Dart), R.rotation d = d → d'.fst = d.fst → d' = d := by
    intro d d' hfix hfst
    obtain ⟨k, hk⟩ := R.one_vertex_cycle d d' hfst.symm
    have hpow : (R.rotation ^ k) d = d :=
      Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix k
    exact hk.symm.trans hpow
  have hK2_adj : ∀ (f : F2) (u w : V), (u = (repD f).fst ∨ u = (repD f).snd) → G.Adj u w →
      w = (repD f).fst ∨ w = (repD f).snd := by
    intro f u w hu hadj
    let d' : G.Dart := ⟨(u, w), hadj⟩
    rcases hu with rfl | rfl
    · have heq := hunique_dart (repD f) d' (hrepD f).2.1 rfl
      exact Or.inr (congrArg (fun x : G.Dart => x.snd) heq)
    · have heq := hunique_dart (repD f).symm d' (hrepD f).2.2 rfl
      exact Or.inl (congrArg (fun x : G.Dart => x.snd) heq)
  have hK2_walk : ∀ (f : F2) {u w : V} (p : G.Walk u w),
      (u = (repD f).fst ∨ u = (repD f).snd) → w = (repD f).fst ∨ w = (repD f).snd := by
    intro f u w p
    induction p with
    | nil => exact id
    | @cons u v z huv _ ih =>
      intro hu
      exact ih (hK2_adj f u v hu huv)
  have hiso_reach : ∀ {u w : V}, G.IsIsolated u → G.Reachable u w → u = w := by
    intro u w hu ⟨p⟩
    cases p with
    | nil => rfl
    | cons huv _ => exact absurd huv (hu _)
  have hcomp_lb : Nat.card {v : V // G.IsIsolated v} + F2.card ≤ Nat.card G.ConnectedComponent := by
    let emb : {v : V // G.IsIsolated v} ⊕ F2 → G.ConnectedComponent :=
      Sum.elim (fun v => G.connectedComponentMk v.1) (fun f => G.connectedComponentMk (repD f).fst)
    have hemb_inj : Function.Injective emb := by
      intro x y hxy
      cases x with
      | inl v₁ =>
        cases y with
        | inl v₂ =>
          exact congrArg Sum.inl (Subtype.ext (hiso_reach v₁.2 (SimpleGraph.ConnectedComponent.exact hxy)))
        | inr f₂ =>
          exfalso
          have heq := hiso_reach v₁.2 (SimpleGraph.ConnectedComponent.exact hxy)
          exact v₁.2 (repD f₂).snd (by rw [heq]; exact (repD f₂).adj)
      | inr f₁ =>
        cases y with
        | inl v₂ =>
          exfalso
          have heq := hiso_reach v₂.2 (SimpleGraph.ConnectedComponent.exact hxy).symm
          exact v₂.2 (repD f₁).snd (by rw [heq]; exact (repD f₁).adj)
        | inr f₂ =>
          have hreach : G.Reachable (repD f₁).fst (repD f₂).fst :=
            SimpleGraph.ConnectedComponent.exact hxy
          rcases hreach with ⟨p⟩
          have hmem := hK2_walk f₁ p (Or.inl rfl)
          have hdart_eq : repD f₂ = repD f₁ ∨ repD f₂ = (repD f₁).symm := by
            rcases hmem with h1 | h2
            · exact Or.inl (hunique_dart (repD f₁) (repD f₂) (hrepD f₁).2.1 h1)
            · exact Or.inr (hunique_dart (repD f₁).symm (repD f₂) (hrepD f₁).2.2 h2)
          have hface_eq : f₂.1 = f₁.1 := by
            rw [← (hrepD f₂).1, ← (hrepD f₁).1]
            rcases hdart_eq with h1 | h2
            · rw [h1]
            · rw [h2]
              have hnext : R.nextAroundFace (repD f₁) = (repD f₁).symm := by
                change R.rotation.symm (repD f₁).symm = (repD f₁).symm
                have hfix := (hrepD f₁).2.2
                simpa using (congrArg R.rotation.symm hfix).symm
              rw [← hnext]
              exact Quotient.sound ⟨-1, by simp⟩
          exact congrArg Sum.inr (Subtype.ext hface_eq.symm)
    have hcard := Nat.card_le_card_of_injective emb hemb_inj
    rw [Nat.card_sum, Nat.card_eq_fintype_card (α := F2), Fintype.card_coe] at hcard
    exact hcard
  -- Combine `heuler`, `hF23_card`, `hdart_lb`, and `hcomp_lb` in `ℤ`.
  unfold RotationSystem.numberOfFaces at heuler
  omega

/-- **Euler's Degree-Sum Bound for Bounded Orientable Genus** (unconditional, for any
`SimpleGraph (Fin n)` of orientable genus at most `g`):
`∑_v deg_Γ(v) ≤ 6 n + 12 g`. -/
theorem orientableGenusAtMost_sum_deg_le {n : ℕ} {Γ : SimpleGraph (Fin n)} {g : ℕ}
    (hΓ : OrientableGenusAtMost Γ g) :
    ∑ v : Fin n, (deg Γ v : ℝ) ≤ 6 * (n : ℝ) + 12 * (g : ℝ) := by
  classical
  have hedge := orientableGenusAtMost_edgeSet_card_le hΓ
  have hsum_eq : ∑ v : Fin n, deg Γ v = 2 * Nat.card Γ.edgeSet := by
    have h1 := Γ.sum_degrees_eq_twice_card_edges
    have hdeg_eq : ∀ v : Fin n, deg Γ v = Γ.degree v := fun v => by
      unfold deg SimpleGraph.degree SimpleGraph.neighborFinset SimpleGraph.neighborSet
      congr 1
      ext u
      simp
    simp only [hdeg_eq]
    rw [h1, Nat.card_eq_fintype_card, SimpleGraph.edgeFinset, Set.toFinset_card]
  have hnat : ∑ v : Fin n, deg Γ v ≤ 6 * n + 12 * g := by
    rw [hsum_eq]
    simpa [Fintype.card_fin] using (by omega : 2 * Nat.card Γ.edgeSet ≤ 6 * Fintype.card (Fin n) + 12 * g)
  have hcast : ((∑ v : Fin n, deg Γ v : ℕ) : ℝ) ≤ ((6 * n + 12 * g : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hcast
  exact hcast

/-- Unconditional Euler degree-sum bound for planar graphs: `∑_v deg_Γ(v) ≤ 6 n`. -/
theorem isPlanar_sum_deg_le {n : ℕ} {Γ : SimpleGraph (Fin n)} (hΓ : IsPlanar Γ) :
    ∑ v : Fin n, (deg Γ v : ℝ) ≤ 6 * (n : ℝ) := by
  simpa using orientableGenusAtMost_sum_deg_le hΓ

/-- **Connected Euler Edge Bound**: for a connected finite simple graph `G` with `3 ≤ |V|`,
`OrientableGenusAtMost G g → Nat.card G.edgeSet ≤ 3 * Fintype.card V - 6 + 6 * g`. -/
theorem orientableGenusAtMost_edgeSet_card_le_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} {g : ℕ} (hconn : G.Connected) (hn3 : 3 ≤ Fintype.card V)
    (hG : OrientableGenusAtMost G g) :
    Nat.card G.edgeSet + 6 ≤ 3 * Fintype.card V + 6 * g := by
  classical
  obtain ⟨R, h, hhg, heuler⟩ := hG
  haveI : Fintype G.Dart := Fintype.ofFinite G.Dart
  haveI : Fintype R.Face := Fintype.ofFinite R.Face
  haveI : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  haveI : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  have hcomp1 : Nat.card G.ConnectedComponent = 1 := by
    haveI : Unique G.ConnectedComponent :=
      { default := G.connectedComponentMk (Classical.choice hconn.nonempty)
        uniq := fun c => c.ind fun v =>
          SimpleGraph.ConnectedComponent.eq.mpr (hconn v (Classical.choice hconn.nonempty)) }
    exact Nat.card_unique
  have hiso0 : Nat.card {v : V // G.IsIsolated v} = 0 := by
    haveI : IsEmpty {v : V // G.IsIsolated v} := ⟨fun ⟨v, hv⟩ => by
      have hex : ∃ w : V, w ≠ v := by
        by_contra hall
        push Not at hall
        have hle1 : Fintype.card V ≤ 1 := by
          rw [Fintype.card_le_one_iff]
          intro a b
          rw [hall a, hall b]
        omega
      obtain ⟨w, hne⟩ := hex
      obtain ⟨p⟩ := hconn v w
      cases p with
      | nil => exact hne rfl
      | cons huv _ => exact hv _ huv⟩
    simp
  -- Every face has cardinality `≥ 3` (since an isolated `K_2` component has only 2 vertices,
  -- impossible when `G` is connected and `3 ≤ |V|`).
  let faceDarts : R.Face → Finset G.Dart := fun f =>
    Finset.univ.filter (fun d : G.Dart => Quotient.mk _ d = f)
  have hface_ge3 : ∀ f : R.Face, 3 ≤ (faceDarts f).card := by
    intro f
    refine Quotient.inductionOn f fun d => ?_
    have hd_mem : d ∈ faceDarts (Quotient.mk _ d) := by simp [faceDarts]
    have hnext_mem : R.nextAroundFace d ∈ faceDarts (Quotient.mk _ d) := by
      simp only [faceDarts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Quotient.sound ⟨-1, by simp⟩
    have h2_mem : R.nextAroundFace (R.nextAroundFace d) ∈ faceDarts (Quotient.mk _ d) := by
      simp only [faceDarts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Quotient.sound ⟨-2, by simp [zpow_neg, zpow_two]⟩
    have hne1 : R.nextAroundFace d ≠ d := R.nextAroundFace_ne_self d
    have hne2 : R.nextAroundFace (R.nextAroundFace d) ≠ R.nextAroundFace d :=
      R.nextAroundFace_ne_self _
    have hne3 : R.nextAroundFace (R.nextAroundFace d) ≠ d := by
      intro hsq
      obtain ⟨hfix1, hfix2⟩ := (R.nextAroundFace_sq_eq_iff d).mp hsq
      have hunique : ∀ (d₀ d' : G.Dart), R.rotation d₀ = d₀ → d'.fst = d₀.fst → d' = d₀ := by
        intro d₀ d' hfix hfst
        obtain ⟨k, hk⟩ := R.one_vertex_cycle d₀ d' hfst.symm
        exact hk.symm.trans (Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix k)
      have hK2_adj : ∀ u w : V, (u = d.fst ∨ u = d.snd) → G.Adj u w →
          w = d.fst ∨ w = d.snd := by
        intro u w hu hadj
        let d' : G.Dart := ⟨(u, w), hadj⟩
        rcases hu with rfl | rfl
        · exact Or.inr (congrArg (fun x : G.Dart => x.snd) (hunique d d' hfix1 rfl))
        · exact Or.inl (congrArg (fun x : G.Dart => x.snd) (hunique d.symm d' hfix2 rfl))
      have hK2_walk : ∀ {u w : V} (p : G.Walk u w),
          (u = d.fst ∨ u = d.snd) → w = d.fst ∨ w = d.snd := by
        intro u w p
        induction p with
        | nil => exact id
        | @cons u v z huv _ ih => intro hu; exact ih (hK2_adj u v hu huv)
      have hall : ∀ w : V, w ∈ ({d.fst, d.snd} : Finset V) := fun w => by
        obtain ⟨p⟩ := hconn d.fst w
        rcases hK2_walk p (Or.inl rfl) with rfl | rfl <;> simp
      have hle2 : Fintype.card V ≤ 2 := by
        calc
          Fintype.card V = (Finset.univ : Finset V).card := (Finset.card_univ).symm
          _ ≤ ({d.fst, d.snd} : Finset V).card := Finset.card_le_card (fun w _ => hall w)
          _ ≤ 2 := Finset.card_le_two
      omega
    have htriple : ({d, R.nextAroundFace d, R.nextAroundFace (R.nextAroundFace d)} :
        Finset G.Dart) ⊆ faceDarts (Quotient.mk _ d) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hd_mem
      · exact hnext_mem
      · exact h2_mem
    have hcard3 : ({d, R.nextAroundFace d, R.nextAroundFace (R.nextAroundFace d)} :
        Finset G.Dart).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hne2.symm]
      simp [hne1.symm, hne3.symm]
    exact hcard3 ▸ Finset.card_le_card htriple
  have hsum_faces : ∑ f : R.Face, (faceDarts f).card = Fintype.card G.Dart := by
    have hdisj : (Finset.univ : Finset R.Face).biUnion faceDarts = Finset.univ := by
      ext d; simp [faceDarts]
    rw [← Finset.card_univ, ← hdisj, Finset.card_biUnion]
    intro f₁ _ f₂ _ hne
    change Disjoint (faceDarts f₁) (faceDarts f₂)
    rw [Finset.disjoint_left]
    intro d h1 h2
    simp only [faceDarts, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)
  have hdart_eq_two_edges : Fintype.card G.Dart = 2 * Nat.card G.edgeSet := by
    have h1 := G.sum_degrees_eq_twice_card_edges
    have hdart_deg : Fintype.card G.Dart = ∑ v : V, G.degree v := by
      let e : G.Dart ≃ Σ v : V, {u : V // G.Adj v u} :=
        { toFun := fun d => ⟨d.fst, ⟨d.snd, d.adj⟩⟩
          invFun := fun ⟨v, ⟨u, h⟩⟩ => ⟨(v, u), h⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e, Fintype.card_sigma]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.toFinset_card]; rfl
    rw [hdart_deg, h1]
    congr 1
    rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset]
    convert Set.toFinset_card G.edgeSet
  have h3F_le : 3 * Nat.card R.Face ≤ 2 * Nat.card G.edgeSet := by
    rw [← hdart_eq_two_edges, ← hsum_faces, Nat.card_eq_fintype_card]
    calc
      3 * Fintype.card R.Face = ∑ _f : R.Face, 3 := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ ≤ ∑ f : R.Face, (faceDarts f).card := Finset.sum_le_sum (fun f _ => hface_ge3 f)
  unfold RotationSystem.numberOfFaces at heuler
  rw [hcomp1, hiso0] at heuler
  omega

/-! ## 3. Minor-Closure of `OrientableGenusAtMost` -/

section MinorClosure

/-- Transport a permutation across an equivalence. -/
def permConj {α β : Type*} (e : α ≃ β) (σ : Equiv.Perm α) : Equiv.Perm β :=
  (e.symm.trans σ).trans e

theorem permConj_symm {α β : Type*} (e : α ≃ β) (σ : Equiv.Perm α) :
    (permConj e σ).symm = permConj e σ.symm := by
  ext x
  simp [permConj]

theorem permConj_sameCycle_iff {α β : Type*} (e : α ≃ β) (σ : Equiv.Perm α) (x y : β) :
    (permConj e σ).SameCycle x y ↔ σ.SameCycle (e.symm x) (e.symm y) := by
  have hpow : ∀ (k : ℤ) (z : β), ((permConj e σ) ^ k) z = e ((σ ^ k) (e.symm z)) := by
    intro k z
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [add_comm, zpow_add, Equiv.Perm.mul_apply, zpow_one, ih,
        zpow_add, Equiv.Perm.mul_apply, zpow_one]
      simp [permConj]
    | pred n ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add, Equiv.Perm.mul_apply, zpow_neg_one, ih,
        zpow_add, Equiv.Perm.mul_apply, zpow_neg_one]
      change (permConj e σ).symm (e ((σ ^ (-(n : ℤ))) (e.symm z))) = _
      rw [permConj_symm]
      simp [permConj]
  constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, ?_⟩
  · rw [hpow] at hk
    exact (Equiv.symm_apply_eq e).mpr hk.symm |>.symm
  · rw [hpow, hk, Equiv.apply_symm_apply]

theorem permCycleCount_conj {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (σ : Equiv.Perm α) :
    permCycleCount (permConj e σ) = permCycleCount σ := by
  unfold permCycleCount
  let q : Quotient (Equiv.Perm.SameCycle.setoid (permConj e σ)) ≃
      Quotient (Equiv.Perm.SameCycle.setoid σ) :=
    { toFun := Quotient.lift (fun x => Quotient.mk _ (e.symm x))
        (fun x y hxy => Quotient.sound ((permConj_sameCycle_iff e σ x y).mp hxy))
      invFun := Quotient.lift (fun a => Quotient.mk _ (e a))
        (fun a b hab => by
          have hab' : σ.SameCycle a b := hab
          exact Quotient.sound ((permConj_sameCycle_iff e σ (e a) (e b)).mpr (by simpa using hab')))
      left_inv := fun c => Quotient.inductionOn c fun x => by simp
      right_inv := fun c => Quotient.inductionOn c fun a => by simp }
  exact Nat.card_congr q

/-- Equivalence between `{x : {y // y ≠ a} // x ≠ ⟨b, hab.symm⟩}` and `{x // x ≠ a ∧ x ≠ b}`. -/
def subtypeRemoveTwoEquiv {α : Type*} {a b : α} (hab : a ≠ b) :
    {x : {y : α // y ≠ a} // x ≠ ⟨b, hab.symm⟩} ≃ {x : α // x ≠ a ∧ x ≠ b} where
  toFun x := ⟨x.1.1, x.1.2, fun h => x.2 (Subtype.ext h)⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, fun h => x.2.2 (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Remove two distinct elements `a ≠ b` from a permutation `σ`. -/
def permRemoveTwo {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) {a b : α} (hab : a ≠ b) :
    Equiv.Perm {x : α // x ≠ a ∧ x ≠ b} :=
  permConj (subtypeRemoveTwoEquiv hab) (permRemoveOne (permRemoveOne σ a) ⟨b, hab.symm⟩)

theorem permRemoveTwo_symm {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) {a b : α} (hab : a ≠ b) :
    (permRemoveTwo σ hab).symm = permRemoveTwo σ.symm hab := by
  unfold permRemoveTwo
  rw [permConj_symm, permRemoveOne_symm, permRemoveOne_symm]

theorem permRemoveTwo_sameCycle_iff {α : Type*} [DecidableEq α] (σ : Equiv.Perm α)
    {a b : α} (hab : a ≠ b) (x y : {x : α // x ≠ a ∧ x ≠ b}) :
    (permRemoveTwo σ hab).SameCycle x y ↔ σ.SameCycle x.1 y.1 := by
  unfold permRemoveTwo
  rw [permConj_sameCycle_iff, permRemoveOne_sameCycle_iff, permRemoveOne_sameCycle_iff]
  rfl

theorem permRemoveTwo_apply_val {α : Type*} [DecidableEq α] (σ : Equiv.Perm α)
    {a b : α} (hab : a ≠ b) (x : {x : α // x ≠ a ∧ x ≠ b}) :
    (permRemoveTwo σ hab x).1 =
      if σ x.1 = a then (if σ a = b then σ b else σ a)
      else if σ x.1 = b then (if σ b = a then σ a else σ b)
      else σ x.1 := by
  unfold permRemoveTwo permConj subtypeRemoveTwoEquiv
  dsimp only [Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  change ((permRemoveOne (permRemoveOne σ a) ⟨b, hab.symm⟩)
    ⟨⟨x.1, x.2.1⟩, fun h => x.2.2 (congrArg Subtype.val h)⟩).1.1 = _
  rw [permRemoveOne_apply_val]
  by_cases hxa : σ x.1 = a
  · rw [if_pos hxa]
    have h1 : (permRemoveOne σ a ⟨x.1, x.2.1⟩).1 = σ a := by
      rw [permRemoveOne_apply_val, if_pos hxa]
    by_cases hab' : σ a = b
    · rw [if_pos hab']
      have hcond : permRemoveOne σ a ⟨x.1, x.2.1⟩ = ⟨b, hab.symm⟩ := Subtype.ext (h1.trans hab')
      rw [if_pos hcond, permRemoveOne_apply_val]
      have hba : σ b ≠ a := fun hba => x.2.2 (σ.injective (hxa.trans hba.symm))
      rw [if_neg hba]
    · rw [if_neg hab']
      have hcond : permRemoveOne σ a ⟨x.1, x.2.1⟩ ≠ ⟨b, hab.symm⟩ :=
        fun h => hab' (h1.symm.trans (congrArg Subtype.val h))
      rw [if_neg hcond, h1]
  · rw [if_neg hxa]
    have h1 : (permRemoveOne σ a ⟨x.1, x.2.1⟩).1 = σ x.1 := by
      rw [permRemoveOne_apply_val, if_neg hxa]
    by_cases hxb : σ x.1 = b
    · rw [if_pos hxb]
      have hcond : permRemoveOne σ a ⟨x.1, x.2.1⟩ = ⟨b, hab.symm⟩ := Subtype.ext (h1.trans hxb)
      rw [if_pos hcond, permRemoveOne_apply_val]
    · rw [if_neg hxb]
      have hcond : permRemoveOne σ a ⟨x.1, x.2.1⟩ ≠ ⟨b, hab.symm⟩ :=
        fun h => hxb (h1.symm.trans (congrArg Subtype.val h))
      rw [if_neg hcond, h1]

theorem permCycleCount_removeTwo_of_not_twoCycle {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) {a b : α} (hab : a ≠ b) (hnot2 : ¬ (σ a = b ∧ σ b = a)) :
    permCycleCount (permRemoveTwo σ hab) +
      (if σ a = a then 1 else 0) + (if σ b = b then 1 else 0) = permCycleCount σ := by
  unfold permRemoveTwo
  rw [permCycleCount_conj]
  have h1 := permCycleCount_removeOne (permRemoveOne σ a) ⟨b, hab.symm⟩
  have h2 := permCycleCount_removeOne σ a
  have hbfix : (permRemoveOne σ a ⟨b, hab.symm⟩ = ⟨b, hab.symm⟩) ↔ σ b = b := by
    rw [Subtype.ext_iff, permRemoveOne_apply_val]
    by_cases hba : σ b = a
    · rw [if_pos hba]
      constructor
      · intro h; exact absurd ⟨h, hba⟩ hnot2
      · intro h; exact absurd (hba.symm.trans h) hab
    · rw [if_neg hba]
  have hite : (if permRemoveOne σ a ⟨b, hab.symm⟩ = ⟨b, hab.symm⟩ then 1 else 0) =
      (if σ b = b then 1 else 0) := by
    by_cases h : σ b = b
    · rw [if_pos (hbfix.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hbfix.mp h')), if_neg h]
  rw [hite] at h1
  omega

theorem permCycleCount_removeTwo_of_twoCycle {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) {a b : α} (hab : a ≠ b) (h2 : σ a = b ∧ σ b = a) :
    permCycleCount (permRemoveTwo σ hab) + 1 = permCycleCount σ := by
  unfold permRemoveTwo
  rw [permCycleCount_conj]
  have hc1 := permCycleCount_removeOne (permRemoveOne σ a) ⟨b, hab.symm⟩
  have hc2 := permCycleCount_removeOne σ a
  have hfix_b : permRemoveOne σ a ⟨b, hab.symm⟩ = ⟨b, hab.symm⟩ := by
    apply Subtype.ext
    rw [permRemoveOne_apply_val, if_pos h2.2, h2.1]
  have hne_a : σ a ≠ a := by rw [h2.1]; exact hab.symm
  rw [if_pos hfix_b] at hc1
  rw [if_neg hne_a, add_zero] at hc2
  omega

/-- Deleting a single edge `s(u, v)` from a rotation system `R`: constructs a rotation system
on `G' := G.deleteEdges {s(u, v)}` whose Euler characteristic satisfies
`(V - E' + F' - 2 C') = (V - E + F - 2 C) + δ` with `δ ∈ {0, 2}`. -/
private theorem deleteEdge_rotationSystem_step {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (R : RotationSystem G) {u v : V} (huv : G.Adj u v) :
    ∃ R' : RotationSystem (G.deleteEdges {s(u, v)}),
      let G' := G.deleteEdges {s(u, v)}
      Nat.card G'.edgeSet + 1 = Nat.card G.edgeSet ∧
      ((Fintype.card V : ℤ) - Nat.card G'.edgeSet + R'.numberOfFaces -
          2 * Nat.card G'.ConnectedComponent =
        (Fintype.card V : ℤ) - Nat.card G.edgeSet + R.numberOfFaces -
          2 * Nat.card G.ConnectedComponent ∨
       (Fintype.card V : ℤ) - Nat.card G'.edgeSet + R'.numberOfFaces -
          2 * Nat.card G'.ConnectedComponent =
        (Fintype.card V : ℤ) - Nat.card G.edgeSet + R.numberOfFaces -
          2 * Nat.card G.ConnectedComponent + 2) := by
  classical
  set G' := G.deleteEdges {s(u, v)}
  haveI : Fintype G.Dart := Fintype.ofFinite G.Dart
  haveI : Fintype G'.Dart := Fintype.ofFinite G'.Dart
  let a : G.Dart := ⟨(u, v), huv⟩
  let b : G.Dart := a.symm
  have hab : a ≠ b := fun h => G.ne_of_adj huv (congrArg (fun d : G.Dart => d.fst) h)
  -- Equivalence `G'.Dart ≃ {d : G.Dart // d ≠ a ∧ d ≠ b}`.
  let dartEquiv : {d : G.Dart // d ≠ a ∧ d ≠ b} ≃ G'.Dart :=
    { toFun := fun ⟨d, hda, hdb⟩ =>
        ⟨d.toProd, by
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨d.adj, ?_⟩
          simp only [Set.mem_singleton_iff, Sym2.eq_iff]
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact hda (SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2))
          · exact hdb (SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2))⟩
      invFun := fun d =>
        ⟨⟨d.toProd, (SimpleGraph.deleteEdges_adj.mp d.adj).1⟩,
          fun h => (SimpleGraph.deleteEdges_adj.mp d.adj).2 (by
            have hp : d.toProd = (u, v) := congrArg SimpleGraph.Dart.toProd h
            simp only [Set.mem_singleton_iff]
            rw [show d.fst = u from congrArg Prod.fst hp, show d.snd = v from congrArg Prod.snd hp]),
          fun h => (SimpleGraph.deleteEdges_adj.mp d.adj).2 (by
            have hp : d.toProd = (v, u) := congrArg SimpleGraph.Dart.toProd h
            simp only [Set.mem_singleton_iff]
            rw [show d.fst = v from congrArg Prod.fst hp, show d.snd = u from congrArg Prod.snd hp,
              Sym2.eq_swap])⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun _ => rfl }
  -- Define `R' : RotationSystem G'` by `permConj dartEquiv (permRemoveTwo R.rotation hab)`.
  have hde_fst : ∀ y : {d : G.Dart // d ≠ a ∧ d ≠ b}, (dartEquiv y).fst = y.1.fst :=
    fun ⟨_, _, _⟩ => rfl
  have hde_prod : ∀ y : {d : G.Dart // d ≠ a ∧ d ≠ b}, (dartEquiv y).toProd = y.1.toProd :=
    fun ⟨_, _, _⟩ => rfl
  have hrot_fst : ∀ x : {d : G.Dart // d ≠ a ∧ d ≠ b},
      (permRemoveTwo R.rotation hab x).1.fst = x.1.fst := by
    intro x
    rw [permRemoveTwo_apply_val]
    by_cases h1 : R.rotation x.1 = a
    · rw [if_pos h1]
      have hne_ab : R.rotation a ≠ b := fun h => by
        have := (R.stays_at_vertex a).symm.trans (congrArg (fun d : G.Dart => d.fst) h)
        exact G.ne_of_adj huv this
      rw [if_neg hne_ab, R.stays_at_vertex a]
      exact (congrArg (fun d : G.Dart => d.fst) h1.symm).trans (R.stays_at_vertex x.1)
    · rw [if_neg h1]
      by_cases h2 : R.rotation x.1 = b
      · rw [if_pos h2]
        have hne_ba : R.rotation b ≠ a := fun h => by
          have := (R.stays_at_vertex b).symm.trans (congrArg (fun d : G.Dart => d.fst) h)
          exact G.ne_of_adj huv this.symm
        rw [if_neg hne_ba, R.stays_at_vertex b]
        exact (congrArg (fun d : G.Dart => d.fst) h2.symm).trans (R.stays_at_vertex x.1)
      · rw [if_neg h2, R.stays_at_vertex x.1]
  let R' : RotationSystem G' :=
    { rotation := permConj dartEquiv (permRemoveTwo R.rotation hab)
      stays_at_vertex := fun d => by
        change (dartEquiv (permRemoveTwo R.rotation hab (dartEquiv.symm d))).fst = d.fst
        rw [hde_fst]
        exact hrot_fst (dartEquiv.symm d)
      one_vertex_cycle := fun d e hde => by
        rw [permConj_sameCycle_iff, permRemoveTwo_sameCycle_iff]
        exact R.one_vertex_cycle (dartEquiv.symm d).1 (dartEquiv.symm e).1 hde }
  -- Show `R'.nextAroundFace = permConj dartEquiv (permRemoveTwo ((swap a b).trans R.nextAroundFace) hab)`.
  set ρ : Equiv.Perm G.Dart := (Equiv.swap a b).trans R.nextAroundFace
  have hρ_a : ρ a = R.rotation.symm a := by
    change R.rotation.symm (Equiv.swap a b a).symm = R.rotation.symm a
    simp [b]
  have hρ_b : ρ b = R.rotation.symm b := by
    change R.rotation.symm (Equiv.swap a b b).symm = R.rotation.symm b
    simp [b]
  have hρ_other : ∀ d : G.Dart, d ≠ a → d ≠ b → ρ d = R.rotation.symm d.symm := fun d hda hdb => by
    change R.rotation.symm (Equiv.swap a b d).symm = R.rotation.symm d.symm
    rw [Equiv.swap_apply_of_ne_of_ne hda hdb]
  have hnext_eq : R'.nextAroundFace = permConj dartEquiv (permRemoveTwo ρ hab) := by
    refine Equiv.ext fun d => SimpleGraph.Dart.ext _ _ ?_
    change (dartEquiv ((permRemoveTwo R.rotation hab).symm (dartEquiv.symm d.symm))).toProd =
      (dartEquiv (permRemoveTwo ρ hab (dartEquiv.symm d))).toProd
    rw [hde_prod, hde_prod, permRemoveTwo_symm]
    set x := (dartEquiv.symm d).1
    have hxa : x ≠ a := (dartEquiv.symm d).2.1
    have hxb : x ≠ b := (dartEquiv.symm d).2.2
    have hsymm_val : (dartEquiv.symm d.symm).1 = x.symm := rfl
    have hxs_a : x.symm ≠ a := fun h => hxb (by rw [← SimpleGraph.Dart.symm_involutive x, h])
    have hxs_b : x.symm ≠ b := fun h => hxa (by rw [← SimpleGraph.Dart.symm_involutive x, h]; rfl)
    have hL : (permRemoveTwo R.rotation.symm hab (dartEquiv.symm d.symm)).1 =
        (permRemoveTwo ρ hab (dartEquiv.symm d)).1 := by
      rw [permRemoveTwo_apply_val, permRemoveTwo_apply_val, hsymm_val, hρ_other x hxa hxb]
      have hne_ab : R.rotation.symm a ≠ b := fun h => by
        have := (R.stays_at_vertex_symm a).symm.trans (congrArg (fun z : G.Dart => z.fst) h)
        exact G.ne_of_adj huv this
      have hne_ba : R.rotation.symm b ≠ a := fun h => by
        have := (R.stays_at_vertex_symm b).symm.trans (congrArg (fun z : G.Dart => z.fst) h)
        exact G.ne_of_adj huv this.symm
      rw [hρ_a, hρ_b, if_neg hne_ab, if_neg hne_ba]
    exact congrArg SimpleGraph.Dart.toProd hL
  -- Note `ρ` cannot have `(a b)` as a 2-cycle because `ρ a = R.rotation.symm a` has `.fst = u ≠ v = b.fst`.
  have hnot2 : ¬ (ρ a = b ∧ ρ b = a) := fun ⟨h, _⟩ => by
    rw [hρ_a] at h
    have := (R.stays_at_vertex_symm a).symm.trans (congrArg (fun z : G.Dart => z.fst) h)
    exact G.ne_of_adj huv this
  have hface_count : Nat.card R'.Face + (if ρ a = a then 1 else 0) + (if ρ b = b then 1 else 0) =
      permCycleCount ρ := by
    have hc : Nat.card R'.Face = permCycleCount R'.nextAroundFace := rfl
    rw [hc, hnext_eq, permCycleCount_conj]
    exact permCycleCount_removeTwo_of_not_twoCycle ρ hab hnot2
  -- Relating `{w // G'.IsIsolated w}` to `{w // G.IsIsolated w}` plus `u` (iff `ρ a = a`) and
  -- `v` (iff `ρ b = b`)!
  have hiso_u : G'.IsIsolated u ↔ ρ a = a := by
    rw [hρ_a]
    constructor
    · intro hiso
      have hfix : R.rotation.symm a = a := by
        by_contra hne
        have hfst : (R.rotation.symm a).fst = u := R.stays_at_vertex_symm a
        have hadj : G.Adj u (R.rotation.symm a).snd := by
          rw [← hfst]; exact (R.rotation.symm a).adj
        have hne_v : (R.rotation.symm a).snd ≠ v := fun hv =>
          hne (SimpleGraph.Dart.ext _ _ (Prod.ext hfst hv))
        have hadj' : G'.Adj u (R.rotation.symm a).snd := by
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨hadj, ?_⟩
          simp only [Set.mem_singleton_iff, Sym2.eq_iff]
          rintro (⟨_, h2⟩ | ⟨h1, _⟩)
          · exact hne_v h2
          · exact G.ne_of_adj huv h1
        exact hiso _ hadj'
      exact hfix
    · intro hfix w hadj'
      rw [SimpleGraph.deleteEdges_adj] at hadj'
      have hfix' : R.rotation a = a := by simpa using (congrArg R.rotation hfix).symm
      let d' : G.Dart := ⟨(u, w), hadj'.1⟩
      obtain ⟨k, hk⟩ := R.one_vertex_cycle a d' rfl
      have hd' : d' = a := hk.symm.trans (Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix' k)
      have hw : w = v := congrArg (fun z : G.Dart => z.snd) hd'
      exact hadj'.2 (by simp [hw])
  have hiso_v : G'.IsIsolated v ↔ ρ b = b := by
    rw [hρ_b]
    constructor
    · intro hiso
      by_contra hne
      have hfst : (R.rotation.symm b).fst = v := R.stays_at_vertex_symm b
      have hadj : G.Adj v (R.rotation.symm b).snd := by
        rw [← hfst]; exact (R.rotation.symm b).adj
      have hne_u : (R.rotation.symm b).snd ≠ u := fun hu =>
        hne (SimpleGraph.Dart.ext _ _ (Prod.ext hfst hu))
      have hadj' : G'.Adj v (R.rotation.symm b).snd := by
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨hadj, ?_⟩
        simp only [Set.mem_singleton_iff, Sym2.eq_iff]
        rintro (⟨h1, _⟩ | ⟨_, h2⟩)
        · exact G.ne_of_adj huv h1.symm
        · exact hne_u h2
      exact hiso _ hadj'
    · intro hfix w hadj'
      rw [SimpleGraph.deleteEdges_adj] at hadj'
      have hfix' : R.rotation b = b := by simpa using (congrArg R.rotation hfix).symm
      let d' : G.Dart := ⟨(v, w), hadj'.1⟩
      obtain ⟨k, hk⟩ := R.one_vertex_cycle b d' rfl
      have hd' : d' = b := hk.symm.trans (Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix' k)
      have hw : w = u := congrArg (fun z : G.Dart => z.snd) hd'
      exact hadj'.2 (by simp [hw, Sym2.eq_swap])
  have hiso_other : ∀ w : V, w ≠ u → w ≠ v → (G'.IsIsolated w ↔ G.IsIsolated w) := by
    intro w hwu hwv
    constructor
    · intro h z hadj
      exact h z (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, by
        simp only [Set.mem_singleton_iff, Sym2.eq_iff]
        rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hwu h1
        · exact hwv h1⟩)
    · intro h z hadj'
      exact h z (SimpleGraph.deleteEdges_adj.mp hadj').1
  have hnot_iso_u : ¬ G.IsIsolated u := fun h => h v huv
  have hnot_iso_v : ¬ G.IsIsolated v := fun h => h u huv.symm
  have hiso_card : Nat.card {w : V // G'.IsIsolated w} =
      Nat.card {w : V // G.IsIsolated w} + (if ρ a = a then 1 else 0) +
        (if ρ b = b then 1 else 0) := by
    let S_old : Finset V := Finset.univ.filter (fun w => G.IsIsolated w)
    let S_new : Finset V := Finset.univ.filter (fun w => G'.IsIsolated w)
    have hcard_old : Nat.card {w : V // G.IsIsolated w} = S_old.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hcard_new : Nat.card {w : V // G'.IsIsolated w} = S_new.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hcard_old, hcard_new]
    have hsub : S_old ⊆ S_new := by
      intro w hw
      simp only [S_old, S_new, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      intro z hz; exact hw z hz.1
    have hsdiff : S_new \ S_old =
        (if ρ a = a then {u} else ∅) ∪ (if ρ b = b then {v} else ∅) := by
      ext w
      simp only [S_new, S_old, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union]
      by_cases hwu : w = u
      · subst hwu
        simp only [hnot_iso_u, not_false_eq_true, and_true, hiso_u]
        by_cases h1 : ρ a = a <;> by_cases h2 : ρ b = b <;> simp [h1, h2, G.ne_of_adj huv]
      · by_cases hwv : w = v
        · subst hwv
          simp only [hnot_iso_v, not_false_eq_true, and_true, hiso_v]
          by_cases h1 : ρ a = a <;> by_cases h2 : ρ b = b <;> simp [h1, h2, (G.ne_of_adj huv).symm]
        · have heq := hiso_other w hwu hwv
          have h1 : w ∉ (if ρ a = a then ({u} : Finset V) else ∅) := by
            split_ifs <;> simp [hwu]
          have h2 : w ∉ (if ρ b = b then ({v} : Finset V) else ∅) := by
            split_ifs <;> simp [hwv]
          simp [heq, h1, h2]
    have hdisj_uv : Disjoint (if ρ a = a then ({u} : Finset V) else ∅)
        (if ρ b = b then ({v} : Finset V) else ∅) := by
      split_ifs <;> simp [G.ne_of_adj huv]
    have hcard_sdiff := Finset.card_sdiff_add_card_eq_card hsub
    rw [hsdiff, Finset.card_union_of_disjoint hdisj_uv] at hcard_sdiff
    have hcu : (if ρ a = a then ({u} : Finset V) else ∅).card = if ρ a = a then 1 else 0 := by
      split_ifs <;> simp
    have hcv : (if ρ b = b then ({v} : Finset V) else ∅).card = if ρ b = b then 1 else 0 := by
      split_ifs <;> simp
    omega
  -- Hence `R'.numberOfFaces - R.numberOfFaces = permCycleCount ρ - permCycleCount R.nextAroundFace`!
  have hfaces_diff : (R'.numberOfFaces : ℤ) - (R.numberOfFaces : ℤ) =
      (permCycleCount ρ : ℤ) - (permCycleCount R.nextAroundFace : ℤ) := by
    unfold RotationSystem.numberOfFaces
    have hRF : Nat.card R.Face = permCycleCount R.nextAroundFace := rfl
    omega
  -- Edge count drops by 1.
  have hedge_drop : Nat.card G'.edgeSet + 1 = Nat.card G.edgeSet := by
    have hmem : s(u, v) ∈ G.edgeSet := huv
    have hset : ∀ e, e ∈ G'.edgeSet ↔ e ∈ G.edgeSet ∧ e ≠ s(u, v) := fun e => by
      simp [G', SimpleGraph.edgeSet_deleteEdges]
    let e : G'.edgeSet ⊕ Unit ≃ G.edgeSet :=
      { toFun := Sum.elim (fun x => ⟨x.1, ((hset x.1).mp x.2).1⟩)
          (fun _ => ⟨s(u, v), hmem⟩)
        invFun := fun x =>
          if hx : x.1 = s(u, v) then Sum.inr ()
          else Sum.inl ⟨x.1, (hset x.1).mpr ⟨x.2, hx⟩⟩
        left_inv := fun s => by
          cases s with
          | inl x =>
            have hne : x.1 ≠ s(u, v) := ((hset x.1).mp x.2).2
            simp [hne]
          | inr z => cases z; simp
        right_inv := fun x => by
          by_cases hx : x.1 = s(u, v)
          · simp only [hx, ↓reduceDIte, Sum.elim_inr]; exact Subtype.ext hx.symm
          · simp [hx] }
    have hc := Nat.card_congr e
    rw [Nat.card_sum, Nat.card_unique (α := Unit)] at hc
    exact hc
  -- Component count: either `G'.Reachable u v` (same components) or `¬ G'.Reachable u v`
  -- (components increase by 1 AND `R.nextAroundFace.SameCycle a b`).
  have hcomp_case :
      (Nat.card G'.ConnectedComponent = Nat.card G.ConnectedComponent) ∨
      (Nat.card G'.ConnectedComponent = Nat.card G.ConnectedComponent + 1 ∧
        R.nextAroundFace.SameCycle a b) := by
    have hle : G' ≤ G := SimpleGraph.deleteEdges_le _
    by_cases hreach : G'.Reachable u v
    · left
      -- Every `G`-walk lifts to a `G'`-walk (replacing edge `s(u, v)` with `hreach`).
      have hiff_reach : ∀ x y : V, G'.Reachable x y ↔ G.Reachable x y := fun x y => by
        constructor
        · exact fun h => h.mono hle
        · rintro ⟨p⟩
          induction p with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons x y z hxy _ ih =>
            have hstep : G'.Reachable x y := by
              by_cases he : s(x, y) = s(u, v)
              · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hreach
                · exact hreach.symm
              · exact SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.mpr ⟨hxy, by simpa using he⟩)
            exact hstep.trans ih
      let e : G'.ConnectedComponent ≃ G.ConnectedComponent :=
        { toFun := SimpleGraph.ConnectedComponent.lift (fun x => G.connectedComponentMk x)
            (fun x y hxy _ => SimpleGraph.ConnectedComponent.eq.mpr ((hiff_reach x y).mp hxy.reachable))
          invFun := SimpleGraph.ConnectedComponent.lift (fun x => G'.connectedComponentMk x)
            (fun x y hxy _ => SimpleGraph.ConnectedComponent.eq.mpr ((hiff_reach x y).mpr hxy.reachable))
          left_inv := fun c => c.ind fun _ => rfl
          right_inv := fun c => c.ind fun _ => rfl }
      exact Nat.card_congr e
    · right
      -- When `¬ G'.Reachable u v`, the two components `cu = ⟦u⟧_{G'}` and `cv = ⟦v⟧_{G'}`
      -- merge into one component in `G`, while all other components stay unchanged.
      have hreach_G : ∀ x y : V, G.Reachable x y ↔
          G'.Reachable x y ∨
          ((G'.Reachable x u ∨ G'.Reachable x v) ∧ (G'.Reachable y u ∨ G'.Reachable y v)) := by
        intro x y
        constructor
        · rintro ⟨p⟩
          induction p with
          | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
          | @cons x y z hxy _ ih =>
            by_cases he : s(x, y) = s(u, v)
            · have hxy_uv : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := Sym2.eq_iff.mp he
              have hx_uv : G'.Reachable x u ∨ G'.Reachable x v := by
                rcases hxy_uv with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · exact Or.inl (SimpleGraph.Reachable.refl _)
                · exact Or.inr (SimpleGraph.Reachable.refl _)
              have hy_uv : G'.Reachable y u ∨ G'.Reachable y v := by
                rcases hxy_uv with ⟨_, rfl⟩ | ⟨_, rfl⟩
                · exact Or.inr (SimpleGraph.Reachable.refl _)
                · exact Or.inl (SimpleGraph.Reachable.refl _)
              rcases ih with hyz | ⟨_, hz⟩
              · right; refine ⟨hx_uv, ?_⟩
                rcases hy_uv with h1 | h2
                · exact Or.inl (hyz.symm.trans h1)
                · exact Or.inr (hyz.symm.trans h2)
              · exact Or.inr ⟨hx_uv, hz⟩
            · have hxy' : G'.Reachable x y :=
                SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.mpr ⟨hxy, by simpa using he⟩)
              rcases ih with hyz | ⟨hy, hz⟩
              · exact Or.inl (hxy'.trans hyz)
              · right; refine ⟨?_, hz⟩
                rcases hy with h1 | h2
                · exact Or.inl (hxy'.trans h1)
                · exact Or.inr (hxy'.trans h2)
        · rintro (h | ⟨hx, hy⟩)
          · exact h.mono hle
          · have hxu : G.Reachable x u := by
              rcases hx with h1 | h2
              · exact h1.mono hle
              · exact (h2.mono hle).trans (SimpleGraph.Adj.reachable huv.symm)
            have hyu : G.Reachable y u := by
              rcases hy with h1 | h2
              · exact h1.mono hle
              · exact (h2.mono hle).trans (SimpleGraph.Adj.reachable huv.symm)
            exact hxu.trans hyu.symm
      have hcard_comp : Nat.card G'.ConnectedComponent = Nat.card G.ConnectedComponent + 1 := by
        let cu := G'.connectedComponentMk u
        let cv := G'.connectedComponentMk v
        have hcuv : cu ≠ cv := fun h => hreach (SimpleGraph.ConnectedComponent.exact h)
        let f : G'.ConnectedComponent → G.ConnectedComponent :=
          SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)
        let e : G.ConnectedComponent ⊕ Unit ≃ G'.ConnectedComponent :=
          { toFun := Sum.elim
              (SimpleGraph.ConnectedComponent.lift
                (fun x => if G'.Reachable x v then cu else G'.connectedComponentMk x)
                (fun x y hxy _ => by
                  rcases (hreach_G x y).mp hxy.reachable with h' | ⟨hx, hy⟩
                  · have hsame : G'.Reachable x v ↔ G'.Reachable y v :=
                      ⟨fun h => h'.symm.trans h, fun h => h'.trans h⟩
                    by_cases hxv : G'.Reachable x v
                    · simp [hxv, hsame.mp hxv]
                    · simp only [hxv, show ¬ G'.Reachable y v from fun h => hxv (hsame.mpr h),
                        ↓reduceIte]
                      exact SimpleGraph.ConnectedComponent.eq.mpr h'
                  · have hfx : (if G'.Reachable x v then cu else G'.connectedComponentMk x) = cu := by
                      rcases hx with hxu | hxv
                      · rw [if_neg (fun hxv => hreach (hxu.symm.trans hxv))]
                        exact SimpleGraph.ConnectedComponent.eq.mpr hxu
                      · rw [if_pos hxv]
                    have hfy : (if G'.Reachable y v then cu else G'.connectedComponentMk y) = cu := by
                      rcases hy with hyu | hyv
                      · rw [if_neg (fun hyv => hreach (hyu.symm.trans hyv))]
                        exact SimpleGraph.ConnectedComponent.eq.mpr hyu
                      · rw [if_pos hyv]
                    exact hfx.trans hfy.symm))
              (fun _ => cv)
            invFun := fun c => if c = cv then Sum.inr () else Sum.inl (f c)
            left_inv := fun s => by
              cases s with
              | inl c =>
                refine c.ind fun x => ?_
                change (if (if G'.Reachable x v then cu else G'.connectedComponentMk x) = cv then
                  Sum.inr () else Sum.inl (f (if G'.Reachable x v then cu else G'.connectedComponentMk x))) = _
                by_cases hxv : G'.Reachable x v
                · simp only [hxv, ↓reduceIte, hcuv, Sum.inl.injEq]
                  change G.connectedComponentMk u = G.connectedComponentMk x
                  exact SimpleGraph.ConnectedComponent.eq.mpr
                    ((SimpleGraph.Adj.reachable huv).trans (hxv.mono hle).symm)
                · have hne : G'.connectedComponentMk x ≠ cv :=
                    fun h => hxv (SimpleGraph.ConnectedComponent.exact h)
                  simp only [hxv, ↓reduceIte, hne, Sum.inl.injEq]
                  rfl
              | inr z => cases z; simp only [Sum.elim_inr, ↓reduceIte]
            right_inv := fun c => by
              refine c.ind fun x => ?_
              by_cases hxv : G'.Reachable x v
              · have hc : G'.connectedComponentMk x = cv :=
                  SimpleGraph.ConnectedComponent.eq.mpr hxv
                simp [hc]
              · have hne : G'.connectedComponentMk x ≠ cv :=
                  fun h => hxv (SimpleGraph.ConnectedComponent.exact h)
                simp only [hne, ↓reduceIte, Sum.elim_inl]
                change (if G'.Reachable x v then cu else G'.connectedComponentMk x) = _
                simp [hxv] }
        have hc := Nat.card_congr e
        rw [Nat.card_sum, Nat.card_unique (α := Unit)] at hc
        exact hc.symm
      -- Now prove `R.nextAroundFace.SameCycle a b` by following the orbit of `a` inside `v`'s component!
      have hsame_ab : R.nextAroundFace.SameCycle a b := by
        -- Let `m := orderOf R.nextAroundFace > 0`. Since `(next^m) a = a`, look at the first
        -- `k ≥ 1` where `((next^k) a).fst` is NOT `G'`-reachable from `v`.
        -- At `k = 1`, `(next a).fst = a.snd = v`, which IS `G'`-reachable from `v`.
        -- At `k = m`, `((next^m) a).fst = a.fst = u`, which is NOT `G'`-reachable from `v`!
        have hex : ∃ k : ℕ, 1 ≤ k ∧ ¬ G'.Reachable v ((R.nextAroundFace ^ k) a).fst := by
          refine ⟨orderOf R.nextAroundFace, orderOf_pos _, ?_⟩
          rw [pow_orderOf_eq_one, Equiv.Perm.one_apply]
          exact fun h => hreach h.symm
        set k₀ := Nat.find hex
        have hk₀_spec : 1 ≤ k₀ ∧ ¬ G'.Reachable v ((R.nextAroundFace ^ k₀) a).fst :=
          Nat.find_spec hex
        have hk₀_gt1 : 1 < k₀ := by
          by_contra hle1
          have hk1 : k₀ = 1 := by omega
          have h1 := hk₀_spec.2
          rw [hk1, pow_one] at h1
          have hfst1 : (R.nextAroundFace a).fst = v := by
            change (R.rotation.symm a.symm).fst = v
            rw [R.stays_at_vertex_symm]; rfl
          rw [hfst1] at h1
          exact h1 (SimpleGraph.Reachable.refl v)
        -- Look at `d := (R.nextAroundFace ^ (k₀ - 1)) a`: its `.fst` IS `G'`-reachable from `v`,
        -- while `(R.nextAroundFace d).fst = d.snd` is NOT `G'`-reachable from `v`!
        set d := (R.nextAroundFace ^ (k₀ - 1)) a
        have hd_fst : G'.Reachable v d.fst := by
          by_contra hn
          exact Nat.find_min hex (by omega : k₀ - 1 < k₀) ⟨by omega, hn⟩
        have hd_snd : ¬ G'.Reachable v d.snd := by
          have hstep : (R.nextAroundFace d).fst = d.snd := by
            change (R.rotation.symm d.symm).fst = d.snd
            rw [R.stays_at_vertex_symm]; rfl
          have hnext : R.nextAroundFace d = (R.nextAroundFace ^ k₀) a := by
            rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega)]
          rw [← hstep, hnext]
          exact hk₀_spec.2
        -- Therefore the edge `s(d.fst, d.snd)` CANNOT lie in `G'`, so it must be `s(u, v)`!
        have hnot_G' : ¬ G'.Adj d.fst d.snd := fun hadj' =>
          hd_snd (hd_fst.trans (SimpleGraph.Adj.reachable hadj'))
        have he_eq : s(d.fst, d.snd) = s(u, v) := by
          by_contra hne
          exact hnot_G' (SimpleGraph.deleteEdges_adj.mpr ⟨d.adj, by simpa using hne⟩)
        have hd_eq_b : d = b := by
          rcases Sym2.eq_iff.mp he_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1] at hd_fst
            exact absurd hd_fst.symm hreach
          · exact SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)
        exact ⟨((k₀ - 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact hd_eq_b⟩
      exact ⟨hcard_comp, hsame_ab⟩
  -- Combine `permCycleCount_swap_trans`, `hfaces_diff`, `hedge_drop`, and `hcomp_case`!
  refine ⟨R', hedge_drop, ?_⟩
  have hswap := permCycleCount_swap_trans R.nextAroundFace hab
  change (R.nextAroundFace.SameCycle a b → permCycleCount ρ = permCycleCount R.nextAroundFace + 1) ∧
    (¬ R.nextAroundFace.SameCycle a b → permCycleCount ρ + 1 = permCycleCount R.nextAroundFace) at hswap
  rcases hcomp_case with hC_eq | ⟨hC_inc, hsame⟩
  · by_cases hs : R.nextAroundFace.SameCycle a b
    · have hp := hswap.1 hs
      right
      omega
    · have hp := hswap.2 hs
      left
      omega
  · have hp := hswap.1 hsame
    left
    omega

/-- **Euler's Genus Nonnegativity & Edge-Deletion Monotonicity**:
for every finite simple graph `G` and every rotation system `R : RotationSystem G`,
1. `V - |E| + R.numberOfFaces = 2 |Comp| - 2 h` for some natural number `h : ℕ`;
2. Deleting any set of edges (`G' ≤ G`) preserves `OrientableGenusAtMost G g`. -/
theorem rotationSystem_euler_nonneg {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ (m : ℕ) (G : SimpleGraph V), Nat.card G.edgeSet = m →
      ∀ (R : RotationSystem G),
        ∃ h : ℕ, (Fintype.card V : ℤ) - Nat.card G.edgeSet + R.numberOfFaces =
          2 * Nat.card G.ConnectedComponent - 2 * h := by
  intro m
  induction m with
  | zero =>
    intro G hm R
    refine ⟨0, ?_⟩
    have hno_adj : ∀ u v : V, ¬ G.Adj u v := by
      intro u v huv
      have hpos : 0 < Nat.card G.edgeSet := by
        haveI : Fintype G.edgeSet := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_pos_iff.mpr ⟨⟨s(u, v), huv⟩⟩
      omega
    have hno_dart : IsEmpty G.Dart := ⟨fun d => hno_adj d.fst d.snd d.adj⟩
    have hface0 : Nat.card R.Face = 0 := by
      haveI : IsEmpty R.Face := ⟨fun f => Quotient.inductionOn f fun d => hno_dart.false d⟩
      simp
    have hiso_all : Nat.card {v : V // G.IsIsolated v} = Fintype.card V := by
      let e : {v : V // G.IsIsolated v} ≃ V :=
        { toFun := Subtype.val
          invFun := fun v => ⟨v, fun w h => hno_adj v w h⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    have hcomp_all : Nat.card G.ConnectedComponent = Fintype.card V := by
      let e : G.ConnectedComponent ≃ V :=
        { toFun := SimpleGraph.ConnectedComponent.lift id (fun _ _ p _ => by
            cases p with
            | nil => rfl
            | cons hadj _ => exact absurd hadj (hno_adj _ _))
          invFun := G.connectedComponentMk
          left_inv := fun c => c.ind fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    unfold RotationSystem.numberOfFaces
    rw [hm, hface0, hiso_all, hcomp_all]
    omega
  | succ m ih =>
    intro G hm R
    have hpos : 0 < Nat.card G.edgeSet := by omega
    haveI : Fintype G.edgeSet := Fintype.ofFinite _
    have hne : Nonempty G.edgeSet := Fintype.card_pos_iff.mp (by rwa [← Nat.card_eq_fintype_card])
    obtain ⟨⟨e, he⟩⟩ := hne
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := he
      obtain ⟨R', hdrop, hchi⟩ := deleteEdge_rotationSystem_step R huv
      obtain ⟨h', hh'⟩ := ih (G.deleteEdges {s(u, v)}) (by omega) R'
      rcases hchi with heq | hadd
      · exact ⟨h', by omega⟩
      · exact ⟨h' + 1, by omega⟩

/-- Deleting a single edge `s(u, v)` preserves `OrientableGenusAtMost G g`. -/
theorem OrientableGenusAtMost.deleteEdge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {g : ℕ} (hG : OrientableGenusAtMost G g) {u v : V} (huv : G.Adj u v) :
    OrientableGenusAtMost (G.deleteEdges {s(u, v)}) g := by
  obtain ⟨R, h, hhg, heuler⟩ := hG
  obtain ⟨R', _, hchi⟩ := deleteEdge_rotationSystem_step R huv
  obtain ⟨h', hh'⟩ := rotationSystem_euler_nonneg _ _ rfl R'
  refine ⟨R', h', ?_, hh'⟩
  rcases hchi with heq | hadd <;> omega

/-- Any spanning subgraph `G' ≤ G` of a graph of orientable genus at most `g` has orientable
genus at most `g`. -/
theorem OrientableGenusAtMost.mono {V : Type*} [Fintype V] [DecidableEq V]
    {G G' : SimpleGraph V} {g : ℕ} (hG : OrientableGenusAtMost G g) (hle : G' ≤ G) :
    OrientableGenusAtMost G' g := by
  classical
  have haux : ∀ (k : ℕ) (H : SimpleGraph V),
      OrientableGenusAtMost H g → G' ≤ H →
      (H.edgeSet \ G'.edgeSet).ncard = k → OrientableGenusAtMost G' g := by
    intro k
    induction k with
    | zero =>
      intro H hH hleH h0
      have hemp : H.edgeSet \ G'.edgeSet = ∅ :=
        (Set.ncard_eq_zero (Set.toFinite _)).mp h0
      have hsub : H.edgeSet ⊆ G'.edgeSet := Set.diff_eq_empty.mp hemp
      have heq : G' = H := by
        ext u v
        exact ⟨fun h => hleH h, fun huv => hsub (show s(u, v) ∈ H.edgeSet from huv)⟩
      rwa [heq]
    | succ k ih =>
      intro H hH hleH hcard
      have hne : (H.edgeSet \ G'.edgeSet).Nonempty :=
        Set.nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨e, heH, heG'⟩ := hne
      induction e using Sym2.ind with
      | _ u v =>
        have huv : H.Adj u v := heH
        have hnotG' : ¬ G'.Adj u v := heG'
        let H' := H.deleteEdges {s(u, v)}
        have hH' : OrientableGenusAtMost H' g := hH.deleteEdge huv
        have hleH' : G' ≤ H' := fun x y hxy => by
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨hleH hxy, ?_⟩
          simp only [Set.mem_singleton_iff, Sym2.eq_iff]
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hnotG' hxy
          · exact hnotG' hxy.symm
        have hdiff : H'.edgeSet \ G'.edgeSet = (H.edgeSet \ G'.edgeSet) \ {s(u, v)} := by
          ext e'
          simp only [H', SimpleGraph.edgeSet_deleteEdges, Set.mem_diff, Set.mem_singleton_iff]
          tauto
        have hmem : s(u, v) ∈ H.edgeSet \ G'.edgeSet := ⟨heH, heG'⟩
        refine ih H' hH' hleH' ?_
        rw [hdiff, Set.ncard_diff_singleton_of_mem hmem]
        omega
  exact haux (G.edgeSet \ G'.edgeSet).ncard G hG hle rfl

/-- Transport `OrientableGenusAtMost` along a graph isomorphism `e : G ≃g H`. -/
theorem OrientableGenusAtMost.iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {g : ℕ}
    (e : G ≃g H) (hG : OrientableGenusAtMost G g) :
    OrientableGenusAtMost H g := by
  classical
  obtain ⟨R, h, hhg, heuler⟩ := hG
  let dartEquiv : G.Dart ≃ H.Dart :=
    { toFun := fun d => ⟨(e d.fst, e d.snd), e.map_rel_iff.mpr d.adj⟩
      invFun := fun d => ⟨(e.symm d.fst, e.symm d.snd), e.symm.map_rel_iff.mpr d.adj⟩
      left_inv := fun d => SimpleGraph.Dart.ext _ _ (Prod.ext (e.symm_apply_apply _) (e.symm_apply_apply _))
      right_inv := fun d => SimpleGraph.Dart.ext _ _ (Prod.ext (e.apply_symm_apply _) (e.apply_symm_apply _)) }
  let R' : RotationSystem H :=
    { rotation := permConj dartEquiv R.rotation
      stays_at_vertex := fun d => by
        change e (R.rotation (dartEquiv.symm d)).fst = d.fst
        rw [R.stays_at_vertex]
        exact e.apply_symm_apply d.fst
      one_vertex_cycle := fun d₁ d₂ h12 => by
        rw [permConj_sameCycle_iff]
        apply R.one_vertex_cycle
        change e.symm d₁.fst = e.symm d₂.fst
        rw [h12] }
  have hnext : R'.nextAroundFace = permConj dartEquiv R.nextAroundFace := by
    refine Equiv.ext fun d => SimpleGraph.Dart.ext _ _ ?_
    change (dartEquiv (R.rotation.symm (dartEquiv.symm d.symm))).toProd =
      (dartEquiv (R.rotation.symm (dartEquiv.symm d).symm)).toProd
    rfl
  have hV : Fintype.card W = Fintype.card V := Fintype.card_congr e.toEquiv.symm
  have hE : Nat.card H.edgeSet = Nat.card G.edgeSet := by
    let ee : G.edgeSet ≃ H.edgeSet :=
      { toFun := fun x => ⟨Sym2.map e x.1, by
          rcases x with ⟨s, hs⟩
          induction s using Sym2.ind with
          | _ u v => exact e.map_rel_iff.mpr hs⟩
        invFun := fun x => ⟨Sym2.map e.symm x.1, by
          rcases x with ⟨s, hs⟩
          induction s using Sym2.ind with
          | _ u v => exact e.symm.map_rel_iff.mpr hs⟩
        left_inv := fun ⟨s, _⟩ => Subtype.ext (by
          induction s using Sym2.ind with
          | _ u v => simp [Sym2.map_pair_eq])
        right_inv := fun ⟨s, _⟩ => Subtype.ext (by
          induction s using Sym2.ind with
          | _ u v => simp [Sym2.map_pair_eq]) }
    exact (Nat.card_congr ee).symm
  have hF : Nat.card R'.Face = Nat.card R.Face := by
    haveI : Fintype G.Dart := Fintype.ofFinite _
    haveI : Fintype H.Dart := Fintype.ofFinite _
    change permCycleCount R'.nextAroundFace = permCycleCount R.nextAroundFace
    rw [hnext, permCycleCount_conj]
  have hiso : Nat.card {w : W // H.IsIsolated w} = Nat.card {v : V // G.IsIsolated v} := by
    let ei : {v : V // G.IsIsolated v} ≃ {w : W // H.IsIsolated w} :=
      { toFun := fun v => ⟨e v.1, fun w hw => v.2 (e.symm w) (by
          simpa using e.symm.map_rel_iff.mpr hw)⟩
        invFun := fun w => ⟨e.symm w.1, fun v hv => w.2 (e v) (by
          simpa using e.map_rel_iff.mpr hv)⟩
        left_inv := fun v => Subtype.ext (e.symm_apply_apply _)
        right_inv := fun w => Subtype.ext (e.apply_symm_apply _) }
    exact (Nat.card_congr ei).symm
  have hC : Nat.card H.ConnectedComponent = Nat.card G.ConnectedComponent := by
    let ec : G.ConnectedComponent ≃ H.ConnectedComponent :=
      { toFun := SimpleGraph.ConnectedComponent.map e.toHom
        invFun := SimpleGraph.ConnectedComponent.map e.symm.toHom
        left_inv := fun c => c.ind fun v => by simp
        right_inv := fun c => c.ind fun w => by simp }
    exact (Nat.card_congr ec).symm
  refine ⟨R', h, hhg, ?_⟩
  unfold RotationSystem.numberOfFaces at heuler ⊢
  omega

/-- Deleting a single isolated vertex preserves `OrientableGenusAtMost G g`. -/
private theorem OrientableGenusAtMost.deleteIsolatedVertex {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {g : ℕ} (hG : OrientableGenusAtMost G g)
    (v₀ : V) (hiso : G.IsIsolated v₀) :
    OrientableGenusAtMost (G.induce {v : V | v ≠ v₀}) g := by
  classical
  obtain ⟨R, h, hhg, heuler⟩ := hG
  set V' := {v : V | v ≠ v₀}
  set G' := G.induce V'
  have hne_fst : ∀ d : G.Dart, d.fst ≠ v₀ := fun d heq => hiso d.snd (heq ▸ d.adj)
  have hne_snd : ∀ d : G.Dart, d.snd ≠ v₀ := fun d heq => hiso d.fst (heq ▸ d.adj.symm)
  let dartEquiv : G.Dart ≃ G'.Dart :=
    { toFun := fun d => ⟨(⟨d.fst, hne_fst d⟩, ⟨d.snd, hne_snd d⟩), d.adj⟩
      invFun := fun d => ⟨(d.fst.1, d.snd.1), d.adj⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let R' : RotationSystem G' :=
    { rotation := permConj dartEquiv R.rotation
      stays_at_vertex := fun d => Subtype.ext (R.stays_at_vertex (dartEquiv.symm d))
      one_vertex_cycle := fun d₁ d₂ h12 => by
        rw [permConj_sameCycle_iff]
        exact R.one_vertex_cycle (dartEquiv.symm d₁) (dartEquiv.symm d₂)
          (congrArg Subtype.val h12) }
  have hnext : R'.nextAroundFace = permConj dartEquiv R.nextAroundFace := by
    refine Equiv.ext fun d => SimpleGraph.Dart.ext _ _ ?_
    rfl
  have hV : Fintype.card V' + 1 = Fintype.card V := by
    let ev : V' ⊕ Unit ≃ V :=
      { toFun := Sum.elim Subtype.val (fun _ => v₀)
        invFun := fun v => if hv : v = v₀ then Sum.inr () else Sum.inl ⟨v, hv⟩
        left_inv := fun s => by
          cases s with
          | inl x => have hx : x.1 ≠ v₀ := x.2; simp [hx]
          | inr z => cases z; simp
        right_inv := fun v => by by_cases hv : v = v₀ <;> simp [hv] }
    have hc := Fintype.card_congr ev
    simpa using hc
  have hE : Nat.card G'.edgeSet = Nat.card G.edgeSet := by
    haveI : Fintype G.Dart := Fintype.ofFinite _
    haveI : Fintype G'.Dart := Fintype.ofFinite _
    have hdart_eq : Fintype.card G'.Dart = Fintype.card G.Dart :=
      (Fintype.card_congr dartEquiv).symm
    have hG_d : Fintype.card G.Dart = 2 * Nat.card G.edgeSet := by
      have h1 := G.sum_degrees_eq_twice_card_edges
      have hdd : Fintype.card G.Dart = ∑ w : V, G.degree w := by
        let e : G.Dart ≃ Σ w : V, {z : V // G.Adj w z} :=
          { toFun := fun d => ⟨d.fst, ⟨d.snd, d.adj⟩⟩
            invFun := fun ⟨w, ⟨z, h⟩⟩ => ⟨(w, z), h⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [Fintype.card_congr e, Fintype.card_sigma]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.toFinset_card]; rfl
      rw [hdd, h1]; congr 1
      rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset]; convert Set.toFinset_card G.edgeSet
    have hG'_d : Fintype.card G'.Dart = 2 * Nat.card G'.edgeSet := by
      have h1 := G'.sum_degrees_eq_twice_card_edges
      have hdd : Fintype.card G'.Dart = ∑ w : V', G'.degree w := by
        let e : G'.Dart ≃ Σ w : V', {z : V' // G'.Adj w z} :=
          { toFun := fun d => ⟨d.fst, ⟨d.snd, d.adj⟩⟩
            invFun := fun ⟨w, ⟨z, h⟩⟩ => ⟨(w, z), h⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [Fintype.card_congr e, Fintype.card_sigma]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.toFinset_card]; rfl
      rw [hdd, h1]; congr 1
      rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset]; convert Set.toFinset_card G'.edgeSet
    omega
  have hF : Nat.card R'.Face = Nat.card R.Face := by
    haveI : Fintype G.Dart := Fintype.ofFinite _
    haveI : Fintype G'.Dart := Fintype.ofFinite _
    change permCycleCount R'.nextAroundFace = permCycleCount R.nextAroundFace
    rw [hnext, permCycleCount_conj]
  have hiso_card : Nat.card {v : V' // G'.IsIsolated v} + 1 =
      Nat.card {v : V // G.IsIsolated v} := by
    let ei : {v : V' // G'.IsIsolated v} ⊕ Unit ≃ {v : V // G.IsIsolated v} :=
      { toFun := Sum.elim
          (fun x => ⟨x.1.1, fun w hw => by
            have hne : w ≠ v₀ := fun h => hiso x.1.1 (h ▸ hw.symm)
            exact x.2 ⟨w, hne⟩ hw⟩)
          (fun _ => ⟨v₀, hiso⟩)
        invFun := fun x =>
          if hx : x.1 = v₀ then Sum.inr ()
          else Sum.inl ⟨⟨x.1, hx⟩, fun w hw => x.2 w.1 hw⟩
        left_inv := fun s => by
          cases s with
          | inl x => have hx : x.1.1 ≠ v₀ := x.1.2; simp [hx]
          | inr z => cases z; simp
        right_inv := fun x => by
          by_cases hx : x.1 = v₀
          · simp only [hx, ↓reduceDIte, Sum.elim_inr]; exact Subtype.ext hx.symm
          · simp [hx] }
    have hc := Nat.card_congr ei
    rw [Nat.card_sum, Nat.card_unique (α := Unit)] at hc
    exact hc
  have hiso_reach : ∀ {u w : V}, G.IsIsolated u → G.Reachable u w → u = w := by
    intro u w hu ⟨p⟩
    cases p with
    | nil => rfl
    | cons huv _ => exact absurd huv (hu _)
  have hC : Nat.card G'.ConnectedComponent + 1 = Nat.card G.ConnectedComponent := by
    have hreach_iff : ∀ a b : V', G'.Reachable a b ↔ G.Reachable a.1 b.1 := by
      intro a b
      constructor
      · rintro ⟨p⟩
        let emb : G' →g G := { toFun := Subtype.val, map_rel' := id }
        exact ⟨p.map emb⟩
      · rintro ⟨p⟩
        have hlift : ∀ {u w : V} (q : G.Walk u w) (hu : u ≠ v₀) (hw : w ≠ v₀),
            G'.Reachable ⟨u, hu⟩ ⟨w, hw⟩ := by
          intro u w q
          induction q with
          | nil => intro hu hw; exact SimpleGraph.Reachable.refl _
          | @cons u x w hux _ ih =>
            intro hu hw
            have hx : x ≠ v₀ := fun h => hiso u (h ▸ hux.symm)
            have hux' : G'.Adj ⟨u, hu⟩ ⟨x, hx⟩ := hux
            exact (SimpleGraph.Adj.reachable hux').trans (ih hx hw)
        exact hlift p a.2 b.2
    let c0 := G.connectedComponentMk v₀
    let ec : G'.ConnectedComponent ⊕ Unit ≃ G.ConnectedComponent :=
      { toFun := Sum.elim
          (SimpleGraph.ConnectedComponent.lift (fun a => G.connectedComponentMk a.1)
            (fun a b p _ => SimpleGraph.ConnectedComponent.eq.mpr ((hreach_iff a b).mp p.reachable)))
          (fun _ => c0)
        invFun := SimpleGraph.ConnectedComponent.lift
          (fun v => if hv : v = v₀ then Sum.inr () else Sum.inl (G'.connectedComponentMk ⟨v, hv⟩))
          (fun u w p _ => by
            by_cases hu : u = v₀
            · subst hu
              have hw : w = u := (hiso_reach hiso p.reachable).symm
              simp [hw]
            · have hw : w ≠ v₀ := fun h => by
                subst h
                exact hu (hiso_reach hiso p.reachable.symm).symm
              simp only [hu, hw, ↓reduceDIte, Sum.inl.injEq]
              exact SimpleGraph.ConnectedComponent.eq.mpr ((hreach_iff ⟨u, hu⟩ ⟨w, hw⟩).mpr p.reachable))
        left_inv := fun s => by
          cases s with
          | inl c =>
            refine c.ind fun a => ?_
            have ha : a.1 ≠ v₀ := a.2
            change (if hv : a.1 = v₀ then Sum.inr () else Sum.inl (G'.connectedComponentMk ⟨a.1, hv⟩)) = _
            simp [ha]
          | inr z => cases z; change (if hv : v₀ = v₀ then Sum.inr () else _) = _; simp
        right_inv := fun c => c.ind fun v => by
          by_cases hv : v = v₀
          · subst hv; change Sum.elim _ _ (if _ : v = v then Sum.inr () else _) = _; simp [c0]
          · change Sum.elim _ _ (if _ : v = v₀ then Sum.inr () else Sum.inl (G'.connectedComponentMk ⟨v, hv⟩)) = _
            simp [hv] }
    have hc := Nat.card_congr ec
    rw [Nat.card_sum, Nat.card_unique (α := Unit)] at hc
    exact hc
  refine ⟨R', h, hhg, ?_⟩
  unfold RotationSystem.numberOfFaces at heuler ⊢
  change (Fintype.card V' : ℤ) - ↑(Nat.card ↑G'.edgeSet) +
    (↑(Nat.card R'.Face) + ↑(Nat.card {v : V' // G'.IsIsolated v})) =
    2 * ↑(Nat.card G'.ConnectedComponent) - 2 * ↑h
  omega

/-- Deleting any vertex `v₀` preserves `OrientableGenusAtMost G g`. -/
theorem OrientableGenusAtMost.deleteVertex {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {g : ℕ} (hG : OrientableGenusAtMost G g) (v₀ : V) :
    OrientableGenusAtMost (G.induce {v : V | v ≠ v₀}) g := by
  let G₀ : SimpleGraph V :=
    { Adj := fun u w => G.Adj u w ∧ u ≠ v₀ ∧ w ≠ v₀
      symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
      loopless := ⟨fun _ ⟨h1, _, _⟩ => G.loopless.irrefl _ h1⟩ }
  have hle : G₀ ≤ G := fun _ _ h => h.1
  have hG₀ : OrientableGenusAtMost G₀ g := hG.mono hle
  have hiso : G₀.IsIsolated v₀ := fun _ h => h.2.1 rfl
  have hind : G₀.induce {v : V | v ≠ v₀} = G.induce {v : V | v ≠ v₀} := by
    ext ⟨u, hu⟩ ⟨w, hw⟩
    exact ⟨fun h => h.1, fun h => ⟨h, hu, hw⟩⟩
  rw [← hind]
  exact hG₀.deleteIsolatedVertex v₀ hiso

/-- Any induced subgraph (`comap` along an embedding `ι : W ↪ V`) of a graph of orientable
genus at most `g` has orientable genus at most `g`. -/
theorem OrientableGenusAtMost.comap {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {g : ℕ} (hG : OrientableGenusAtMost G g) (ι : W ↪ V) :
    OrientableGenusAtMost (G.comap ι) g := by
  classical
  have haux : ∀ (k : ℕ) (U : Type _) [Fintype U] [DecidableEq U]
      (H : SimpleGraph U) (j : W ↪ U),
      Fintype.card U - Fintype.card W = k →
      OrientableGenusAtMost H g →
      OrientableGenusAtMost (H.comap j) g := by
    intro k
    induction k with
    | zero =>
      intro U _ _ H j h0 hH
      have hcard_le : Fintype.card W ≤ Fintype.card U := Fintype.card_le_of_injective j j.injective
      have hcard_eq : Fintype.card W = Fintype.card U := by omega
      have hbij : Function.Bijective j :=
        (Fintype.bijective_iff_injective_and_card j).mpr ⟨j.injective, hcard_eq⟩
      let e : H ≃g H.comap j :=
        { toEquiv := (Equiv.ofBijective j hbij).symm
          map_rel_iff' := by
            intro a b
            change H.Adj (j ((Equiv.ofBijective j hbij).symm a))
              (j ((Equiv.ofBijective j hbij).symm b)) ↔ H.Adj a b
            have ha : j ((Equiv.ofBijective j hbij).symm a) = a :=
              (Equiv.ofBijective j hbij).apply_symm_apply a
            have hb : j ((Equiv.ofBijective j hbij).symm b) = b :=
              (Equiv.ofBijective j hbij).apply_symm_apply b
            rw [ha, hb] }
      exact hH.iso e
    | succ k ih =>
      intro U _ _ H j hk hH
      have hcard_lt : Fintype.card W < Fintype.card U := by omega
      have hex : ∃ u₀ : U, u₀ ∉ Set.range j := by
        by_contra hall
        push Not at hall
        have hsurj : Function.Surjective j := fun u => hall u
        have hle := Fintype.card_le_of_surjective j hsurj
        omega
      obtain ⟨u₀, hu₀⟩ := hex
      let j' : W ↪ {u : U // u ≠ u₀} :=
        { toFun := fun w => ⟨j w, fun h => hu₀ ⟨w, h⟩⟩
          inj' := fun w₁ w₂ h => j.injective (congrArg Subtype.val h) }
      have hcard' : Fintype.card {u : U // u ≠ u₀} + 1 = Fintype.card U := by
        let ev : {u : U // u ≠ u₀} ⊕ Unit ≃ U :=
          { toFun := Sum.elim Subtype.val (fun _ => u₀)
            invFun := fun u => if hu : u = u₀ then Sum.inr () else Sum.inl ⟨u, hu⟩
            left_inv := fun s => by cases s with | inl x => simp [x.2] | inr z => cases z; simp
            right_inv := fun u => by by_cases hu : u = u₀ <;> simp [hu] }
        simpa using Fintype.card_congr ev
      have hH' : OrientableGenusAtMost (H.induce {u : U | u ≠ u₀}) g := hH.deleteVertex u₀
      have hcomap_eq : (H.induce {u : U | u ≠ u₀}).comap j' = H.comap j := rfl
      rw [← hcomap_eq]
      exact ih {u : U // u ≠ u₀} (H.induce {u : U | u ≠ u₀}) j' (by omega) hH'
  exact haux (Fintype.card V - Fintype.card W) V G ι rfl hG

/-- Simple graph obtained by contracting edge `s(u, v)` (`u ≠ v`), merging `v` into `u` on
vertex type `{x : V // x ≠ v}`. -/
def contractEdgeGraph {V : Type*} (G : SimpleGraph V) (u v : V) :
    SimpleGraph {x : V // x ≠ v} where
  Adj x y := x ≠ y ∧ (G.Adj x.1 y.1 ∨ (x.1 = u ∧ G.Adj v y.1) ∨ (y.1 = u ∧ G.Adj x.1 v))
  symm := ⟨fun _ _ => by
    rintro ⟨hne, h | ⟨hx, hvy⟩ | ⟨hy, hxv⟩⟩
    · exact ⟨hne.symm, Or.inl h.symm⟩
    · exact ⟨hne.symm, Or.inr (Or.inr ⟨hx, hvy.symm⟩)⟩
    · exact ⟨hne.symm, Or.inr (Or.inl ⟨hy, hxv.symm⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Contracting an edge `s(u, v)` when `u` and `v` have NO common neighbors preserves
`OrientableGenusAtMost G g`. -/
private theorem OrientableGenusAtMost.contractEdgeNoCommon {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {g : ℕ} (hG : OrientableGenusAtMost G g)
    {u v : V} (huv : G.Adj u v) (hnocom : ∀ w : V, ¬ (G.Adj u w ∧ G.Adj v w)) :
    OrientableGenusAtMost (contractEdgeGraph G u v) g := by
  classical
  obtain ⟨R, h, hhg, heuler⟩ := hG
  set G' := contractEdgeGraph G u v
  have huv_ne : u ≠ v := G.ne_of_adj huv
  haveI : Fintype G.Dart := Fintype.ofFinite _
  haveI : Fintype G'.Dart := Fintype.ofFinite _
  let a : G.Dart := ⟨(u, v), huv⟩
  let b : G.Dart := a.symm
  have hab : a ≠ b := fun h => huv_ne (congrArg (fun d : G.Dart => d.fst) h)
  let mapV : V → {x : V // x ≠ v} := fun x =>
    if hx : x = v then ⟨u, huv_ne⟩ else ⟨x, hx⟩
  have hmapV_eq : ∀ d : G.Dart, d ≠ a → d ≠ b → mapV d.fst ≠ mapV d.snd := by
    intro d hda hdb heq
    have hval := congrArg Subtype.val heq
    dsimp only [mapV] at hval
    by_cases h1 : d.fst = v <;> by_cases h2 : d.snd = v
    · exact G.ne_of_adj d.adj (h1.trans h2.symm)
    · simp only [h1, h2, ↓reduceDIte] at hval
      exact hdb (SimpleGraph.Dart.ext _ _ (Prod.ext h1 hval.symm))
    · simp only [h1, h2, ↓reduceDIte] at hval
      exact hda (SimpleGraph.Dart.ext _ _ (Prod.ext hval h2))
    · simp only [h1, h2, ↓reduceDIte] at hval
      exact G.ne_of_adj d.adj hval
  have hmapV_adj : ∀ d : G.Dart, d ≠ a → d ≠ b → G'.Adj (mapV d.fst) (mapV d.snd) := by
    intro d hda hdb
    refine ⟨hmapV_eq d hda hdb, ?_⟩
    dsimp only [mapV]
    by_cases h1 : d.fst = v
    · have h2 : d.snd ≠ v := fun h => G.ne_of_adj d.adj (h1.trans h.symm)
      simp only [h1, h2, ↓reduceDIte]
      exact Or.inr (Or.inl ⟨trivial, h1 ▸ d.adj⟩)
    · by_cases h2 : d.snd = v
      · simp only [h1, h2, ↓reduceDIte]
        exact Or.inr (Or.inr ⟨trivial, h2 ▸ d.adj⟩)
      · simp only [h1, h2, ↓reduceDIte]
        exact Or.inl d.adj
  -- Bijection `{d : G.Dart // d ≠ a ∧ d ≠ b} ≃ G'.Dart`.
  let dartEquiv : {d : G.Dart // d ≠ a ∧ d ≠ b} ≃ G'.Dart :=
    { toFun := fun x => ⟨(mapV x.1.fst, mapV x.1.snd), hmapV_adj x.1 x.2.1 x.2.2⟩
      invFun := fun d =>
        if h1 : G.Adj d.fst.1 d.snd.1 then
          ⟨⟨(d.fst.1, d.snd.1), h1⟩,
            fun h => d.snd.2 (congrArg (fun z : G.Dart => z.snd) h),
            fun h => d.fst.2 (congrArg (fun z : G.Dart => z.fst) h)⟩
        else if h2 : d.fst.1 = u ∧ G.Adj v d.snd.1 then
          ⟨⟨(v, d.snd.1), h2.2⟩,
            fun h => huv_ne.symm (congrArg (fun z : G.Dart => z.fst) h),
            fun h => d.snd.2 (by
              have hsnd : d.snd.1 = u := congrArg (fun z : G.Dart => z.snd) h
              exact absurd (Subtype.ext (h2.1.trans hsnd.symm)) d.adj.1)⟩
        else
          ⟨⟨(d.fst.1, v), by
            rcases d.adj.2 with h | h | h
            · exact absurd h h1
            · exact absurd h h2
            · exact h.2⟩,
            fun h => by
              have hfst : d.fst.1 = u := congrArg (fun z : G.Dart => z.fst) h
              rcases d.adj.2 with h' | h' | h'
              · exact h1 h'
              · exact h2 h'
              · exact d.adj.1 (Subtype.ext (hfst.trans h'.1.symm)),
            fun h => d.fst.2 (congrArg (fun z : G.Dart => z.fst) h)⟩
      left_inv := fun ⟨d, hda, hdb⟩ => by
        apply Subtype.ext
        apply SimpleGraph.Dart.ext
        dsimp only [mapV]
        by_cases h1 : d.fst = v
        · have h2 : d.snd ≠ v := fun h => G.ne_of_adj d.adj (h1.trans h.symm)
          have hno : ¬ G.Adj u d.snd := fun hadj => hnocom d.snd ⟨hadj, h1 ▸ d.adj⟩
          simp only [h1, h2, ↓reduceDIte, hno, true_and, h1 ▸ d.adj]
          exact Prod.ext h1.symm rfl
        · by_cases h2 : d.snd = v
          · have hno1 : ¬ G.Adj d.fst u := fun hadj => hnocom d.fst ⟨hadj.symm, (h2 ▸ d.adj).symm⟩
            have hno2 : ¬ (d.fst = u ∧ G.Adj v u) := fun ⟨hf, _⟩ =>
              hda (SimpleGraph.Dart.ext _ _ (Prod.ext hf h2))
            simp only [h1, h2, ↓reduceDIte, hno1, hno2]
            exact Prod.ext rfl h2.symm
          · simp only [h1, h2, ↓reduceDIte, d.adj]
      right_inv := fun d => by
        apply SimpleGraph.Dart.ext
        by_cases h1 : G.Adj d.fst.1 d.snd.1
        · simp only [h1, ↓reduceDIte]
          exact Prod.ext (by simp [mapV, d.fst.2]) (by simp [mapV, d.snd.2])
        · by_cases h2 : d.fst.1 = u ∧ G.Adj v d.snd.1
          · have hno : ¬ G.Adj u d.snd.1 := by rw [← h2.1]; exact h1
            simp only [h1, h2, ↓reduceDIte]
            exact Prod.ext (Subtype.ext (by simp [mapV, h2.1, hno])) (by simp [mapV, d.snd.2, hno])
          · have h3 : d.snd.1 = u ∧ G.Adj d.fst.1 v := by
              rcases d.adj.2 with h | h | h
              · exact absurd h h1
              · exact absurd h h2
              · exact h
            simp only [h1, h2, ↓reduceDIte]
            exact Prod.ext (by simp [mapV, d.fst.2]) (Subtype.ext (by simp [mapV, h3.1])) }
  have hde_fst : ∀ x : {d : G.Dart // d ≠ a ∧ d ≠ b}, (dartEquiv x).fst = mapV x.1.fst :=
    fun _ => rfl
  have hde_symm : ∀ x : {d : G.Dart // d ≠ a ∧ d ≠ b},
      (dartEquiv x).symm = dartEquiv ⟨x.1.symm,
        fun h => x.2.2 (by rw [← SimpleGraph.Dart.symm_involutive x.1, h]),
        fun h => x.2.1 (by rw [← SimpleGraph.Dart.symm_involutive x.1, h]; rfl)⟩ :=
    fun _ => rfl
  -- Splice `u` and `v`'s rotation cycles via `σ := (swap a b).trans R.rotation`.
  set σ : Equiv.Perm G.Dart := (Equiv.swap a b).trans R.rotation
  have hσ_mapV : ∀ d : G.Dart, mapV (σ d).fst = mapV d.fst := by
    intro d
    change mapV (R.rotation (Equiv.swap a b d)).fst = mapV d.fst
    rw [R.stays_at_vertex]
    by_cases hda : d = a
    · subst hda
      have ha1 : a.fst = u := rfl
      have hb1 : b.fst = v := rfl
      simp [mapV, ha1, hb1, huv_ne]
    · by_cases hdb : d = b
      · subst hdb
        have ha1 : a.fst = u := rfl
        have hb1 : b.fst = v := rfl
        simp [mapV, ha1, hb1, huv_ne]
      · rw [Equiv.swap_apply_of_ne_of_ne hda hdb]
  have hσ_rot_fst : ∀ x : {d : G.Dart // d ≠ a ∧ d ≠ b},
      mapV (permRemoveTwo σ hab x).1.fst = mapV x.1.fst := by
    intro x
    rw [permRemoveTwo_apply_val]
    split_ifs with h1 h2 h3 h4
    · calc mapV (σ b).fst = mapV b.fst := hσ_mapV b
        _ = mapV (σ a).fst := by rw [h2]
        _ = mapV a.fst := hσ_mapV a
        _ = mapV (σ x.1).fst := by rw [h1]
        _ = mapV x.1.fst := hσ_mapV x.1
    · calc mapV (σ a).fst = mapV a.fst := hσ_mapV a
        _ = mapV (σ x.1).fst := by rw [h1]
        _ = mapV x.1.fst := hσ_mapV x.1
    · calc mapV (σ a).fst = mapV a.fst := hσ_mapV a
        _ = mapV (σ b).fst := by rw [h4]
        _ = mapV b.fst := hσ_mapV b
        _ = mapV (σ x.1).fst := by rw [h3]
        _ = mapV x.1.fst := hσ_mapV x.1
    · calc mapV (σ b).fst = mapV b.fst := hσ_mapV b
        _ = mapV (σ x.1).fst := by rw [h3]
        _ = mapV x.1.fst := hσ_mapV x.1
    · exact hσ_mapV x.1
  -- Show `σ.SameCycle d₁ d₂` whenever `mapV d₁.fst = mapV d₂.fst`!
  have hσ_same : ∀ d₁ d₂ : G.Dart, mapV d₁.fst = mapV d₂.fst → σ.SameCycle d₁ d₂ := by
    have hnot_same_ab : ¬ R.rotation.SameCycle a b := fun hs => by
      obtain ⟨k, hk⟩ := hs
      have hfst : ∀ m : ℤ, ((R.rotation ^ m) a).fst = u := by
        intro m
        induction m using Int.induction_on with
        | zero => rfl
        | succ n ih =>
          rw [add_comm, zpow_add, Equiv.Perm.mul_apply, zpow_one, R.stays_at_vertex, ih]
        | pred n ih =>
          rw [sub_eq_add_neg, add_comm, zpow_add, Equiv.Perm.mul_apply, zpow_neg_one]
          exact (R.stays_at_vertex_symm _).trans ih
      exact huv_ne ((hfst k).symm.trans (congrArg (fun d : G.Dart => d.fst) hk))
    have hσ_ab : σ.SameCycle a b := by
      -- Follow `R.rotation` around `b`'s cycle: `(σ ^ j) a = (R.rotation ^ j) b` for `1 ≤ j ≤ m₀`!
      have hex : ∃ m : ℕ, 0 < m ∧ (R.rotation ^ m) b = b :=
        ⟨orderOf R.rotation, orderOf_pos _, by simp [pow_orderOf_eq_one]⟩
      let m₀ := Nat.find hex
      have hm₀_pos : 0 < m₀ := (Nat.find_spec hex).1
      have hm₀_eq : (R.rotation ^ m₀) b = b := (Nat.find_spec hex).2
      have hstep : ∀ j : ℕ, 1 ≤ j → j ≤ m₀ → (σ ^ j) a = (R.rotation ^ j) b := by
        intro j hj1 hjm
        induction j with
        | zero => omega
        | succ j ih =>
          cases j with
          | zero => simp [σ]
          | succ j =>
            have hj_lt : j + 1 < m₀ := by omega
            have hne_b : (R.rotation ^ (j + 1)) b ≠ b := fun heq =>
              Nat.find_min hex hj_lt ⟨Nat.succ_pos _, heq⟩
            have hne_a : (R.rotation ^ (j + 1)) b ≠ a := fun heq =>
              hnot_same_ab (Equiv.Perm.SameCycle.symm ⟨((j + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact heq⟩)
            rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega) (by omega)]
            change R.rotation (Equiv.swap a b ((R.rotation ^ (j + 1)) b)) = (R.rotation ^ (j + 2)) b
            rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_b, ← Equiv.Perm.mul_apply, ← pow_succ']
      exact ⟨(m₀ : ℤ), by rw [zpow_natCast]; exact (hstep m₀ hm₀_pos le_rfl).trans hm₀_eq⟩
    have hwalk_u : ∀ d : G.Dart, d.fst = u → σ.SameCycle d a := by
      intro d hd
      obtain ⟨k, hk⟩ := R.one_vertex_cycle a d hd.symm
      have hm : R.rotation ^ orderOf R.rotation = 1 := pow_orderOf_eq_one _
      have hm_pos : 0 < orderOf R.rotation := orderOf_pos _
      let n := (k % (orderOf R.rotation : ℤ)).toNat
      have hn_eq : (R.rotation ^ n) a = d := by
        have hmod : 0 ≤ k % (orderOf R.rotation : ℤ) := Int.emod_nonneg k (by omega)
        have hcast : (n : ℤ) = k % (orderOf R.rotation : ℤ) := Int.toNat_of_nonneg hmod
        have hdiv : k = (orderOf R.rotation : ℤ) * (k / (orderOf R.rotation : ℤ)) +
            k % (orderOf R.rotation : ℤ) := (Int.mul_ediv_add_emod k _).symm
        calc
          (R.rotation ^ n) a = (R.rotation ^ (k % (orderOf R.rotation : ℤ))) a := by
            rw [← zpow_natCast, hcast]
          _ = (R.rotation ^ ((orderOf R.rotation : ℤ) * (k / (orderOf R.rotation : ℤ)) +
                k % (orderOf R.rotation : ℤ))) a := by
                rw [zpow_add, zpow_mul, zpow_natCast, hm, one_zpow, one_mul]
          _ = (R.rotation ^ k) a := by rw [← hdiv]
          _ = d := hk
      rw [← hn_eq]
      clear hd hk hn_eq
      induction n with
      | zero => simpa using Equiv.Perm.SameCycle.refl σ a
      | succ n ih =>
        have hne_b : (R.rotation ^ n) a ≠ b := fun heq =>
          hnot_same_ab ⟨(n : ℤ), by rw [zpow_natCast]; exact heq⟩
        rw [pow_succ', Equiv.Perm.mul_apply]
        by_cases hna : (R.rotation ^ n) a = a
        · rw [hna]
          have hσb : σ b = R.rotation a := by simp [σ]
          rw [← hσb]
          exact Equiv.Perm.SameCycle.trans ⟨-1, by simp⟩ hσ_ab.symm
        · have hσn : σ ((R.rotation ^ n) a) = R.rotation ((R.rotation ^ n) a) := by
            simp [σ, Equiv.swap_apply_of_ne_of_ne hna hne_b]
          rw [← hσn]
          exact Equiv.Perm.SameCycle.trans ⟨-1, by simp⟩ ih
    have hwalk_v : ∀ d : G.Dart, d.fst = v → σ.SameCycle d b := by
      intro d hd
      obtain ⟨k, hk⟩ := R.one_vertex_cycle b d hd.symm
      have hm : R.rotation ^ orderOf R.rotation = 1 := pow_orderOf_eq_one _
      have hm_pos : 0 < orderOf R.rotation := orderOf_pos _
      let n := (k % (orderOf R.rotation : ℤ)).toNat
      have hn_eq : (R.rotation ^ n) b = d := by
        have hmod : 0 ≤ k % (orderOf R.rotation : ℤ) := Int.emod_nonneg k (by omega)
        have hcast : (n : ℤ) = k % (orderOf R.rotation : ℤ) := Int.toNat_of_nonneg hmod
        have hdiv : k = (orderOf R.rotation : ℤ) * (k / (orderOf R.rotation : ℤ)) +
            k % (orderOf R.rotation : ℤ) := (Int.mul_ediv_add_emod k _).symm
        calc
          (R.rotation ^ n) b = (R.rotation ^ (k % (orderOf R.rotation : ℤ))) b := by
            rw [← zpow_natCast, hcast]
          _ = (R.rotation ^ ((orderOf R.rotation : ℤ) * (k / (orderOf R.rotation : ℤ)) +
                k % (orderOf R.rotation : ℤ))) b := by
                rw [zpow_add, zpow_mul, zpow_natCast, hm, one_zpow, one_mul]
          _ = (R.rotation ^ k) b := by rw [← hdiv]
          _ = d := hk
      rw [← hn_eq]
      clear hd hk hn_eq
      induction n with
      | zero => simpa using Equiv.Perm.SameCycle.refl σ b
      | succ n ih =>
        have hne_a : (R.rotation ^ n) b ≠ a := fun heq =>
          hnot_same_ab (Equiv.Perm.SameCycle.symm ⟨(n : ℤ), by rw [zpow_natCast]; exact heq⟩)
        rw [pow_succ', Equiv.Perm.mul_apply]
        by_cases hnb : (R.rotation ^ n) b = b
        · rw [hnb]
          have hσa : σ a = R.rotation b := by simp [σ]
          rw [← hσa]
          exact Equiv.Perm.SameCycle.trans ⟨-1, by simp⟩ hσ_ab
        · have hσn : σ ((R.rotation ^ n) b) = R.rotation ((R.rotation ^ n) b) := by
            simp [σ, Equiv.swap_apply_of_ne_of_ne hne_a hnb]
          rw [← hσn]
          exact Equiv.Perm.SameCycle.trans ⟨-1, by simp⟩ ih
    intro d₁ d₂ h12
    have hval := congrArg Subtype.val h12
    dsimp only [mapV] at hval
    by_cases h1 : d₁.fst = v
    · by_cases h2 : d₂.fst = v
      · exact (hwalk_v d₁ h1).trans (hwalk_v d₂ h2).symm
      · simp only [h1, h2, ↓reduceDIte] at hval
        exact ((hwalk_v d₁ h1).trans hσ_ab.symm).trans (hwalk_u d₂ hval.symm).symm
    · by_cases h2 : d₂.fst = v
      · simp only [h1, h2, ↓reduceDIte] at hval
        exact ((hwalk_u d₁ hval).trans hσ_ab).trans (hwalk_v d₂ h2).symm
      · simp only [h1, h2, ↓reduceDIte] at hval
        -- Both `d₁` and `d₂` have `.fst ≠ v`; if `.fst = u`, use `hwalk_u`; else `σ = R.rotation` on their orbit!
        by_cases hu1 : d₁.fst = u
        · exact (hwalk_u d₁ hu1).trans (hwalk_u d₂ (hval.symm.trans hu1)).symm
        · obtain ⟨k, hk⟩ := R.one_vertex_cycle d₁ d₂ hval
          have hpow : ∀ m : ℤ, (σ ^ m) d₁ = (R.rotation ^ m) d₁ := by
            intro m
            have hfst_m : ∀ t : ℤ, ((R.rotation ^ t) d₁).fst = d₁.fst := by
              intro t
              induction t using Int.induction_on with
              | zero => rfl
              | succ n ih =>
                rw [add_comm, zpow_add, Equiv.Perm.mul_apply, zpow_one, R.stays_at_vertex, ih]
              | pred n ih =>
                rw [sub_eq_add_neg, add_comm, zpow_add, Equiv.Perm.mul_apply, zpow_neg_one]
                exact (R.stays_at_vertex_symm _).trans ih
            induction m using Int.induction_on with
            | zero => simp
            | succ n ih =>
              rw [add_comm, zpow_add, Equiv.Perm.mul_apply, zpow_one, ih,
                zpow_add, Equiv.Perm.mul_apply, zpow_one]
              have hna : (R.rotation ^ (n : ℤ)) d₁ ≠ a := fun h =>
                hu1 ((hfst_m n).symm.trans (congrArg (fun z : G.Dart => z.fst) h))
              have hnb : (R.rotation ^ (n : ℤ)) d₁ ≠ b := fun h =>
                h1 ((hfst_m n).symm.trans (congrArg (fun z : G.Dart => z.fst) h))
              change R.rotation (Equiv.swap a b ((R.rotation ^ (n : ℤ)) d₁)) = _
              rw [Equiv.swap_apply_of_ne_of_ne hna hnb]
            | pred n ih =>
              rw [sub_eq_add_neg, add_comm, zpow_add, Equiv.Perm.mul_apply, zpow_neg_one, ih,
                zpow_add, Equiv.Perm.mul_apply, zpow_neg_one]
              apply σ.injective
              have happ1 : σ (σ⁻¹ ((R.rotation ^ (-(n : ℤ))) d₁)) = (R.rotation ^ (-(n : ℤ))) d₁ :=
                Equiv.apply_symm_apply _ _
              have happ2 : R.rotation (R.rotation⁻¹ ((R.rotation ^ (-(n : ℤ))) d₁)) =
                  (R.rotation ^ (-(n : ℤ))) d₁ := Equiv.apply_symm_apply _ _
              rw [happ1]
              have hfst_inv : (R.rotation⁻¹ ((R.rotation ^ (-(n : ℤ))) d₁)).fst = d₁.fst :=
                (R.stays_at_vertex_symm _).trans (hfst_m _)
              have hna : R.rotation⁻¹ ((R.rotation ^ (-(n : ℤ))) d₁) ≠ a := fun h =>
                hu1 (hfst_inv.symm.trans (congrArg (fun z : G.Dart => z.fst) h))
              have hnb : R.rotation⁻¹ ((R.rotation ^ (-(n : ℤ))) d₁) ≠ b := fun h =>
                h1 (hfst_inv.symm.trans (congrArg (fun z : G.Dart => z.fst) h))
              symm
              change R.rotation (Equiv.swap a b _) = _
              rw [Equiv.swap_apply_of_ne_of_ne hna hnb, happ2]
          exact ⟨k, (hpow k).trans hk⟩
  let R' : RotationSystem G' :=
    { rotation := permConj dartEquiv (permRemoveTwo σ hab)
      stays_at_vertex := fun d => by
        change (dartEquiv (permRemoveTwo σ hab (dartEquiv.symm d))).fst = d.fst
        rw [hde_fst, hσ_rot_fst]
        have h := congrArg (fun z : G'.Dart => z.fst) (dartEquiv.apply_symm_apply d)
        rwa [hde_fst] at h
      one_vertex_cycle := fun d₁ d₂ h12 => by
        rw [permConj_sameCycle_iff, permRemoveTwo_sameCycle_iff]
        apply hσ_same
        have h1 := congrArg (fun z : G'.Dart => z.fst) (dartEquiv.apply_symm_apply d₁)
        have h2 := congrArg (fun z : G'.Dart => z.fst) (dartEquiv.apply_symm_apply d₂)
        rw [hde_fst] at h1 h2
        rw [h1, h2, h12] }
  -- Key identity: `R'.nextAroundFace = permConj dartEquiv (permRemoveTwo R.nextAroundFace hab)`!
  have hnext_eq : R'.nextAroundFace = permConj dartEquiv (permRemoveTwo R.nextAroundFace hab) := by
    refine Equiv.ext fun d => ?_
    change dartEquiv ((permRemoveTwo σ hab).symm (dartEquiv.symm d.symm)) =
      dartEquiv (permRemoveTwo R.nextAroundFace hab (dartEquiv.symm d))
    congr 1
    apply Subtype.ext
    rw [permRemoveTwo_symm, permRemoveTwo_apply_val, permRemoveTwo_apply_val]
    set x := (dartEquiv.symm d).1
    have hxa : x ≠ a := (dartEquiv.symm d).2.1
    have hxb : x ≠ b := (dartEquiv.symm d).2.2
    have hdsymm : (dartEquiv.symm d.symm).1 = x.symm := by
      have h1 : d = dartEquiv (dartEquiv.symm d) := (dartEquiv.apply_symm_apply d).symm
      conv_lhs => rw [h1, hde_symm, Equiv.symm_apply_apply]
    rw [hdsymm]
    have hσinv : ∀ z : G.Dart, σ.symm z = Equiv.swap a b (R.rotation.symm z) := fun _ => rfl
    have hφ : ∀ z : G.Dart, R.nextAroundFace z = R.rotation.symm z.symm := fun _ => rfl
    have hφa_ne_a : R.nextAroundFace a ≠ a := R.nextAroundFace_ne_self a
    have hφb_ne_b : R.nextAroundFace b ≠ b := R.nextAroundFace_ne_self b
    have hσinv_x : σ.symm x.symm = Equiv.swap a b (R.nextAroundFace x) := rfl
    have hσinv_a : σ.symm a = Equiv.swap a b (R.nextAroundFace b) := by
      simp [hσinv, hφ, b]
    have hσinv_b : σ.symm b = Equiv.swap a b (R.nextAroundFace a) := by
      simp [hσinv, hφ, b]
    rw [hσinv_x, hσinv_a, hσinv_b]
    by_cases h1 : R.nextAroundFace x = a
    · rw [h1, Equiv.swap_apply_left, if_neg hab.symm, if_pos rfl, if_pos rfl]
      by_cases h2 : R.nextAroundFace a = b
      · rw [h2, Equiv.swap_apply_right, if_pos rfl, if_pos rfl]
        have hba : R.nextAroundFace b ≠ a := fun hba =>
          hxb (R.nextAroundFace.injective (h1.trans hba.symm))
        rw [Equiv.swap_apply_of_ne_of_ne hba hφb_ne_b]
      · rw [if_neg h2, Equiv.swap_apply_of_ne_of_ne hφa_ne_a h2, if_neg hφa_ne_a]
    · by_cases h2 : R.nextAroundFace x = b
      · rw [h2, Equiv.swap_apply_right, if_pos rfl, if_neg hab.symm, if_pos rfl]
        by_cases h3 : R.nextAroundFace b = a
        · rw [h3, Equiv.swap_apply_left, if_pos rfl, if_pos rfl]
          have hab' : R.nextAroundFace a ≠ b := fun hab' =>
            hxa (R.nextAroundFace.injective (h2.trans hab'.symm))
          rw [Equiv.swap_apply_of_ne_of_ne hφa_ne_a hab']
        · rw [if_neg h3, Equiv.swap_apply_of_ne_of_ne h3 hφb_ne_b, if_neg hφb_ne_b]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, if_neg h1, if_neg h2, if_neg h1, if_neg h2]
  -- Now compare `V, E, F, Isolated, Comp` between `G'` and `G`!
  have hV : Fintype.card {x : V // x ≠ v} + 1 = Fintype.card V := by
    let ev : {x : V // x ≠ v} ⊕ Unit ≃ V :=
      { toFun := Sum.elim Subtype.val (fun _ => v)
        invFun := fun x => if hx : x = v then Sum.inr () else Sum.inl ⟨x, hx⟩
        left_inv := fun s => by cases s with | inl x => simp [x.2] | inr z => cases z; simp
        right_inv := fun x => by by_cases hx : x = v <;> simp [hx] }
    simpa using Fintype.card_congr ev
  have hE : Nat.card G'.edgeSet + 1 = Nat.card G.edgeSet := by
    have hdart_G : Fintype.card G.Dart = 2 * Nat.card G.edgeSet := by
      have h1 := G.sum_degrees_eq_twice_card_edges
      have hdd : Fintype.card G.Dart = ∑ w : V, G.degree w := by
        let e : G.Dart ≃ Σ w : V, {z : V // G.Adj w z} :=
          { toFun := fun d => ⟨d.fst, ⟨d.snd, d.adj⟩⟩
            invFun := fun ⟨w, ⟨z, h⟩⟩ => ⟨(w, z), h⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [Fintype.card_congr e, Fintype.card_sigma]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.toFinset_card]; rfl
      rw [hdd, h1]; congr 1
      rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset]; convert Set.toFinset_card G.edgeSet
    have hdart_G' : Fintype.card G'.Dart = 2 * Nat.card G'.edgeSet := by
      have h1 := G'.sum_degrees_eq_twice_card_edges
      have hdd : Fintype.card G'.Dart = ∑ w : {x : V // x ≠ v}, G'.degree w := by
        let e : G'.Dart ≃ Σ w : {x : V // x ≠ v}, {z : {x : V // x ≠ v} // G'.Adj w z} :=
          { toFun := fun d => ⟨d.fst, ⟨d.snd, d.adj⟩⟩
            invFun := fun ⟨w, ⟨z, h⟩⟩ => ⟨(w, z), h⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [Fintype.card_congr e, Fintype.card_sigma]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.toFinset_card]; rfl
      rw [hdd, h1]; congr 1
      rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset]; convert Set.toFinset_card G'.edgeSet
    have hdart_drop : Fintype.card G'.Dart + 2 = Fintype.card G.Dart := by
      rw [← Fintype.card_congr dartEquiv]
      let e2 : {d : G.Dart // d ≠ a ∧ d ≠ b} ⊕ Bool ≃ G.Dart :=
        { toFun := Sum.elim Subtype.val (fun flag => if flag then a else b)
          invFun := fun d =>
            if h1 : d = a then Sum.inr true
            else if h2 : d = b then Sum.inr false
            else Sum.inl ⟨d, h1, h2⟩
          left_inv := fun s => by
            cases s with
            | inl x => simp [x.2.1, x.2.2]
            | inr flag => cases flag <;> simp [hab.symm]
          right_inv := fun d => by
            by_cases h1 : d = a
            · simp [h1]
            · by_cases h2 : d = b
              · simp [h1, h2, hab.symm]
              · simp [h1, h2] }
      simpa using Fintype.card_congr e2
    omega
  -- Check `R'.numberOfFaces = R.numberOfFaces`!
  have htwoCycle_iff : (R.nextAroundFace a = b ∧ R.nextAroundFace b = a) ↔
      G'.IsIsolated ⟨u, huv_ne⟩ := by
    have hsq := R.nextAroundFace_sq_eq_iff a
    constructor
    · rintro ⟨h1, h2⟩
      have hsq_a : R.nextAroundFace (R.nextAroundFace a) = a := by rw [h1, h2]
      obtain ⟨hfix_a, hfix_b⟩ := hsq.mp hsq_a
      intro w hw
      have hval_ne : w.1 ≠ u := fun h => hw.1 (Subtype.ext h.symm)
      have hunique : ∀ (d₀ d' : G.Dart), R.rotation d₀ = d₀ → d'.fst = d₀.fst → d' = d₀ := by
        intro d₀ d' hfix hfst
        obtain ⟨k, hk⟩ := R.one_vertex_cycle d₀ d' hfst.symm
        exact hk.symm.trans (Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix k)
      rcases hw.2 with hadj | ⟨_, hadj⟩ | ⟨h3, _⟩
      · have hd := hunique a ⟨(u, w.1), hadj⟩ hfix_a rfl
        exact w.2 (congrArg (fun z : G.Dart => z.snd) hd)
      · have hd := hunique b ⟨(v, w.1), hadj⟩ hfix_b rfl
        exact hval_ne (congrArg (fun z : G.Dart => z.snd) hd)
      · exact hval_ne h3
    · intro hiso
      have hfix_a : R.rotation a = a := by
        by_contra hne
        have hfst : (R.rotation a).fst = u := R.stays_at_vertex a
        have hne_v : (R.rotation a).snd ≠ v := fun hv =>
          hne (SimpleGraph.Dart.ext _ _ (Prod.ext hfst hv))
        have hadj : G.Adj u (R.rotation a).snd := hfst ▸ (R.rotation a).adj
        exact hiso ⟨(R.rotation a).snd, hne_v⟩ ⟨fun h => G.ne_of_adj hadj (congrArg Subtype.val h),
          Or.inl hadj⟩
      have hfix_b : R.rotation b = b := by
        by_contra hne
        have hfst : (R.rotation b).fst = v := R.stays_at_vertex b
        have hne_u : (R.rotation b).snd ≠ u := fun hu =>
          hne (SimpleGraph.Dart.ext _ _ (Prod.ext hfst hu))
        have hadj : G.Adj v (R.rotation b).snd := hfst ▸ (R.rotation b).adj
        have hne_v : (R.rotation b).snd ≠ v := (G.ne_of_adj hadj).symm
        exact hiso ⟨(R.rotation b).snd, hne_v⟩ ⟨fun h => hne_u (congrArg Subtype.val h).symm,
          Or.inr (Or.inl ⟨rfl, hadj⟩)⟩
      have h1 : R.rotation.symm a = a := by simpa using (congrArg R.rotation.symm hfix_a).symm
      have h2 : R.rotation.symm b = b := by simpa using (congrArg R.rotation.symm hfix_b).symm
      exact ⟨by change R.rotation.symm b = b; exact h2,
        by change R.rotation.symm a = a; exact h1⟩
  have hiso_other : ∀ w : {x : V // x ≠ v}, w.1 ≠ u → (G'.IsIsolated w ↔ G.IsIsolated w.1) := by
    intro w hwu
    constructor
    · intro h z hz
      by_cases hzv : z = v
      · subst hzv
        exact h ⟨u, huv_ne⟩ ⟨fun heq => hwu (congrArg Subtype.val heq), Or.inr (Or.inr ⟨rfl, hz⟩)⟩
      · exact h ⟨z, hzv⟩ ⟨fun heq => G.ne_of_adj hz (congrArg Subtype.val heq), Or.inl hz⟩
    · intro h z hz
      rcases hz.2 with hadj | ⟨h1, _⟩ | ⟨_, hadj⟩
      · exact h z.1 hadj
      · exact hwu h1
      · exact h v hadj
  have hnot_iso_u : ¬ G.IsIsolated u := fun h => h v huv
  have hnot_iso_v : ¬ G.IsIsolated v := fun h => h u huv.symm
  have hiso_card : Nat.card {w : {x : V // x ≠ v} // G'.IsIsolated w} =
      Nat.card {w : V // G.IsIsolated w} + (if G'.IsIsolated ⟨u, huv_ne⟩ then 1 else 0) := by
    let S_old : Finset V := Finset.univ.filter (fun w => G.IsIsolated w)
    let S_new : Finset {x : V // x ≠ v} := Finset.univ.filter (fun w => G'.IsIsolated w)
    have hc1 : Nat.card {w : V // G.IsIsolated w} = S_old.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hc2 : Nat.card {w : {x : V // x ≠ v} // G'.IsIsolated w} = S_new.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hc1, hc2]
    let S_new_val : Finset V := S_new.map (Function.Embedding.subtype _)
    have hcard_map : S_new_val.card = S_new.card := Finset.card_map _
    rw [← hcard_map]
    have hsub : S_old ⊆ S_new_val := by
      intro w hw
      have hwi : G.IsIsolated w := (Finset.mem_filter.mp hw).2
      have hwv : w ≠ v := fun h => hnot_iso_v (h ▸ hwi)
      have hwu : w ≠ u := fun h => hnot_iso_u (h ▸ hwi)
      refine Finset.mem_map.mpr ⟨⟨w, hwv⟩, ?_, rfl⟩
      simp only [S_new, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hiso_other ⟨w, hwv⟩ hwu).mpr hwi
    have hsdiff : S_new_val \ S_old = if G'.IsIsolated ⟨u, huv_ne⟩ then {u} else ∅ := by
      ext w
      simp only [S_new_val, S_new, S_old, Finset.mem_sdiff, Finset.mem_map, Finset.mem_filter,
        Finset.mem_univ, true_and, Function.Embedding.coe_subtype]
      by_cases hwu : w = u
      · subst hwu
        split_ifs with hu_iso
        · simp [hu_iso, hnot_iso_u, huv_ne]
        · simp [hu_iso, hnot_iso_u]
      · split_ifs with hu_iso
        · simp only [Finset.mem_singleton, hwu, iff_false, not_and, not_not]
          rintro ⟨⟨x, hxv⟩, hx, rfl⟩
          exact (hiso_other ⟨x, hxv⟩ hwu).mp hx
        · simp only [Finset.notMem_empty, iff_false, not_and, not_not]
          rintro ⟨⟨x, hxv⟩, hx, rfl⟩
          exact (hiso_other ⟨x, hxv⟩ hwu).mp hx
    have hcs := Finset.card_sdiff_add_card_eq_card hsub
    rw [hsdiff] at hcs
    have hcu : (if G'.IsIsolated ⟨u, huv_ne⟩ then ({u} : Finset V) else ∅).card =
        if G'.IsIsolated ⟨u, huv_ne⟩ then 1 else 0 := by split_ifs <;> simp
    omega
  have hfaces_eq : R'.numberOfFaces = R.numberOfFaces := by
    unfold RotationSystem.numberOfFaces
    have hF' : Nat.card R'.Face = permCycleCount (permRemoveTwo R.nextAroundFace hab) := by
      change permCycleCount R'.nextAroundFace = _
      rw [hnext_eq, permCycleCount_conj]
    have hF : Nat.card R.Face = permCycleCount R.nextAroundFace := rfl
    rw [hF', hF, hiso_card]
    by_cases h2 : R.nextAroundFace a = b ∧ R.nextAroundFace b = a
    · have hc := permCycleCount_removeTwo_of_twoCycle R.nextAroundFace hab h2
      rw [if_pos (htwoCycle_iff.mp h2)]
      omega
    · have hc := permCycleCount_removeTwo_of_not_twoCycle R.nextAroundFace hab h2
      rw [if_neg (R.nextAroundFace_ne_self a), if_neg (R.nextAroundFace_ne_self b)] at hc
      rw [if_neg (fun hi => h2 (htwoCycle_iff.mpr hi))]
      omega
  -- Connected components are in bijection via `mapV`.
  have hC : Nat.card G'.ConnectedComponent = Nat.card G.ConnectedComponent := by
    have hmap_adj : ∀ x y : V, G.Adj x y → G'.Reachable (mapV x) (mapV y) := by
      intro x y hxy
      by_cases h1 : mapV x = mapV y
      · rw [h1]
      · have hxya : (⟨(x, y), hxy⟩ : G.Dart) ≠ a := fun h => by
          have hx : x = u := congrArg (fun d : G.Dart => d.fst) h
          have hy : y = v := congrArg (fun d : G.Dart => d.snd) h
          exact h1 (Subtype.ext (by simp [mapV, hx, hy, huv_ne]))
        have hxyb : (⟨(x, y), hxy⟩ : G.Dart) ≠ b := fun h => by
          have hx : x = v := congrArg (fun d : G.Dart => d.fst) h
          have hy : y = u := congrArg (fun d : G.Dart => d.snd) h
          exact h1 (Subtype.ext (by simp [mapV, hx, hy, huv_ne]))
        exact SimpleGraph.Adj.reachable (hmapV_adj ⟨(x, y), hxy⟩ hxya hxyb)
    have hreach_fwd : ∀ x y : V, G.Reachable x y → G'.Reachable (mapV x) (mapV y) := by
      intro x y ⟨p⟩
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy _ ih => exact (hmap_adj x y hxy).trans ih
    have hreach_bwd : ∀ x y : {z : V // z ≠ v}, G'.Reachable x y → G.Reachable x.1 y.1 := by
      intro x y ⟨p⟩
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy _ ih =>
        have hstep : G.Reachable x.1 y.1 := by
          rcases hxy.2 with h | ⟨hx, hvy⟩ | ⟨hy, hxv⟩
          · exact SimpleGraph.Adj.reachable h
          · rw [hx]; exact (SimpleGraph.Adj.reachable huv).trans (SimpleGraph.Adj.reachable hvy)
          · rw [hy]; exact (SimpleGraph.Adj.reachable hxv).trans (SimpleGraph.Adj.reachable huv.symm)
        exact hstep.trans ih
    let ec : G'.ConnectedComponent ≃ G.ConnectedComponent :=
      { toFun := SimpleGraph.ConnectedComponent.lift (fun x => G.connectedComponentMk x.1)
          (fun x y p _ => SimpleGraph.ConnectedComponent.eq.mpr (hreach_bwd x y p.reachable))
        invFun := SimpleGraph.ConnectedComponent.lift (fun x => G'.connectedComponentMk (mapV x))
          (fun x y p _ => SimpleGraph.ConnectedComponent.eq.mpr (hreach_fwd x y p.reachable))
        left_inv := fun c => c.ind fun x => by
          change G'.connectedComponentMk (mapV x.1) = G'.connectedComponentMk x
          have hx : mapV x.1 = x := Subtype.ext (by simp [mapV, x.2])
          rw [hx]
        right_inv := fun c => c.ind fun x => by
          change G.connectedComponentMk (mapV x).1 = G.connectedComponentMk x
          by_cases hx : x = v
          · subst hx
            simp only [mapV, ↓reduceDIte]
            exact SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable huv)
          · simp [mapV, hx] }
    exact Nat.card_congr ec
  refine ⟨R', h, hhg, ?_⟩
  omega

/-- Contracting ANY edge `s(u, v)` in a finite simple graph preserves `OrientableGenusAtMost G g`. -/
theorem OrientableGenusAtMost.contractEdge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {g : ℕ} (hG : OrientableGenusAtMost G g)
    {u v : V} (huv : G.Adj u v) :
    OrientableGenusAtMost (contractEdgeGraph G u v) g := by
  -- First delete every edge `s(v, w)` where `w` is a common neighbor of `u` and `v`.
  let G₁ : SimpleGraph V :=
    { Adj := fun x y => G.Adj x y ∧ ¬ ((x = v ∧ G.Adj u y) ∨ (y = v ∧ G.Adj u x))
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by tauto⟩⟩
      loopless := ⟨fun _ ⟨h1, _⟩ => G.loopless.irrefl _ h1⟩ }
  have hle : G₁ ≤ G := fun _ _ h => h.1
  have hG₁ : OrientableGenusAtMost G₁ g := hG.mono hle
  have huv₁ : G₁.Adj u v := ⟨huv, by
    rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · exact G.ne_of_adj huv h1
    · exact G.loopless.irrefl u h2⟩
  have hnocom : ∀ w : V, ¬ (G₁.Adj u w ∧ G₁.Adj v w) := fun w ⟨h1, h2⟩ =>
    h2.2 (Or.inl ⟨rfl, h1.1⟩)
  have hcontract_eq : contractEdgeGraph G₁ u v = contractEdgeGraph G u v := by
    ext x y
    simp only [contractEdgeGraph, G₁]
    constructor
    · rintro ⟨hne, h | ⟨hx, hvy⟩ | ⟨hy, hxv⟩⟩
      · exact ⟨hne, Or.inl h.1⟩
      · exact ⟨hne, Or.inr (Or.inl ⟨hx, hvy.1⟩)⟩
      · exact ⟨hne, Or.inr (Or.inr ⟨hy, hxv.1⟩)⟩
    · rintro ⟨hne, h | ⟨hx, hvy⟩ | ⟨hy, hxv⟩⟩
      · exact ⟨hne, Or.inl ⟨h, by rintro (⟨h1, _⟩ | ⟨h2, _⟩); exact x.2 h1; exact y.2 h2⟩⟩
      · by_cases huw : G.Adj u y.1
        · exact ⟨hne, Or.inl ⟨hx ▸ huw, by rintro (⟨h1, _⟩ | ⟨h2, _⟩); exact x.2 h1; exact y.2 h2⟩⟩
        · exact ⟨hne, Or.inr (Or.inl ⟨hx, ⟨hvy, by rintro (⟨_, h2⟩ | ⟨h2, _⟩); exact huw h2; exact y.2 h2⟩⟩)⟩
      · by_cases huw : G.Adj u x.1
        · exact ⟨hne, Or.inl ⟨hy ▸ huw.symm, by rintro (⟨h1, _⟩ | ⟨h2, _⟩); exact x.2 h1; exact y.2 h2⟩⟩
        · exact ⟨hne, Or.inr (Or.inr ⟨hy, ⟨hxv, by rintro (⟨h1, _⟩ | ⟨_, h2⟩); exact x.2 h1; exact huw h2⟩⟩)⟩
  rw [← hcontract_eq]
  exact hG₁.contractEdgeNoCommon huv₁ hnocom

/-- **Full Minor-Closure of `OrientableGenusAtMost`**:
if `OrientableGenusAtMost G g` and `H` is a minor of `G`, then `OrientableGenusAtMost H g`. -/
theorem OrientableGenusAtMost.isGraphMinor.{u_v, u_w} {V : Type u_v} {W : Type u_w}
    [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {g : ℕ}
    (hG : OrientableGenusAtMost G g) (hm : IsGraphMinor H G) :
    OrientableGenusAtMost H g := by
  classical
  -- Strong induction on the total excess size `∑ x : W, ((branch x).toFinset.card - 1)`.
  have haux : ∀ (k : ℕ) (U : Type u_v) [Fintype U] [DecidableEq U]
      (Γ : SimpleGraph U) (branch : W → Set U),
      OrientableGenusAtMost Γ g →
      (Pairwise fun x y => Disjoint (branch x) (branch y)) →
      (∀ x, (Γ.induce (branch x)).Connected) →
      (∀ ⦃x y⦄, H.Adj x y → ∃ u ∈ branch x, ∃ v ∈ branch y, Γ.Adj u v) →
      (∑ x : W, ((branch x).toFinset.card - 1)) = k →
      OrientableGenusAtMost H g := by
    intro k
    induction k with
    | zero =>
      intro U _ _ Γ branch hΓ hdisj hconn hadj h0
      have hcard1 : ∀ x : W, (branch x).toFinset.card = 1 := by
        intro x
        have hpos : 1 ≤ (branch x).toFinset.card := by
          haveI : Nonempty (branch x) := (hconn x).nonempty
          obtain ⟨u, hu⟩ := Set.nonempty_coe_sort.mp ‹Nonempty (branch x)›
          exact Finset.card_pos.mpr ⟨u, Set.mem_toFinset.mpr hu⟩
        have hle0 : (branch x).toFinset.card - 1 = 0 :=
          (Finset.sum_eq_zero_iff.mp h0) x (Finset.mem_univ x)
        omega
      let rep : W → U := fun x =>
        (Finset.card_eq_one.mp (hcard1 x)).choose
      have hrep_eq : ∀ x : W, (branch x).toFinset = {rep x} := fun x =>
        (Finset.card_eq_one.mp (hcard1 x)).choose_spec
      have hrep_mem : ∀ x : W, ∀ u : U, u ∈ branch x ↔ u = rep x := fun x u => by
        rw [← Set.mem_toFinset, hrep_eq x, Finset.mem_singleton]
      have hrep_inj : Function.Injective rep := by
        intro x y hxy
        by_contra hne
        have h1 : rep x ∈ branch x := (hrep_mem x (rep x)).mpr rfl
        have h2 : rep x ∈ branch y := (hrep_mem y (rep x)).mpr hxy
        exact Set.disjoint_left.mp (hdisj hne) h1 h2
      let ι : W ↪ U := ⟨rep, hrep_inj⟩
      have hH_le : H ≤ Γ.comap ι := by
        intro x y hxy
        obtain ⟨u, hu, v, hv, huv⟩ := hadj hxy
        rw [(hrep_mem x u).mp hu, (hrep_mem y v).mp hv] at huv
        exact huv
      exact (hΓ.comap ι).mono hH_le
    | succ k ih =>
      intro U _ _ Γ branch hΓ hdisj hconn hadj hsum
      have hex : ∃ x₀ : W, 2 ≤ (branch x₀).toFinset.card := by
        by_contra hall
        push Not at hall
        have hz : ∑ x : W, ((branch x).toFinset.card - 1) = 0 :=
          Finset.sum_eq_zero fun x _ => by have := hall x; omega
        omega
      obtain ⟨x₀, hx₀⟩ := hex
      -- Pick two distinct vertices in `branch x₀` connected by a `Γ`-edge!
      obtain ⟨u, hu', v₀, hv₀', huv₀_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < (branch x₀).toFinset.card)
      have hu : u ∈ branch x₀ := Set.mem_toFinset.mp hu'
      have hv₀ : v₀ ∈ branch x₀ := Set.mem_toFinset.mp hv₀'
      obtain ⟨p₀⟩ := (hconn x₀).preconnected ⟨u, hu⟩ ⟨v₀, hv₀⟩
      have hex_adj : ∃ v ∈ branch x₀, Γ.Adj u v := by
        cases p₀ with
        | nil => exact absurd rfl huv₀_ne
        | @cons _ w _ huw _ => exact ⟨w.1, w.2, huw⟩
      obtain ⟨v, hv, huv⟩ := hex_adj
      have huv_ne : u ≠ v := Γ.ne_of_adj huv
      -- Contract `s(u, v)` into `{z : U // z ≠ v}`!
      let Γ' := contractEdgeGraph Γ u v
      have hΓ' : OrientableGenusAtMost Γ' g := hΓ.contractEdge huv
      let branch' : W → Set {z : U // z ≠ v} := fun x => {z | z.1 ∈ branch x}
      have hdisj' : Pairwise fun x y => Disjoint (branch' x) (branch' y) := by
        intro x y hxy
        rw [Set.disjoint_left]
        intro z hx hy
        exact Set.disjoint_left.mp (hdisj hxy) hx hy
      have hconn' : ∀ x, (Γ'.induce (branch' x)).Connected := by
        intro x
        by_cases hxx₀ : x = x₀
        · subst hxx₀
          haveI : Nonempty (branch' x) := ⟨⟨⟨u, huv_ne⟩, hu⟩⟩
          refine SimpleGraph.Connected.mk fun a b => ?_
          obtain ⟨q⟩ := (hconn x).preconnected ⟨a.1.1, a.2⟩ ⟨b.1.1, b.2⟩
          let mapB : branch x → branch' x := fun w =>
            if hw : w.1 = v then ⟨⟨u, huv_ne⟩, hu⟩ else ⟨⟨w.1, hw⟩, w.2⟩
          have hlift : ∀ {p₁ p₂ : branch x} (q : (Γ.induce (branch x)).Walk p₁ p₂),
              (Γ'.induce (branch' x)).Reachable (mapB p₁) (mapB p₂) := by
            intro p₁ p₂ q
            induction q with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons p₁ p₂ p₃ h12 _ ihq =>
              have hstep : (Γ'.induce (branch' x)).Reachable (mapB p₁) (mapB p₂) := by
                by_cases heq : mapB p₁ = mapB p₂
                · rw [heq]
                · refine SimpleGraph.Adj.reachable ⟨fun h => heq (Subtype.ext h), ?_⟩
                  dsimp only [mapB]
                  by_cases h1 : p₁.1 = v <;> by_cases h2 : p₂.1 = v
                  · exact absurd (h1.trans h2.symm) (Γ.ne_of_adj h12)
                  · simp only [h1, h2, ↓reduceDIte]
                    exact Or.inr (Or.inl ⟨rfl, h1 ▸ h12⟩)
                  · simp only [h1, h2, ↓reduceDIte]
                    exact Or.inr (Or.inr ⟨rfl, h2 ▸ h12⟩)
                  · simp only [h1, h2, ↓reduceDIte]
                    exact Or.inl h12
              exact hstep.trans ihq
          have ha : mapB ⟨a.1.1, a.2⟩ = a := by
            apply Subtype.ext; apply Subtype.ext; simp [mapB, a.1.2]
          have hb : mapB ⟨b.1.1, b.2⟩ = b := by
            apply Subtype.ext; apply Subtype.ext; simp [mapB, b.1.2]
          rw [← ha, ← hb]
          exact hlift q
        · have hv_not : v ∉ branch x := fun h => Set.disjoint_left.mp (hdisj hxx₀) h hv
          haveI : Nonempty (branch x) := (hconn x).nonempty
          obtain ⟨w₀, hw₀⟩ := Set.nonempty_coe_sort.mp ‹Nonempty (branch x)›
          haveI : Nonempty (branch' x) := ⟨⟨⟨w₀, fun h => hv_not (h ▸ hw₀)⟩, hw₀⟩⟩
          refine SimpleGraph.Connected.mk fun a b => ?_
          obtain ⟨q⟩ := (hconn x).preconnected ⟨a.1.1, a.2⟩ ⟨b.1.1, b.2⟩
          let f : (Γ.induce (branch x)) →g (Γ'.induce (branch' x)) :=
            { toFun := fun w => ⟨⟨w.1, fun h => hv_not (h ▸ w.2)⟩, w.2⟩
              map_rel' := fun {p₁ p₂} h12 =>
                ⟨fun h => Γ.ne_of_adj h12 (congrArg (fun z : {z : U // z ≠ v} => z.1) h),
                  Or.inl h12⟩ }
          have hwalk := q.map f
          exact ⟨hwalk⟩
      have hadj' : ∀ ⦃x y⦄, H.Adj x y → ∃ a ∈ branch' x, ∃ b ∈ branch' y, Γ'.Adj a b := by
        intro x y hxy
        obtain ⟨p, hp, q, hq, hpq⟩ := hadj hxy
        have hxy_ne : x ≠ y := H.ne_of_adj hxy
        by_cases hpv : p = v
        · have hxx₀ : x = x₀ := by
            by_contra hne
            exact Set.disjoint_left.mp (hdisj hne) hp (hpv ▸ hv)
          subst hxx₀
          have hqv : q ≠ v := fun h => Set.disjoint_left.mp (hdisj hxy_ne) hp (hpv.trans h.symm ▸ hq)
          have hqu : q ≠ u := fun h => Set.disjoint_left.mp (hdisj hxy_ne) hu (h ▸ hq)
          exact ⟨⟨u, huv_ne⟩, hu, ⟨q, hqv⟩, hq,
            ⟨fun h => hqu (congrArg Subtype.val h).symm, Or.inr (Or.inl ⟨rfl, hpv ▸ hpq⟩)⟩⟩
        · by_cases hqv : q = v
          · have hyx₀ : y = x₀ := by
              by_contra hne
              exact Set.disjoint_left.mp (hdisj hne) hq (hqv ▸ hv)
            subst hyx₀
            have hpu : p ≠ u := fun h => Set.disjoint_left.mp (hdisj hxy_ne) (h ▸ hp) hu
            exact ⟨⟨p, hpv⟩, hp, ⟨u, huv_ne⟩, hu,
              ⟨fun h => hpu (congrArg Subtype.val h), Or.inr (Or.inr ⟨rfl, hqv ▸ hpq⟩)⟩⟩
          · exact ⟨⟨p, hpv⟩, hp, ⟨q, hqv⟩, hq,
              ⟨fun h => Γ.ne_of_adj hpq (congrArg Subtype.val h), Or.inl hpq⟩⟩
      -- Show the total excess drops by exactly `1`!
      have hcard_x₀ : (branch' x₀).toFinset.card + 1 = (branch x₀).toFinset.card := by
        have hmap : (branch' x₀).toFinset.map (Function.Embedding.subtype _) =
            (branch x₀).toFinset.erase v := by
          ext z
          simp only [branch', Finset.mem_map, Set.mem_toFinset, Set.mem_setOf_eq,
            Function.Embedding.coe_subtype, Finset.mem_erase]
          constructor
          · rintro ⟨⟨z', hz'⟩, hmem, rfl⟩; exact ⟨hz', hmem⟩
          · rintro ⟨hz, hmem⟩; exact ⟨⟨z, hz⟩, hmem, rfl⟩
        have h1 : ((branch' x₀).toFinset.map (Function.Embedding.subtype _)).card =
            (branch' x₀).toFinset.card := Finset.card_map _
        rw [← h1, hmap]
        exact Finset.card_erase_add_one (Set.mem_toFinset.mpr hv)
      have hcard_other : ∀ x : W, x ≠ x₀ → (branch' x).toFinset.card = (branch x).toFinset.card := by
        intro x hne
        have hv_not : v ∉ branch x := fun h => Set.disjoint_left.mp (hdisj hne) h hv
        have hmap : (branch' x).toFinset.map (Function.Embedding.subtype _) = (branch x).toFinset := by
          ext z
          simp only [branch', Finset.mem_map, Set.mem_toFinset, Set.mem_setOf_eq,
            Function.Embedding.coe_subtype]
          constructor
          · rintro ⟨⟨z', _⟩, hmem, rfl⟩; exact hmem
          · intro hmem; exact ⟨⟨z, fun h => hv_not (h ▸ hmem)⟩, hmem, rfl⟩
        rw [← Finset.card_map (Function.Embedding.subtype _), hmap]
      have hsum' : ∑ x : W, ((branch' x).toFinset.card - 1) = k := by
        have hdiff : ∑ x : W, ((branch' x).toFinset.card - 1) + 1 =
            ∑ x : W, ((branch x).toFinset.card - 1) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
          have hrest : ∑ x ∈ Finset.univ.erase x₀, ((branch' x).toFinset.card - 1) =
              ∑ x ∈ Finset.univ.erase x₀, ((branch x).toFinset.card - 1) :=
            Finset.sum_congr rfl fun x hx => by
              rw [hcard_other x (Finset.ne_of_mem_erase hx)]
          rw [hrest]
          omega
        omega
      exact ih {z : U // z ≠ v} Γ' branch' hΓ' hdisj' hconn' hadj' hsum'
  obtain ⟨branch, hdisj, hconn, hadj⟩ := hm
  exact haux (∑ x : W, ((branch x).toFinset.card - 1)) V G branch hG hdisj hconn hadj rfl

end MinorClosure

/-! ## 4. Wagner / Ringel–Youngs Forbidden Clique Minors and Unconditional Planar & Bounded-Genus Theorems -/

/-- Forbidden complete-graph minor size for orientable genus `g`:
`5` for planar graphs (`g = 0`) and `4 ⌊√g⌋ + 8` for `g ≥ 1`. -/
def genusForbiddenClique (g : ℕ) : ℕ :=
  if g = 0 then 5 else 4 * Nat.sqrt g + 8

/-- `K_{genusForbiddenClique g}` cannot be embedded in an orientable surface of genus `≤ g`. -/
theorem not_orientableGenusAtMost_completeGraph (g : ℕ) :
    ¬ OrientableGenusAtMost (SimpleGraph.completeGraph (Fin (genusForbiddenClique g))) g := by
  classical
  intro hG
  set h := genusForbiddenClique g
  have hh3 : 3 ≤ h := by
    dsimp only [h, genusForbiddenClique]
    split_ifs <;> omega
  have hconn : (SimpleGraph.completeGraph (Fin h)).Connected := by
    haveI : Nonempty (Fin h) := ⟨⟨0, by omega⟩⟩
    refine SimpleGraph.Connected.mk fun a b => ?_
    by_cases hab : a = b
    · subst hab; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable hab
  have hedge := orientableGenusAtMost_edgeSet_card_le_connected hconn (by simpa using hh3) hG
  rw [Fintype.card_fin] at hedge
  have h2E : 2 * Nat.card (SimpleGraph.completeGraph (Fin h)).edgeSet = h * (h - 1) := by
    have hsum := (SimpleGraph.completeGraph (Fin h)).sum_degrees_eq_twice_card_edges
    have hdeg : ∀ v : Fin h, (SimpleGraph.completeGraph (Fin h)).degree v = h - 1 := fun v => by
      have hcard : ((SimpleGraph.completeGraph (Fin h)).neighborFinset v).card =
          (Finset.univ.erase v).card := by
        congr 1
        ext u
        simp [SimpleGraph.mem_neighborFinset, ne_comm]
      rw [SimpleGraph.degree, hcard, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, Fintype.card_fin]
    have hcard_eq : (SimpleGraph.completeGraph (Fin h)).edgeFinset.card =
        Nat.card (SimpleGraph.completeGraph (Fin h)).edgeSet := by
      rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset]
      convert Set.toFinset_card (SimpleGraph.completeGraph (Fin h)).edgeSet
    rw [← hcard_eq, ← hsum]
    simp [hdeg]
  by_cases hg0 : g = 0
  · subst hg0
    have hh5 : h = 5 := by simp [h, genusForbiddenClique]
    rw [hh5] at hedge h2E
    omega
  · have hh_eq : h = 4 * Nat.sqrt g + 8 := by simp [h, genusForbiddenClique, hg0]
    set s := Nat.sqrt g
    have hgs : g < (s + 1) * (s + 1) := Nat.lt_succ_sqrt g
    rw [hh_eq] at hedge h2E
    rw [show 4 * s + 8 - 1 = 4 * s + 7 by omega] at h2E
    nlinarith

/-- **Wagner's `K_5` Theorem (Half)**: every planar graph (`OrientableGenusAtMost G 0`) is
`K_5`-minor-free. -/
theorem isPlanar_isK5MinorFree {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsPlanar G) : IsKhMinorFree G 5 := by
  intro hm
  exact not_orientableGenusAtMost_completeGraph 0 (hG.isGraphMinor hm)

/-- **Ringel–Youngs / Heawood Forbidden-Minor Bound**: every graph of orientable genus at
most `g` is `K_{genusForbiddenClique g}`-minor-free. -/
theorem orientableGenusAtMost_isKhMinorFree {V : Type*} [Fintype V] {G : SimpleGraph V}
    {g : ℕ} (hG : OrientableGenusAtMost G g) :
    IsKhMinorFree G (genusForbiddenClique g) := by
  intro hm
  exact not_orientableGenusAtMost_completeGraph g (hG.isGraphMinor hm)

/-- Monotonicity of `HasMinorClosedCostWeightedSeparator` in the separator parameter `C_sep`. -/
theorem HasMinorClosedCostWeightedSeparator.mono {n : ℕ} {Γ : SimpleGraph (Fin n)}
    {C₁ C₂ : ℝ} (hC : C₁ ≤ C₂) (hsep : HasMinorClosedCostWeightedSeparator Γ C₁) :
    HasMinorClosedCostWeightedSeparator Γ C₂ := by
  intro k m ι Γ' hq U β γ hβ hγ
  obtain ⟨Z, hZU, hbal, hcost⟩ := hsep k m ι Γ' hq U β γ hβ hγ
  refine ⟨Z, hZU, hbal, hcost.trans ?_⟩
  exact mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)

/-- Every planar graph on `Fin n` satisfies `HasMinorClosedCostWeightedSeparator Γ 1000`. -/
theorem isPlanar_hasMinorClosedCostWeightedSeparator {n : ℕ} {Γ : SimpleGraph (Fin n)}
    (hΓ : IsPlanar Γ) :
    HasMinorClosedCostWeightedSeparator Γ 1000 := by
  have h := isKhMinorFree_hasMinorClosedCostWeightedSeparator (isPlanar_isK5MinorFree hΓ)
  simpa [show (200 : ℝ) * (5 : ℝ) = 1000 by norm_num] using h

/-- Every graph on `Fin n` of orientable genus at most `g` (`1 ≤ g`) satisfies
`HasMinorClosedCostWeightedSeparator Γ (2400 * √g)`. -/
theorem orientableGenusAtMost_hasMinorClosedCostWeightedSeparator {n : ℕ}
    {Γ : SimpleGraph (Fin n)} {g : ℕ} (hg1 : 1 ≤ g) (hΓ : OrientableGenusAtMost Γ g) :
    HasMinorClosedCostWeightedSeparator Γ (2400 * Real.sqrt (g : ℝ)) := by
  have hfree := orientableGenusAtMost_isKhMinorFree hΓ
  have hsep := isKhMinorFree_hasMinorClosedCostWeightedSeparator hfree
  have hg_ne0 : g ≠ 0 := by omega
  have hcl : genusForbiddenClique g = 4 * Nat.sqrt g + 8 := by
    simp [genusForbiddenClique, hg_ne0]
  have hsqrt_le : (Nat.sqrt g : ℝ) ≤ Real.sqrt (g : ℝ) := by
    have hnat : Nat.sqrt g * Nat.sqrt g ≤ g := Nat.sqrt_le g
    have hreal : (Nat.sqrt g : ℝ) ^ 2 ≤ (g : ℝ) := by
      rw [sq]
      exact_mod_cast hnat
    have h1 := Real.sqrt_le_sqrt hreal
    rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at h1
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (g : ℝ) := by
    have hg_r : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg1
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hg_r
  have hC_le : 200 * (genusForbiddenClique g : ℝ) ≤ 2400 * Real.sqrt (g : ℝ) := by
    rw [hcl]
    push_cast
    linarith
  exact hsep.mono hC_le

/-! ## 5. Exact Zero-Log Bounded-Genus Reweighted Eigenvalue via Pointwise-Norm SDP & Leaf Constellations -/

section ExactGenusSpectral

/-- Bridge from our combinatorial `OrientableGenusAtMost` to the identical `SdpBounds` definition. -/
theorem orientableGenusAtMost_to_sdpBounds {V : Type} [Fintype V]
    {G : SimpleGraph V} {g : ℕ} (hG : OrientableGenusAtMost G g) :
    SdpBounds.OrientableGenusAtMost G g := by
  obtain ⟨R, h, hhg, heuler⟩ := hG
  let R' : SdpBounds.RotationSystem G :=
    { rotation := R.rotation
      stays_at_vertex := R.stays_at_vertex
      one_vertex_cycle := R.one_vertex_cycle }
  exact ⟨R', h, hhg, heuler⟩

/-- Graph obtained from `G` by attaching a single pendant leaf `none` adjacent only to `some v₀`. -/
def addPendantLeaf {V : Type*} (G : SimpleGraph V) (v₀ : V) : SimpleGraph (Option V) where
  Adj x y := match x, y with
    | some u, some v => G.Adj u v
    | none, some v => v = v₀
    | some u, none => u = v₀
    | none, none => False
  symm := ⟨by
    rintro (_ | u) (_ | v) h
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (_ | v) h
    · exact h
    · exact G.ne_of_adj h rfl⟩

/-- Attaching a single pendant leaf `none` to `some v₀` preserves `OrientableGenusAtMost _ g`:
`ΔV = +1`, `ΔE = +1`, `ΔF = 0`, `ΔC = 0`. -/
theorem OrientableGenusAtMost.addPendantLeaf {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {g : ℕ} (v₀ : V) (hG : OrientableGenusAtMost G g) :
    OrientableGenusAtMost (Math.addPendantLeaf G v₀) g := by
  classical
  obtain ⟨R, h, hhg, heuler⟩ := hG
  set G' := Math.addPendantLeaf G v₀
  haveI : Fintype G.Dart := Fintype.ofFinite _
  haveI : Fintype G'.Dart := Fintype.ofFinite _
  let d₀ : G'.Dart := ⟨(some v₀, none), rfl⟩
  let d₁ : G'.Dart := ⟨(none, some v₀), rfl⟩
  have hd₀₁ : d₀ ≠ d₁ := by
    intro hEq
    have := congrArg (fun d : G'.Dart => d.fst) hEq
    simp [d₀, d₁] at this
  have hd₀_symm : d₀.symm = d₁ := rfl
  have hd₁_symm : d₁.symm = d₀ := rfl
  let liftDart : G.Dart → G'.Dart := fun d => ⟨(some d.fst, some d.snd), d.adj⟩
  have hlift_inj : Function.Injective liftDart := by
    intro a b hab
    apply SimpleGraph.Dart.ext
    have h1 := congrArg (fun d : G'.Dart => d.fst) hab
    have h2 := congrArg (fun d : G'.Dart => d.snd) hab
    exact Prod.ext (Option.some_injective _ h1) (Option.some_injective _ h2)
  have hlift_ne_d₀ : ∀ d : G.Dart, liftDart d ≠ d₀ := fun d hEq => by
    have := congrArg (fun d : G'.Dart => d.snd) hEq
    simp [liftDart, d₀] at this
  have hlift_ne_d₁ : ∀ d : G.Dart, liftDart d ≠ d₁ := fun d hEq => by
    have := congrArg (fun d : G'.Dart => d.fst) hEq
    simp [liftDart, d₁] at this
  have hlift_symm : ∀ d : G.Dart, (liftDart d).symm = liftDart d.symm := fun _ => rfl
  -- Equivalence `G.Dart ≃ {x : {d : G'.Dart // d ≠ d₁} // x.1 ≠ d₀}` for `permRemoveOne` twice.
  let unliftDart : ∀ d : G'.Dart, d ≠ d₁ → d ≠ d₀ → G.Dart := fun d h1 h0 => by
    rcases d with ⟨⟨x, y⟩, hadj⟩
    cases x with
    | none =>
      cases y with
      | none => exact False.elim hadj
      | some v =>
        have hv : v = v₀ := hadj
        subst hv
        exact False.elim (h1 (SimpleGraph.Dart.ext _ _ rfl))
    | some u =>
      cases y with
      | none =>
        have hu : u = v₀ := hadj
        subst hu
        exact False.elim (h0 (SimpleGraph.Dart.ext _ _ rfl))
      | some v => exact ⟨(u, v), hadj⟩
  have hlift_unlift : ∀ (d : G'.Dart) (h1 : d ≠ d₁) (h0 : d ≠ d₀),
      liftDart (unliftDart d h1 h0) = d := by
    rintro ⟨⟨x, y⟩, hadj⟩ h1 h0
    cases x with
    | none =>
      cases y with
      | none => exact False.elim hadj
      | some v =>
        have hv : v = v₀ := hadj
        subst hv
        exact False.elim (h1 (SimpleGraph.Dart.ext _ _ rfl))
    | some u =>
      cases y with
      | none =>
        have hu : u = v₀ := hadj
        subst hu
        exact False.elim (h0 (SimpleGraph.Dart.ext _ _ rfl))
      | some v => rfl
  have hunlift_lift : ∀ d : G.Dart,
      unliftDart (liftDart d) (hlift_ne_d₁ d) (hlift_ne_d₀ d) = d := fun d => by
    cases d; rfl
  let d₀Sub : {d : G'.Dart // d ≠ d₁} := ⟨d₀, hd₀₁⟩
  let dartRestEquiv : G.Dart ≃ {x : {d : G'.Dart // d ≠ d₁} // x ≠ d₀Sub} :=
    { toFun := fun d => ⟨⟨liftDart d, hlift_ne_d₁ d⟩, fun hEq =>
        hlift_ne_d₀ d (congrArg Subtype.val hEq)⟩
      invFun := fun x => unliftDart x.1.1 x.1.2 (fun hEq => x.2 (Subtype.ext hEq))
      left_inv := fun d => hunlift_lift d
      right_inv := fun x => Subtype.ext (Subtype.ext (hlift_unlift x.1.1 x.1.2 _)) }
  -- Base lifted rotation `rot₀` that fixes `d₀, d₁` and lifts `R.rotation` on `G.Dart`.
  let rot₀ : Equiv.Perm G'.Dart :=
    { toFun := fun d =>
        if h1 : d = d₁ then d₁
        else if h0 : d = d₀ then d₀
        else liftDart (R.rotation (unliftDart d h1 h0))
      invFun := fun d =>
        if h1 : d = d₁ then d₁
        else if h0 : d = d₀ then d₀
        else liftDart (R.rotation.symm (unliftDart d h1 h0))
      left_inv := fun d => by
        by_cases h1 : d = d₁
        · subst h1; simp
        · by_cases h0 : d = d₀
          · subst h0; simp [hd₀₁]
          · simp only [h1, h0, ↓reduceDIte, hlift_ne_d₁, hlift_ne_d₀, hunlift_lift,
              Equiv.symm_apply_apply, hlift_unlift]
      right_inv := fun d => by
        by_cases h1 : d = d₁
        · subst h1; simp
        · by_cases h0 : d = d₀
          · subst h0; simp [hd₀₁]
          · simp only [h1, h0, ↓reduceDIte, hlift_ne_d₁, hlift_ne_d₀, hunlift_lift,
              Equiv.apply_symm_apply, hlift_unlift] }
  have hrot₀_d₀ : rot₀ d₀ = d₀ := by simp [rot₀, hd₀₁]
  have hrot₀_d₁ : rot₀ d₁ = d₁ := by simp [rot₀]
  have hrot₀_lift : ∀ d : G.Dart, rot₀ (liftDart d) = liftDart (R.rotation d) := fun d => by
    simp [rot₀, hlift_ne_d₁ d, hlift_ne_d₀ d, hunlift_lift]
  have hrot₀_symm_d₀ : rot₀.symm d₀ = d₀ := by simp [rot₀, hd₀₁]
  have hrot₀_symm_d₁ : rot₀.symm d₁ = d₁ := by simp [rot₀]
  have hrot₀_symm_lift : ∀ d : G.Dart, rot₀.symm (liftDart d) = liftDart (R.rotation.symm d) :=
    fun d => by simp [rot₀, hlift_ne_d₁ d, hlift_ne_d₀ d, hunlift_lift]
  -- Vertex, edge, and connected-component counts (shared by both cases).
  have hV : Fintype.card (Option V) = Fintype.card V + 1 := Fintype.card_option
  have hE : Nat.card G'.edgeSet = Nat.card G.edgeSet + 1 := by
    let fEdge : Option G.edgeSet → G'.edgeSet := fun o =>
      match o with
      | none => ⟨s(some v₀, none), rfl⟩
      | some ⟨s, hs⟩ => ⟨Sym2.map some s, by
          induction s using Sym2.ind with
          | _ u v => exact hs⟩
    have hf_inj : Function.Injective fEdge := by
      rintro (_ | ⟨s₁, hs₁⟩) (_ | ⟨s₂, hs₂⟩) hEq
      · rfl
      · exfalso
        have hval := congrArg Subtype.val hEq
        dsimp only [fEdge] at hval
        induction s₂ using Sym2.ind with
        | _ u v =>
          have hmem : (none : Option V) ∈ Sym2.map some s(u, v) := by
            rw [← hval]; simp
          simp [Sym2.map_pair_eq] at hmem
      · exfalso
        have hval := congrArg Subtype.val hEq
        dsimp only [fEdge] at hval
        induction s₁ using Sym2.ind with
        | _ u v =>
          have hmem : (none : Option V) ∈ Sym2.map some s(u, v) := by
            rw [hval]; simp
          simp [Sym2.map_pair_eq] at hmem
      · congr 1
        apply Subtype.ext
        have hval := congrArg Subtype.val hEq
        exact Sym2.map.injective (Option.some_injective V) hval
    have hf_surj : Function.Surjective fEdge := by
      rintro ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ x y =>
        cases x with
        | none =>
          cases y with
          | none => exact False.elim hs
          | some v =>
            have hv : v = v₀ := hs
            subst hv
            exact ⟨none, Subtype.ext Sym2.eq_swap⟩
        | some u =>
          cases y with
          | none =>
            have hu : u = v₀ := hs
            subst hu
            exact ⟨none, rfl⟩
          | some v =>
            exact ⟨some ⟨s(u, v), hs⟩, rfl⟩
    have hcard := Nat.card_congr (Equiv.ofBijective fEdge ⟨hf_inj, hf_surj⟩)
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card] at hcard
    exact hcard.symm
  have hC : Nat.card G'.ConnectedComponent = Nat.card G.ConnectedComponent := by
    have hreach_iff : ∀ u v : V, G'.Reachable (some u) (some v) ↔ G.Reachable u v := by
      intro u v
      constructor
      · intro hr
        obtain ⟨p⟩ := hr
        -- Eliminate any visits to `none` since `none`'s only neighbor is `some v₀`.
        have haux : ∀ (x y : Option V) (w : G'.Walk x y),
            G.Reachable (x.getD v₀) (y.getD v₀) := by
          intro x y w
          induction w with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons a b c hab _ ih =>
            have hstep : G.Reachable (a.getD v₀) (b.getD v₀) := by
              cases a with
              | none =>
                cases b with
                | none => exact False.elim hab
                | some vb =>
                  have hvb : vb = v₀ := hab
                  subst hvb
                  exact SimpleGraph.Reachable.refl _
              | some va =>
                cases b with
                | none =>
                  have hva : va = v₀ := hab
                  subst hva
                  exact SimpleGraph.Reachable.refl _
                | some vb => exact SimpleGraph.Adj.reachable hab
            exact hstep.trans ih
        exact haux (some u) (some v) p
      · intro hr
        obtain ⟨p⟩ := hr
        exact ⟨p.map ⟨some, fun h => h⟩⟩
    let eComp : G.ConnectedComponent ≃ G'.ConnectedComponent :=
      { toFun := Quot.lift (fun v => G'.connectedComponentMk (some v)) (fun u v huv =>
          SimpleGraph.ConnectedComponent.sound ((hreach_iff u v).mpr huv))
        invFun := Quot.lift (fun x => G.connectedComponentMk (x.getD v₀)) (fun x y hxy => by
          apply SimpleGraph.ConnectedComponent.sound
          have hxn : ∀ z : Option V, G'.Reachable z (some (z.getD v₀)) := by
            intro z
            cases z with
            | none => exact SimpleGraph.Adj.reachable rfl
            | some u => exact SimpleGraph.Reachable.refl _
          exact (hreach_iff _ _).mp ((hxn x).symm.trans (hxy.trans (hxn y))))
        left_inv := fun c => c.ind fun v => rfl
        right_inv := fun c => c.ind fun x => by
          cases x with
          | none =>
            exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable rfl)
          | some u => rfl }
    exact (Nat.card_congr eComp).symm
  -- Split on whether `v₀` is isolated in `G`.
  by_cases hiso : G.IsIsolated v₀
  · -- Case 1: `v₀` is isolated in `G`.
    let R' : RotationSystem G' :=
      { rotation := rot₀
        stays_at_vertex := fun d => by
          by_cases h1 : d = d₁
          · subst h1; simp [hrot₀_d₁]
          · by_cases h0 : d = d₀
            · subst h0; simp [hrot₀_d₀]
            · rw [← hlift_unlift d h1 h0, hrot₀_lift]
              exact congrArg some (R.stays_at_vertex _)
        one_vertex_cycle := fun a b hab => by
          by_cases ha1 : a = d₁
          · subst ha1
            have hb1 : b = d₁ := by
              rcases b with ⟨⟨x, y⟩, hadj⟩
              have hx : x = none := hab.symm
              subst hx
              cases y with
              | none => exact False.elim hadj
              | some v =>
                have hv : v = v₀ := hadj
                subst hv
                rfl
            subst hb1; exact Equiv.Perm.SameCycle.refl _ _
          · by_cases ha0 : a = d₀
            · subst ha0
              have hb0 : b = d₀ := by
                rcases b with ⟨⟨x, y⟩, hadj⟩
                have hx : x = some v₀ := hab.symm
                subst hx
                cases y with
                | none => rfl
                | some v => exact False.elim (hiso v hadj)
              subst hb0; exact Equiv.Perm.SameCycle.refl _ _
            · have hb1 : b ≠ d₁ := fun hb1 => by
                subst hb1
                have ha_fst : a.fst = none := hab
                rcases a with ⟨⟨x, y⟩, hadj⟩
                dsimp at ha_fst; subst ha_fst
                cases y with
                | none => exact False.elim hadj
                | some v =>
                  have hv : v = v₀ := hadj
                  subst hv
                  exact ha1 rfl
              have hb0 : b ≠ d₀ := fun hb0 => by
                subst hb0
                rw [← hlift_unlift a ha1 ha0] at hab
                have hv0 : (unliftDart a ha1 ha0).fst = v₀ := Option.some_injective _ hab
                exact hiso (unliftDart a ha1 ha0).snd (hv0 ▸ (unliftDart a ha1 ha0).adj)
              rw [← hlift_unlift a ha1 ha0, ← hlift_unlift b hb1 hb0] at hab ⊢
              have hfst : (unliftDart a ha1 ha0).fst = (unliftDart b hb1 hb0).fst :=
                Option.some_injective _ hab
              obtain ⟨k, hk⟩ := R.one_vertex_cycle _ _ hfst
              refine ⟨k, ?_⟩
              have hpow : ∀ (m : ℤ) (d : G.Dart),
                  (rot₀ ^ m) (liftDart d) = liftDart ((R.rotation ^ m) d) := by
                intro m
                refine Int.induction_on m (fun d => by simp) ?_ ?_
                · intro n ih d
                  rw [zpow_add_one, Equiv.Perm.mul_apply, hrot₀_lift, ih,
                    ← Equiv.Perm.mul_apply, ← zpow_add_one]
                · intro n ih d
                  rw [zpow_sub_one, Equiv.Perm.mul_apply]
                  change (rot₀ ^ (-(n : ℤ))) (rot₀.symm (liftDart d)) = _
                  rw [hrot₀_symm_lift, ih]
                  change liftDart ((R.rotation ^ (-(n : ℤ))) (R.rotation⁻¹ d)) = _
                  rw [← Equiv.Perm.mul_apply, ← zpow_sub_one]
              rw [hpow, hk] }
    have hnext_d₀ : R'.nextAroundFace d₀ = d₁ := by
      change rot₀.symm d₀.symm = d₁
      rw [hd₀_symm, hrot₀_symm_d₁]
    have hnext_d₁ : R'.nextAroundFace d₁ = d₀ := by
      change rot₀.symm d₁.symm = d₀
      rw [hd₁_symm, hrot₀_symm_d₀]
    have hnext_lift : ∀ d : G.Dart, R'.nextAroundFace (liftDart d) = liftDart (R.nextAroundFace d) :=
      fun d => by
        change rot₀.symm (liftDart d).symm = liftDart (R.rotation.symm d.symm)
        rw [hlift_symm, hrot₀_symm_lift]
    -- Face count: `{d₀, d₁}` is one new 2-cycle, so `Nat.card R'.Face = Nat.card R.Face + 1`.
    have hFace : Nat.card R'.Face = Nat.card R.Face + 1 := by
      set σ₁ := permRemoveOne R'.nextAroundFace d₁
      have hc1 : permCycleCount σ₁ = permCycleCount R'.nextAroundFace := by
        have h := permCycleCount_removeOne R'.nextAroundFace d₁
        rw [hnext_d₁, if_neg hd₀₁, add_zero] at h
        exact h
      have hσ₁_d₀ : σ₁ d₀Sub = d₀Sub := by
        apply Subtype.ext
        rw [permRemoveOne_apply_val]
        simp [d₀Sub, hnext_d₀, hnext_d₁]
      set σ₂ := permRemoveOne σ₁ d₀Sub
      have hc2 : permCycleCount σ₂ + 1 = permCycleCount σ₁ := by
        have h := permCycleCount_removeOne σ₁ d₀Sub
        rwa [if_pos hσ₁_d₀] at h
      have hconj : σ₂ = permConj dartRestEquiv R.nextAroundFace := by
        refine Equiv.ext fun x => ?_
        obtain ⟨d, rfl⟩ := dartRestEquiv.surjective x
        apply Subtype.ext; apply Subtype.ext
        rw [permRemoveOne_apply_val]
        have hσ₁_val : (σ₁ (dartRestEquiv d).1).1 = liftDart (R.nextAroundFace d) := by
          rw [permRemoveOne_apply_val]
          change (if R'.nextAroundFace (liftDart d) = d₁ then _ else R'.nextAroundFace (liftDart d)) = _
          rw [hnext_lift, if_neg (hlift_ne_d₁ _)]
        have hne : σ₁ (dartRestEquiv d).1 ≠ d₀Sub := fun hEq =>
          hlift_ne_d₀ (R.nextAroundFace d) (hσ₁_val.symm.trans (congrArg Subtype.val hEq))
        rw [if_neg hne, hσ₁_val]
        change liftDart (R.nextAroundFace d) =
          (dartRestEquiv (R.nextAroundFace (dartRestEquiv.symm (dartRestEquiv d)))).1.1
        rw [Equiv.symm_apply_apply]
        rfl
      have hc3 : permCycleCount σ₂ = permCycleCount R.nextAroundFace := by
        rw [hconj, permCycleCount_conj]
      change permCycleCount R'.nextAroundFace = permCycleCount R.nextAroundFace + 1
      omega
    -- Isolated vertices drop by 1 (since `v₀` ceases to be isolated and `none` is not isolated).
    have hIso : Nat.card {x : Option V // G'.IsIsolated x} + 1 =
        Nat.card {v : V // G.IsIsolated v} := by
      let eIso : Option {x : Option V // G'.IsIsolated x} ≃ {v : V // G.IsIsolated v} :=
        { toFun := fun o => match o with
            | none => ⟨v₀, hiso⟩
            | some ⟨x, hx⟩ => by
              cases x with
              | none => exact False.elim (hx (some v₀) rfl)
              | some v => exact ⟨v, fun w hw => hx (some w) hw⟩
          invFun := fun ⟨v, hv⟩ =>
            if hv₀ : v = v₀ then none
            else some ⟨some v, fun y hy => by
              cases y with
              | none => exact hv₀ hy
              | some w => exact hv w hy⟩
          left_inv := fun o => by
            rcases o with _ | ⟨x, hx⟩
            · simp
            · cases x with
              | none => exact False.elim (hx (some v₀) rfl)
              | some v =>
                have hne : v ≠ v₀ := fun hv => hx none hv
                simp [hne]
          right_inv := fun ⟨v, hv⟩ => by
            by_cases hv₀ : v = v₀
            · subst hv₀; simp
            · simp [hv₀] }
      have hcard := Nat.card_congr eIso
      rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card] at hcard
      exact hcard
    refine ⟨R', h, hhg, ?_⟩
    unfold RotationSystem.numberOfFaces at heuler ⊢
    omega
  · -- Case 2: `v₀` is NOT isolated in `G`, so pick a dart `e₀ : G.Dart` with `e₀.fst = v₀`.
    have hex : ∃ w : V, G.Adj v₀ w := by
      by_contra hnone
      push Not at hnone
      exact hiso hnone
    obtain ⟨w₀, hw₀⟩ := hex
    let e₀ : G.Dart := ⟨(v₀, w₀), hw₀⟩
    let rot₁ : Equiv.Perm G'.Dart :=
      rot₀.trans (Equiv.swap d₀ (liftDart (R.rotation e₀)))
    have hrot₁_d₁ : rot₁ d₁ = d₁ := by
      simp [rot₁, hrot₀_d₁, Equiv.swap_apply_of_ne_of_ne hd₀₁.symm (hlift_ne_d₁ _).symm]
    have hrot₁_d₀ : rot₁ d₀ = liftDart (R.rotation e₀) := by
      simp [rot₁, hrot₀_d₀]
    have hrot₁_e₀ : rot₁ (liftDart e₀) = d₀ := by
      simp [rot₁, hrot₀_lift]
    have hrot₁_other : ∀ d : G.Dart, d ≠ e₀ → rot₁ (liftDart d) = liftDart (R.rotation d) := by
      intro d hd
      have hne : liftDart (R.rotation d) ≠ liftDart (R.rotation e₀) := fun hEq =>
        hd (R.rotation.injective (hlift_inj hEq))
      simp [rot₁, hrot₀_lift, Equiv.swap_apply_of_ne_of_ne (hlift_ne_d₀ _) hne]
    have hrot₁_symm_d₁ : rot₁.symm d₁ = d₁ := by
      apply rot₁.injective
      rw [Equiv.apply_symm_apply, hrot₁_d₁]
    have hrot₁_symm_d₀ : rot₁.symm d₀ = liftDart e₀ := by
      apply rot₁.injective
      rw [Equiv.apply_symm_apply, hrot₁_e₀]
    have hrot₁_symm_Re₀ : rot₁.symm (liftDart (R.rotation e₀)) = d₀ := by
      apply rot₁.injective
      rw [Equiv.apply_symm_apply, hrot₁_d₀]
    have hrot₁_symm_other : ∀ d : G.Dart, d ≠ R.rotation e₀ →
        rot₁.symm (liftDart d) = liftDart (R.rotation.symm d) := by
      intro d hd
      apply rot₁.injective
      rw [Equiv.apply_symm_apply]
      have hne : R.rotation.symm d ≠ e₀ := fun hEq => hd (by rw [← hEq]; simp)
      rw [hrot₁_other _ hne, Equiv.apply_symm_apply]
    -- Helper: `permRemoveOne rot₁ d₀` acts as `R.rotation` on `G.Dart`, giving `one_vertex_cycle`.
    have hrem_rot₁ : ∀ d : G.Dart,
        permRemoveOne rot₁ d₀ ⟨liftDart d, hlift_ne_d₀ d⟩ =
          ⟨liftDart (R.rotation d), hlift_ne_d₀ (R.rotation d)⟩ := by
      intro d
      apply Subtype.ext
      rw [permRemoveOne_apply_val]
      by_cases hde : d = e₀
      · subst hde; simp [hrot₁_e₀, hrot₁_d₀]
      · simp [hrot₁_other d hde, hlift_ne_d₀]
    have hlift_sameCycle : ∀ a b : G.Dart, R.rotation.SameCycle a b →
        rot₁.SameCycle (liftDart a) (liftDart b) := by
      intro a b hab
      rw [← permRemoveOne_sameCycle_iff rot₁ d₀ ⟨liftDart a, hlift_ne_d₀ a⟩
        ⟨liftDart b, hlift_ne_d₀ b⟩]
      obtain ⟨k, rfl⟩ := hab
      refine ⟨k, ?_⟩
      have hpow : ∀ (m : ℤ) (d : G.Dart),
          ((permRemoveOne rot₁ d₀) ^ m) ⟨liftDart d, hlift_ne_d₀ d⟩ =
            ⟨liftDart ((R.rotation ^ m) d), hlift_ne_d₀ _⟩ := by
        intro m
        refine Int.induction_on m (fun d => by simp) ?_ ?_
        · intro n ih d
          rw [zpow_add_one, Equiv.Perm.mul_apply, hrem_rot₁, ih,
            ← Equiv.Perm.mul_apply, ← zpow_add_one]
        · intro n ih d
          have hrem_symm : ∀ z : G.Dart,
              (permRemoveOne rot₁ d₀).symm ⟨liftDart z, hlift_ne_d₀ z⟩ =
                ⟨liftDart (R.rotation.symm z), hlift_ne_d₀ _⟩ := fun z => by
            apply (permRemoveOne rot₁ d₀).injective
            rw [Equiv.apply_symm_apply, hrem_rot₁, Equiv.apply_symm_apply]
          rw [zpow_sub_one, Equiv.Perm.mul_apply]
          change ((permRemoveOne rot₁ d₀) ^ (-(n : ℤ)))
            ((permRemoveOne rot₁ d₀).symm ⟨liftDart d, hlift_ne_d₀ d⟩) = _
          rw [hrem_symm, ih]
          apply Subtype.ext
          change liftDart ((R.rotation ^ (-(n : ℤ))) (R.rotation⁻¹ d)) = _
          rw [← Equiv.Perm.mul_apply, ← zpow_sub_one]
      exact hpow k a
    let R' : RotationSystem G' :=
      { rotation := rot₁
        stays_at_vertex := fun d => by
          by_cases h1 : d = d₁
          · subst h1; simp [hrot₁_d₁]
          · by_cases h0 : d = d₀
            · subst h0
              rw [hrot₁_d₀]
              change some (R.rotation e₀).fst = some v₀
              rw [R.stays_at_vertex]
            · rw [← hlift_unlift d h1 h0]
              by_cases hde : unliftDart d h1 h0 = e₀
              · rw [hde, hrot₁_e₀]
              · rw [hrot₁_other _ hde]
                exact congrArg some (R.stays_at_vertex _)
        one_vertex_cycle := fun a b hab => by
          by_cases ha1 : a = d₁
          · subst ha1
            have hb1 : b = d₁ := by
              rcases b with ⟨⟨x, y⟩, hadj⟩
              have hx : x = none := hab.symm
              subst hx
              cases y with
              | none => exact False.elim hadj
              | some v =>
                have hv : v = v₀ := hadj
                subst hv
                rfl
            subst hb1; exact Equiv.Perm.SameCycle.refl _ _
          · have hb1 : b ≠ d₁ := fun hb1 => by
              subst hb1
              rcases a with ⟨⟨x, y⟩, hadj⟩
              have hx : x = none := hab
              subst hx
              cases y with
              | none => exact False.elim hadj
              | some v =>
                have hv : v = v₀ := hadj
                subst hv
                exact ha1 rfl
            have hd₀_e₀ : rot₁.SameCycle (liftDart e₀) d₀ := ⟨1, by simpa using hrot₁_e₀⟩
            by_cases ha0 : a = d₀
            · subst ha0
              by_cases hb0 : b = d₀
              · subst hb0; exact Equiv.Perm.SameCycle.refl _ _
              · rw [← hlift_unlift b hb1 hb0] at hab ⊢
                have hfst : e₀.fst = (unliftDart b hb1 hb0).fst :=
                  (Option.some_injective _ hab)
                exact hd₀_e₀.symm.trans (hlift_sameCycle _ _ (R.one_vertex_cycle _ _ hfst))
            · by_cases hb0 : b = d₀
              · subst hb0
                rw [← hlift_unlift a ha1 ha0] at hab ⊢
                have hfst : (unliftDart a ha1 ha0).fst = e₀.fst :=
                  Option.some_injective _ hab
                exact (hlift_sameCycle _ _ (R.one_vertex_cycle _ _ hfst)).trans hd₀_e₀
              · rw [← hlift_unlift a ha1 ha0, ← hlift_unlift b hb1 hb0] at hab ⊢
                have hfst : (unliftDart a ha1 ha0).fst = (unliftDart b hb1 hb0).fst :=
                  Option.some_injective _ hab
                exact hlift_sameCycle _ _ (R.one_vertex_cycle _ _ hfst) }
    have hnext_d₀ : R'.nextAroundFace d₀ = d₁ := by
      change rot₁.symm d₀.symm = d₁
      rw [hd₀_symm, hrot₁_symm_d₁]
    have hnext_d₁ : R'.nextAroundFace d₁ = liftDart e₀ := by
      change rot₁.symm d₁.symm = liftDart e₀
      rw [hd₁_symm, hrot₁_symm_d₀]
    have hnext_hit : R'.nextAroundFace (liftDart (R.rotation e₀).symm) = d₀ := by
      change rot₁.symm (liftDart (R.rotation e₀).symm).symm = d₀
      rw [hlift_symm, SimpleGraph.Dart.symm_symm, hrot₁_symm_Re₀]
    have hnext_other : ∀ d : G.Dart, d.symm ≠ R.rotation e₀ →
        R'.nextAroundFace (liftDart d) = liftDart (R.nextAroundFace d) := fun d hd => by
      change rot₁.symm (liftDart d).symm = liftDart (R.rotation.symm d.symm)
      rw [hlift_symm, hrot₁_symm_other _ hd]
    -- Face count: removing `d₁` then `d₀` preserves `permCycleCount` and recovers `R.nextAroundFace`.
    have hFace : Nat.card R'.Face = Nat.card R.Face := by
      set σ₁ := permRemoveOne R'.nextAroundFace d₁
      have hc1 : permCycleCount σ₁ = permCycleCount R'.nextAroundFace := by
        have h := permCycleCount_removeOne R'.nextAroundFace d₁
        rw [hnext_d₁, if_neg (hlift_ne_d₁ e₀), add_zero] at h
        exact h
      have hσ₁_d₀ : σ₁ d₀Sub = ⟨liftDart e₀, hlift_ne_d₁ e₀⟩ := by
        apply Subtype.ext
        rw [permRemoveOne_apply_val]
        simp [d₀Sub, hnext_d₀, hnext_d₁]
      have hσ₁_d₀_ne : σ₁ d₀Sub ≠ d₀Sub := by
        rw [hσ₁_d₀]
        intro hEq
        exact hlift_ne_d₀ e₀ (congrArg Subtype.val hEq)
      set σ₂ := permRemoveOne σ₁ d₀Sub
      have hc2 : permCycleCount σ₂ = permCycleCount σ₁ := by
        have h := permCycleCount_removeOne σ₁ d₀Sub
        rwa [if_neg hσ₁_d₀_ne, add_zero] at h
      have hconj : σ₂ = permConj dartRestEquiv R.nextAroundFace := by
        refine Equiv.ext fun x => ?_
        obtain ⟨d, rfl⟩ := dartRestEquiv.surjective x
        apply Subtype.ext; apply Subtype.ext
        rw [permRemoveOne_apply_val]
        by_cases hhit : d.symm = R.rotation e₀
        · have hd_eq : d = (R.rotation e₀).symm := by rw [← hhit, SimpleGraph.Dart.symm_symm]
          have hσ₁_val : σ₁ (dartRestEquiv d).1 = d₀Sub := by
            apply Subtype.ext
            rw [permRemoveOne_apply_val]
            change (if R'.nextAroundFace (liftDart d) = d₁ then _ else R'.nextAroundFace (liftDart d)) = d₀
            rw [hd_eq, hnext_hit, if_neg hd₀₁]
          rw [if_pos hσ₁_val, hσ₁_d₀]
          change liftDart e₀ =
            (dartRestEquiv (R.nextAroundFace (dartRestEquiv.symm (dartRestEquiv d)))).1.1
          rw [Equiv.symm_apply_apply]
          change liftDart e₀ = liftDart (R.rotation.symm d.symm)
          rw [hhit, Equiv.symm_apply_apply]
        · have hσ₁_val : (σ₁ (dartRestEquiv d).1).1 = liftDart (R.nextAroundFace d) := by
            rw [permRemoveOne_apply_val]
            change (if R'.nextAroundFace (liftDart d) = d₁ then _ else R'.nextAroundFace (liftDart d)) = _
            rw [hnext_other d hhit, if_neg (hlift_ne_d₁ _)]
          have hne : σ₁ (dartRestEquiv d).1 ≠ d₀Sub := fun hEq =>
            hlift_ne_d₀ (R.nextAroundFace d) (hσ₁_val.symm.trans (congrArg Subtype.val hEq))
          rw [if_neg hne, hσ₁_val]
          change liftDart (R.nextAroundFace d) =
            (dartRestEquiv (R.nextAroundFace (dartRestEquiv.symm (dartRestEquiv d)))).1.1
          rw [Equiv.symm_apply_apply]
          rfl
      have hc3 : permCycleCount σ₂ = permCycleCount R.nextAroundFace := by
        rw [hconj, permCycleCount_conj]
      change permCycleCount R'.nextAroundFace = permCycleCount R.nextAroundFace
      omega
    -- Isolated vertices are unchanged (`v₀` wasn't isolated in `G`, `none` isn't isolated in `G'`).
    have hIso : Nat.card {x : Option V // G'.IsIsolated x} =
        Nat.card {v : V // G.IsIsolated v} := by
      let eIso : {x : Option V // G'.IsIsolated x} ≃ {v : V // G.IsIsolated v} :=
        { toFun := fun ⟨x, hx⟩ => by
            cases x with
            | none => exact False.elim (hx (some v₀) rfl)
            | some v => exact ⟨v, fun w hw => hx (some w) hw⟩
          invFun := fun ⟨v, hv⟩ => ⟨some v, fun y hy => by
            cases y with
            | none =>
              have hv₀ : v = v₀ := hy
              subst hv₀
              exact hiso hv
            | some w => exact hv w hy⟩
          left_inv := fun ⟨x, hx⟩ => by
            cases x with
            | none => exact False.elim (hx (some v₀) rfl)
            | some v => rfl
          right_inv := fun ⟨v, hv⟩ => rfl }
      exact Nat.card_congr eIso
    refine ⟨R', h, hhg, ?_⟩
    unfold RotationSystem.numberOfFaces at heuler ⊢
    omega

/-- Leaf-constellation graph `leafConstellation Γ k` on `Σ v : Fin n, Fin (k v)`:
each vertex `v` keeps its root copy `⟨v, 0⟩` (carrying all edges of `Γ`) and attaches
`k v - 1` pendant leaves `⟨v, i⟩` (`i ≠ 0`) adjacent only to `⟨v, 0⟩`. -/
def leafConstellation {n : ℕ} (Γ : SimpleGraph (Fin n)) (k : Fin n → ℕ) :
    SimpleGraph (Σ v : Fin n, Fin (k v)) where
  Adj x y :=
    (x.2.1 = 0 ∧ y.2.1 = 0 ∧ Γ.Adj x.1 y.1) ∨
    (x.1 = y.1 ∧ ((x.2.1 = 0 ∧ y.2.1 ≠ 0) ∨ (x.2.1 ≠ 0 ∧ y.2.1 = 0)))
  symm := ⟨by
    rintro ⟨u, i⟩ ⟨v, j⟩ (⟨hi, hj, h⟩ | ⟨rfl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    · exact Or.inl ⟨hj, hi, h.symm⟩
    · exact Or.inr ⟨rfl, Or.inr ⟨h2, h1⟩⟩
    · exact Or.inr ⟨rfl, Or.inl ⟨h2, h1⟩⟩⟩
  loopless := ⟨by
    rintro ⟨u, i⟩ (⟨_, _, h⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    · exact Γ.ne_of_adj h rfl
    · exact h2 h1
    · exact h1 h2⟩

/-- Attaching `k v - 1` pendant leaves to every vertex `v : Fin n` preserves
`OrientableGenusAtMost _ g`. -/
theorem OrientableGenusAtMost.leafConstellation {n : ℕ} {Γ : SimpleGraph (Fin n)} {g : ℕ}
    (hΓ : OrientableGenusAtMost Γ g) (k : Fin n → ℕ) (hk : ∀ v : Fin n, 1 ≤ k v) :
    OrientableGenusAtMost (Math.leafConstellation Γ k) g := by
  classical
  have haux : ∀ (m : ℕ) (k : Fin n → ℕ), (∀ v, 1 ≤ k v) →
      (∑ v : Fin n, (k v - 1)) = m →
      OrientableGenusAtMost (Math.leafConstellation Γ k) g := by
    intro m
    induction m with
    | zero =>
      intro k hk hm
      have hk1 : ∀ v : Fin n, k v = 1 := by
        intro v
        have hle : k v - 1 ≤ ∑ u : Fin n, (k u - 1) :=
          Finset.single_le_sum (f := fun u => k u - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
        have h1 := hk v
        omega
      let eIso : Γ ≃g Math.leafConstellation Γ k :=
        { toFun := fun v => ⟨v, ⟨0, hk v⟩⟩
          invFun := fun x => x.1
          left_inv := fun _ => rfl
          right_inv := fun ⟨v, i⟩ => by
            dsimp only
            congr 1
            apply Fin.ext
            have := i.2
            have := hk1 v
            omega
          map_rel_iff' := fun {u v} => by
            change ((0 = 0 ∧ 0 = 0 ∧ Γ.Adj u v) ∨
              (u = v ∧ ((0 = 0 ∧ (0 : ℕ) ≠ 0) ∨ ((0 : ℕ) ≠ 0 ∧ 0 = 0)))) ↔ Γ.Adj u v
            simp }
      exact hΓ.iso eIso
    | succ m ih =>
      intro k hk hm
      have hex : ∃ v₀ : Fin n, 2 ≤ k v₀ := by
        by_contra hnone
        push Not at hnone
        have h0 : ∑ v : Fin n, (k v - 1) = 0 :=
          Finset.sum_eq_zero fun v _ => by have := hnone v; omega
        omega
      obtain ⟨v₀, hv₀⟩ := hex
      let k' : Fin n → ℕ := Function.update k v₀ (k v₀ - 1)
      have hk' : ∀ v : Fin n, 1 ≤ k' v := by
        intro v
        by_cases hv : v = v₀
        · subst hv; simp [k']; omega
        · simp [k', hv]; exact hk v
      have hsum' : ∑ v : Fin n, (k' v - 1) = m := by
        have hdiff : (∑ v : Fin n, (k' v - 1)) + 1 = ∑ v : Fin n, (k v - 1) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
          have hrest : ∑ v ∈ Finset.univ.erase v₀, (k' v - 1) =
              ∑ v ∈ Finset.univ.erase v₀, (k v - 1) :=
            Finset.sum_congr rfl fun v hv => by
              simp [k', Finset.ne_of_mem_erase hv]
          rw [hrest]
          have hv₀_val : k' v₀ = k v₀ - 1 := by simp [k']
          rw [hv₀_val]
          omega
        omega
      have hIH : OrientableGenusAtMost (Math.leafConstellation Γ k') g := ih k' hk' hsum'
      let root₀ : Σ v : Fin n, Fin (k' v) := ⟨v₀, ⟨0, hk' v₀⟩⟩
      have hleaf : OrientableGenusAtMost (Math.addPendantLeaf (Math.leafConstellation Γ k') root₀) g :=
        hIH.addPendantLeaf root₀
      -- Isomorphism between `addPendantLeaf (leafConstellation Γ k') root₀` and `leafConstellation Γ k`.
      let toFun : Option (Σ v : Fin n, Fin (k' v)) → (Σ v : Fin n, Fin (k v)) := fun o =>
        match o with
        | none => ⟨v₀, ⟨k v₀ - 1, by omega⟩⟩
        | some ⟨v, i⟩ => ⟨v, ⟨i.1, by
            by_cases hv : v = v₀
            · subst hv; have := i.2; simp [k'] at this; omega
            · have := i.2; simp [k', hv] at this; exact this⟩⟩
      let invFun : (Σ v : Fin n, Fin (k v)) → Option (Σ v : Fin n, Fin (k' v)) := fun ⟨v, i⟩ =>
        if h : v = v₀ ∧ i.1 = k v₀ - 1 then none
        else some ⟨v, ⟨i.1, by
          by_cases hv : v = v₀
          · subst hv
            have hi_ne : i.1 ≠ k v - 1 := fun hi => h ⟨rfl, hi⟩
            have := i.2
            simp only [k', Function.update_self]
            omega
          · simpa [k', hv] using i.2⟩⟩
      let eIso : Math.addPendantLeaf (Math.leafConstellation Γ k') root₀ ≃g
          Math.leafConstellation Γ k :=
        { toFun := toFun
          invFun := invFun
          left_inv := fun o => by
            cases o with
            | none => simp [toFun, invFun]
            | some x =>
              rcases x with ⟨v, i⟩
              by_cases hv : v = v₀
              · subst hv
                have hi : i.1 < k v - 1 := by simpa [k'] using i.2
                have hne : i.1 ≠ k v - 1 := by omega
                simp [toFun, invFun, hne]
              · simp [toFun, invFun, hv]
          right_inv := fun ⟨v, i⟩ => by
            by_cases h : v = v₀ ∧ i.1 = k v₀ - 1
            · rcases h with ⟨rfl, hi⟩
              simp only [invFun, hi, and_self, ↓reduceDIte, toFun]
              exact Sigma.ext rfl (heq_of_eq (Fin.ext hi.symm))
            · simp [invFun, h, toFun]
          map_rel_iff' := fun {a b} => by
            cases a with
            | none =>
              cases b with
              | none =>
                change _ ↔ False
                simp [toFun, Math.leafConstellation]
              | some y =>
                rcases y with ⟨v, j⟩
                change ((k v₀ - 1 = 0 ∧ j.1 = 0 ∧ Γ.Adj v₀ v) ∨
                  (v₀ = v ∧ ((k v₀ - 1 = 0 ∧ j.1 ≠ 0) ∨ (k v₀ - 1 ≠ 0 ∧ j.1 = 0)))) ↔
                  (⟨v, j⟩ : Σ u, Fin (k' u)) = root₀
                have hne0 : k v₀ - 1 ≠ 0 := by omega
                constructor
                · rintro (⟨h0, _⟩ | ⟨rfl, ⟨h0, _⟩ | ⟨_, hj0⟩⟩)
                  · exact False.elim (hne0 h0)
                  · exact False.elim (hne0 h0)
                  · exact Sigma.ext rfl (heq_of_eq (Fin.ext hj0))
                · intro hEq
                  have hv : v = v₀ := congrArg Sigma.fst hEq
                  subst hv
                  have hj : j = ⟨0, hk' v⟩ := eq_of_heq (Sigma.mk.inj hEq).2
                  exact Or.inr ⟨rfl, Or.inr ⟨hne0, congrArg Fin.val hj⟩⟩
            | some x =>
              cases b with
              | none =>
                rcases x with ⟨u, i⟩
                change ((i.1 = 0 ∧ k v₀ - 1 = 0 ∧ Γ.Adj u v₀) ∨
                  (u = v₀ ∧ ((i.1 = 0 ∧ k v₀ - 1 ≠ 0) ∨ (i.1 ≠ 0 ∧ k v₀ - 1 = 0)))) ↔
                  (⟨u, i⟩ : Σ v, Fin (k' v)) = root₀
                have hne0 : k v₀ - 1 ≠ 0 := by omega
                constructor
                · rintro (⟨_, h0, _⟩ | ⟨rfl, ⟨hi0, _⟩ | ⟨_, h0⟩⟩)
                  · exact False.elim (hne0 h0)
                  · exact Sigma.ext rfl (heq_of_eq (Fin.ext hi0))
                  · exact False.elim (hne0 h0)
                · intro hEq
                  have hu : u = v₀ := congrArg Sigma.fst hEq
                  subst hu
                  have hi : i = ⟨0, hk' u⟩ := eq_of_heq (Sigma.mk.inj hEq).2
                  exact Or.inr ⟨rfl, Or.inl ⟨congrArg Fin.val hi, hne0⟩⟩
              | some y =>
                rcases x with ⟨u, i⟩
                rcases y with ⟨v, j⟩
                rfl }
      exact hleaf.iso eIso
  exact haux (∑ v : Fin n, (k v - 1)) k hk rfl

/-- **Exact Uniform-Measure Bounded-Genus Reweighted Second-Eigenvalue Bound** (`2 ≤ n`, ALL `g : ℕ`):
directly from `SdpBounds.SimpleGraphBridge.pointwise_norm_genus_bound`,
`λ₂*(Γ, unif) ≤ 1008 π (g + 1) / n` (ZERO `log g` factor!). -/
theorem orientableGenusAtMost_lambda2Star_uniform_le {n : ℕ} (Γ : SimpleGraph (Fin n))
    {π : ProbMeasure n} (hn : 2 ≤ n) (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ))
    {g : ℕ} (hΓ : OrientableGenusAtMost Γ g) :
    lambda2Star Γ π ≤ 1008 * Real.pi * ((g : ℝ) + 1) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨f, y, hy_nn, hf_cent, hf_norm, hf_edge, _, hy_sum, _⟩ :=
    SdpBounds.SimpleGraphBridge.pointwise_norm_genus_bound Γ g
      (by simpa [Fintype.card_fin] using hn) (orientableGenusAtMost_to_sdpBounds hΓ)
  rw [Fintype.card_fin] at hy_sum
  let b0 : Fin n → Fin (Fintype.card (Fin n)) → ℝ := fun v j => Real.sqrt (n : ℝ) * (f v).ofLp j
  have hb0_cent : IsCentred π b0 := by
    intro j
    have h1 : ∑ v : Fin n, π v * b0 v j =
        (Real.sqrt (n : ℝ) / (n : ℝ)) * ∑ v : Fin n, (f v).ofLp j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro v _
      rw [hπ v]; dsimp only [b0]; ring
    have h2 : ∑ v : Fin n, (f v).ofLp j = (∑ v : Fin n, f v).ofLp j := by simp
    rw [h1, h2, hf_cent]; simp
  have hb0_norm : ∀ v : Fin n, vecNormSq (b0 v) = (n : ℝ) * ‖f v‖ ^ 2 := fun v => by
    unfold vecNormSq b0
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [mul_pow, Real.sq_sqrt (le_of_lt hn_pos), Real.norm_eq_abs, sq_abs]
  have hb0_dist : ∀ u v : Fin n, sqDist b0 u v = (n : ℝ) * ‖f u - f v‖ ^ 2 := by
    intro u v
    unfold sqDist
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    dsimp only [b0]
    have hsub : Real.sqrt (n : ℝ) * (f u).ofLp j - Real.sqrt (n : ℝ) * (f v).ofLp j =
        Real.sqrt (n : ℝ) * (f u - f v).ofLp j := by
      change _ = Real.sqrt (n : ℝ) * ((f u).ofLp j - (f v).ofLp j)
      ring
    rw [hsub, mul_pow, Real.sq_sqrt (le_of_lt hn_pos), Real.norm_eq_abs, sq_abs]
  obtain ⟨b, hb_norm, hb_dist_eq, hb_cent_imp⟩ := compress_embedding π b0
  have hb_unit : IsUnitEmbedding π b := by
    refine ⟨hb_cent_imp hb0_cent, ?_⟩
    unfold normSq
    have h1 : ∑ v : Fin n, π v * vecNormSq (b v) = ∑ v : Fin n, ‖f v‖ ^ 2 := by
      apply Finset.sum_congr rfl; intro v _
      rw [hb_norm v, hb0_norm v, hπ v]
      field_simp [ne_of_gt hn_pos]
    rw [h1, hf_norm]
  have hb_dist : ∀ u v : Fin n, sqDist b u v = (n : ℝ) * ‖f u - f v‖ ^ 2 := fun u v =>
    (hb_dist_eq u v).trans (hb0_dist u v)
  have hbdd : BddBelow { r : ℝ | ∃ g0 : Fin n → Fin n → ℝ,
      IsUnitEmbedding π g0 ∧ r = supDirichletEnergy Γ π g0 } := by
    refine ⟨0, ?_⟩
    rintro r ⟨g0, _, rfl⟩
    exact le_csSup (supDirichletEnergy_set_bddAbove Γ π g0)
      ⟨fun _ _ => 0, zero_mem_admissibleWeights Γ π, by simp [dirichletEnergy]⟩
  refine (csInf_le hbdd ⟨b, hb_unit, rfl⟩).trans ?_
  apply csSup_le (supDirichletEnergy_set_nonempty Γ π b)
  rintro r ⟨w, hw, rfl⟩
  have hdir_le : dirichletEnergy w b ≤ ∑ v : Fin n, y v := by
    unfold dirichletEnergy
    have hstep1 : ∑ u : Fin n, ∑ v : Fin n, w u v * sqDist b u v ≤
        ∑ u : Fin n, ∑ v : Fin n, w u v * ((n : ℝ) * (y u + y v)) := by
      apply Finset.sum_le_sum; intro u _
      apply Finset.sum_le_sum; intro v _
      by_cases huv : Γ.Adj u v
      · rw [hb_dist u v]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hf_edge huv) (le_of_lt hn_pos)) (hw.nonneg u v)
      · rw [hw.support u v huv]; simp
    have hstep2 : ∑ u : Fin n, ∑ v : Fin n, w u v * ((n : ℝ) * (y u + y v)) =
        2 * (n : ℝ) * ∑ v : Fin n, (∑ u : Fin n, w u v) * y v := by
      have hsplit : ∀ u : Fin n,
          ∑ v : Fin n, w u v * ((n : ℝ) * (y u + y v)) =
            (n : ℝ) * ((∑ v : Fin n, w u v) * y u) +
              (n : ℝ) * ∑ v : Fin n, w u v * y v := by
        intro u
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro v _; ring
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun u v => w u v * y v)]
      have hsym : ∑ u : Fin n, (∑ v : Fin n, w u v) * y u =
          ∑ v : Fin n, (∑ u : Fin n, w u v) * y v :=
        Finset.sum_congr rfl fun v _ => by
          congr 1; exact Finset.sum_congr rfl fun u _ => hw.symm v u
      have hfact : ∑ v : Fin n, ∑ u : Fin n, w u v * y v =
          ∑ v : Fin n, (∑ u : Fin n, w u v) * y v :=
        Finset.sum_congr rfl fun v _ => (Finset.sum_mul _ _ _).symm
      rw [hsym, hfact]; ring
    have hstep3 : ∑ v : Fin n, (∑ u : Fin n, w u v) * y v ≤ (1 / (n : ℝ)) * ∑ v : Fin n, y v := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro v _
      exact mul_le_mul_of_nonneg_right ((hw.deg_le v).trans_eq (hπ v)) (hy_nn v)
    have hcalc : (1 / 2 : ℝ) * (2 * (n : ℝ) * ((1 / (n : ℝ)) * ∑ v : Fin n, y v)) =
        ∑ v : Fin n, y v := by
      field_simp [ne_of_gt hn_pos]
    have hmul := mul_le_mul_of_nonneg_left hstep3 (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
    linarith
  exact hdir_le.trans hy_sum

/-- **Exact Zero-Log General-Measure Bounded-Genus Reweighted Second-Eigenvalue Bound** (ALL `g : ℕ`,
ALL probability measures `μ` with `∀ v, μ v ≤ M`):
`OrientableGenusAtMost Γ g → λ₂*(Γ, μ) ≤ 4032 π (g + 1) M` (ZERO `log g` factor!). -/
theorem orientableGenusAtMost_lambda2Star_le {n : ℕ} (Γ : SimpleGraph (Fin n)) (μ : ProbMeasure n)
    {g : ℕ} (hΓ : OrientableGenusAtMost Γ g)
    {M : ℝ} (hM : ∀ v : Fin n, μ v ≤ M) :
    lambda2Star Γ μ ≤ 4032 * Real.pi * ((g : ℝ) + 1) * M := by
  set C₀ : ℝ := 1008 * Real.pi * ((g : ℝ) + 1)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hC₀_pos : 0 < C₀ := by positivity
  by_cases hlarge : 1 / 2 ≤ C₀ * M
  · -- Case A: `C₀ * M ≥ 1 / 2` ⇒ `4 * C₀ * M ≥ 2 ≥ λ₂*(Γ, μ)`.
    have h2 := lambda2Star_le_two Γ μ
    dsimp only [C₀] at hlarge
    linarith
  · -- Case B: `C₀ * M < 1 / 2`.
    push Not at hlarge
    have hn_ne0 : n ≠ 0 := by
      intro h0; subst h0
      have h1 := μ.sum_eq_one
      simp at h1
    have hM_pos : 0 < M := by
      have hv0 : (0 : ℝ) < μ ⟨0, Nat.pos_of_ne_zero hn_ne0⟩ := μ.pos _
      exact lt_of_lt_of_le hv0 (hM _)
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have hn1 : n = 1 := by omega
      subst hn1
      have h1 : μ ⟨0, by omega⟩ = 1 := by simpa using μ.sum_eq_one
      have hM1 : (1 : ℝ) ≤ M := h1 ▸ hM ⟨0, by omega⟩
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hC₀_ge : (1 : ℝ) ≤ C₀ := by
        dsimp only [C₀]
        nlinarith [Nat.cast_nonneg (α := ℝ) g]
      nlinarith
    -- Pick a single explicit scaling integer `N` large enough that `‖mq‖ ≤ 13 / 16` (`S ≥ 1 / 4`).
    let N : ℕ := max 1 (Nat.ceil (32 * (n : ℝ) + 16 * C₀))
    have hN_pos_nat : 1 ≤ N := le_max_left _ _
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN_ge : 32 * (n : ℝ) + 16 * C₀ ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have hC₀_div_N : C₀ / (N : ℝ) ≤ 1 / 16 := by
      rw [div_le_iff₀ hN_pos]
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have h2n_div_N : 2 * (n : ℝ) / (N : ℝ) ≤ 1 / 16 := by
      rw [div_le_iff₀ hN_pos]
      linarith
    -- Build leaf constellation `Γ'` with `k v = ⌊N * μ v⌋₊ + 1` vertices per original vertex `v`.
    let k : Fin n → ℕ := fun v => Nat.floor ((N : ℝ) * μ v) + 1
    have hk_pos : ∀ v : Fin n, 1 ≤ k v := fun v => Nat.succ_le_succ (Nat.zero_le _)
    have hk_ge : ∀ v : Fin n, (N : ℝ) * μ v ≤ (k v : ℝ) := fun v => by
      dsimp only [k]; push_cast
      exact le_of_lt (Nat.lt_floor_add_one _)
    have hk_le : ∀ v : Fin n, (k v : ℝ) ≤ (N : ℝ) * μ v + 1 := fun v => by
      dsimp only [k]; push_cast
      have hnn : 0 ≤ (N : ℝ) * μ v := mul_nonneg (le_of_lt hN_pos) (le_of_lt (μ.pos v))
      linarith [Nat.floor_le hnn]
    let V' := Σ v : Fin n, Fin (k v)
    let Γ' : SimpleGraph V' := Math.leafConstellation Γ k
    have hΓ' : OrientableGenusAtMost Γ' g := hΓ.leafConstellation k hk_pos
    set N' : ℕ := Fintype.card V'
    have hN'_eq : N' = ∑ v : Fin n, k v := by
      dsimp only [N', V']; rw [Fintype.card_sigma]; simp
    have hN'_ge_N : (N : ℝ) ≤ (N' : ℝ) := by
      rw [hN'_eq, Nat.cast_sum]
      calc (N : ℝ) = ∑ v : Fin n, (N : ℝ) * μ v := by
            rw [← Finset.mul_sum, μ.sum_eq_one, mul_one]
        _ ≤ ∑ v : Fin n, (k v : ℝ) := Finset.sum_le_sum fun v _ => hk_ge v
    have hN'_le_Nn : (N' : ℝ) ≤ (N : ℝ) + (n : ℝ) := by
      rw [hN'_eq, Nat.cast_sum]
      calc ∑ v : Fin n, (k v : ℝ) ≤ ∑ v : Fin n, ((N : ℝ) * μ v + 1) :=
            Finset.sum_le_sum fun v _ => hk_le v
        _ = (N : ℝ) * (∑ v : Fin n, μ v) + (n : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
        _ = (N : ℝ) + (n : ℝ) := by rw [μ.sum_eq_one, mul_one]
    have hN'_ge2 : 2 ≤ N' := by
      rw [hN'_eq]
      calc 2 ≤ n := hn2
        _ = ∑ _v : Fin n, 1 := by simp
        _ ≤ ∑ v : Fin n, k v := Finset.sum_le_sum fun v _ => hk_pos v
    have hN'_pos : (0 : ℝ) < (N' : ℝ) := by exact_mod_cast (by omega : 0 < N')
    -- Apply `pointwise_norm_genus_bound` on the leaf constellation `Γ'`.
    obtain ⟨f', y', hy'_nn, hf'_cent, _, hf'_edge, hf'_pt, hy'_sum, _⟩ :=
      SdpBounds.SimpleGraphBridge.pointwise_norm_genus_bound Γ' g hN'_ge2
        (orientableGenusAtMost_to_sdpBounds hΓ')
    let root : Fin n → V' := fun v => ⟨v, ⟨0, hk_pos v⟩⟩
    let f₀ : Fin n → EuclideanSpace ℝ (Fin N') :=
      fun v => Real.sqrt (N' : ℝ) • f' (root v)
    have hf₀_norm_sq : ∀ v : Fin n, ‖f₀ v‖ ^ 2 = 1 := fun v => by
      dsimp only [f₀]
      rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (le_of_lt hN'_pos), hf'_pt (root v)]
      change (N' : ℝ) * (1 / (N' : ℝ)) = 1
      field_simp [ne_of_gt hN'_pos]
    have hf₀_norm : ∀ v : Fin n, ‖f₀ v‖ = 1 := fun v => by
      have h := hf₀_norm_sq v
      nlinarith [norm_nonneg (f₀ v)]
    -- Center `f₀` under `μ`: `q' v = f₀ v - mq`, variance `S = 1 - ‖mq‖ ^ 2`.
    let mq : EuclideanSpace ℝ (Fin N') := ∑ v : Fin n, μ v • f₀ v
    let q' : Fin n → EuclideanSpace ℝ (Fin N') := fun v => f₀ v - mq
    have hq'_cent : ∑ v : Fin n, μ v • q' v = 0 := by
      have h1 : ∑ v : Fin n, μ v • q' v =
          (∑ v : Fin n, μ v • f₀ v) - (∑ v : Fin n, μ v) • mq := by
        simp_rw [q', smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
      rw [h1, μ.sum_eq_one, one_smul, sub_self]
    set S : ℝ := ∑ v : Fin n, μ v * ‖q' v‖ ^ 2
    have hS_eq : S = 1 - ‖mq‖ ^ 2 := by
      have hterm : ∀ v : Fin n, μ v * ‖q' v‖ ^ 2 =
          μ v - 2 * @inner ℝ _ _ (μ v • f₀ v) mq + μ v * ‖mq‖ ^ 2 := by
        intro v
        have hsq_v : ‖q' v‖ ^ 2 = 1 - 2 * @inner ℝ _ _ (f₀ v) mq + ‖mq‖ ^ 2 := by
          dsimp only [q']
          rw [norm_sub_sq_real, hf₀_norm_sq v]
        rw [hsq_v]
        have hin : μ v * @inner ℝ _ _ (f₀ v) mq = @inner ℝ _ _ (μ v • f₀ v) mq :=
          (real_inner_smul_left (f₀ v) mq (μ v)).symm
        linear_combination -2 * hin
      dsimp only [S]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, ← sum_inner, μ.sum_eq_one]
      change 1 - 2 * @inner ℝ _ _ mq mq + 1 * ‖mq‖ ^ 2 = 1 - ‖mq‖ ^ 2
      rw [real_inner_self_eq_norm_sq]
      ring
    -- Split `mq = aVec + bVec` to bound `‖mq‖ ≤ 13 / 16`.
    let aVec : EuclideanSpace ℝ (Fin N') :=
      ∑ v : Fin n, (μ v - (k v : ℝ) / (N' : ℝ)) • f₀ v
    let bVec : EuclideanSpace ℝ (Fin N') :=
      ∑ v : Fin n, ((k v : ℝ) / (N' : ℝ)) • f₀ v
    have hmq_split : mq = aVec + bVec := by
      dsimp only [mq, aVec, bVec]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro v _
      rw [← add_smul, sub_add_cancel]
    have ha_bound : ‖aVec‖ ≤ 1 / 16 := by
      have h1 : ‖aVec‖ ≤ ∑ v : Fin n, |μ v - (k v : ℝ) / (N' : ℝ)| := by
        calc ‖aVec‖ ≤ ∑ v : Fin n, ‖(μ v - (k v : ℝ) / (N' : ℝ)) • f₀ v‖ :=
              norm_sum_le _ _
          _ = ∑ v : Fin n, |μ v - (k v : ℝ) / (N' : ℝ)| := by
              apply Finset.sum_congr rfl; intro v _
              rw [norm_smul, Real.norm_eq_abs, hf₀_norm v, mul_one]
      have h2 : ∀ v : Fin n, |μ v - (k v : ℝ) / (N' : ℝ)| ≤
          ((n : ℝ) * μ v + 1) / (N' : ℝ) := by
        intro v
        have hdiff : μ v - (k v : ℝ) / (N' : ℝ) = ((N' : ℝ) * μ v - (k v : ℝ)) / (N' : ℝ) := by
          field_simp [ne_of_gt hN'_pos]
        rw [hdiff, abs_div, abs_of_pos hN'_pos]
        apply div_le_div_of_nonneg_right _ (le_of_lt hN'_pos)
        rw [abs_le]
        have hμ_nn : 0 ≤ μ v := le_of_lt (μ.pos v)
        have hup : (N' : ℝ) * μ v - (k v : ℝ) ≤ (n : ℝ) * μ v + 1 := by
          nlinarith [hk_ge v, hN'_le_Nn]
        have hlo : -((n : ℝ) * μ v + 1) ≤ (N' : ℝ) * μ v - (k v : ℝ) := by
          have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          nlinarith [hk_le v, hN'_ge_N]
        exact ⟨hlo, hup⟩
      have h3 : ∑ v : Fin n, ((n : ℝ) * μ v + 1) / (N' : ℝ) = 2 * (n : ℝ) / (N' : ℝ) := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, μ.sum_eq_one]
        simp [two_mul]
      have h4 : 2 * (n : ℝ) / (N' : ℝ) ≤ 2 * (n : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hN_pos hN'_ge_N
      exact h1.trans ((Finset.sum_le_sum fun v _ => h2 v).trans (h3.trans_le (h4.trans h2n_div_N)))
    have hb_sq_bound : ‖bVec‖ ^ 2 ≤ 9 / 16 := by
      have hb_eq : bVec = (1 / Real.sqrt (N' : ℝ)) • ∑ x : V', (f' (root x.1) - f' x) := by
        rw [Finset.sum_sub_distrib, hf'_cent, sub_zero]
        have hsum_root : ∑ x : V', f' (root x.1) = ∑ v : Fin n, (k v : ℝ) • f' (root v) := by
          dsimp only [V']
          rw [Fintype.sum_sigma]
          apply Finset.sum_congr rfl; intro v _
          dsimp only
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
        rw [hsum_root, Finset.smul_sum]
        apply Finset.sum_congr rfl; intro v _
        dsimp only [f₀]
        rw [smul_smul, smul_smul]
        congr 1
        have hsq : Real.sqrt (N' : ℝ) ^ 2 = (N' : ℝ) :=
          Real.sq_sqrt (le_of_lt hN'_pos)
        have hsr_ne : Real.sqrt (N' : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hN'_pos)
        field_simp [ne_of_gt hN'_pos, hsr_ne]
        rw [hsq]
      have hb_cs : ‖bVec‖ ^ 2 ≤ ∑ x : V', ‖f' (root x.1) - f' x‖ ^ 2 := by
        rw [hb_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow,
          one_div, inv_pow, Real.sq_sqrt (le_of_lt hN'_pos)]
        have htri : ‖∑ x : V', (f' (root x.1) - f' x)‖ ≤ ∑ x : V', ‖f' (root x.1) - f' x‖ :=
          norm_sum_le _ _
        have hsq_tri : ‖∑ x : V', (f' (root x.1) - f' x)‖ ^ 2 ≤
            (∑ x : V', ‖f' (root x.1) - f' x‖) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (∑ x : V', (f' (root x.1) - f' x))]) htri
        have hcs : (∑ x : V', ‖f' (root x.1) - f' x‖) ^ 2 ≤
            (N' : ℝ) * ∑ x : V', ‖f' (root x.1) - f' x‖ ^ 2 := by
          have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V'))
            (f := fun x : V' => ‖f' (root x.1) - f' x‖)
          simpa [N', Finset.card_univ] using h
        calc (N' : ℝ)⁻¹ * ‖∑ x : V', (f' (root x.1) - f' x)‖ ^ 2
            ≤ (N' : ℝ)⁻¹ * ((N' : ℝ) * ∑ x : V', ‖f' (root x.1) - f' x‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (hsq_tri.trans hcs) (inv_nonneg.mpr (le_of_lt hN'_pos))
          _ = ∑ x : V', ‖f' (root x.1) - f' x‖ ^ 2 := by
              field_simp [ne_of_gt hN'_pos]
      have hleaf_sum : ∑ x : V', ‖f' (root x.1) - f' x‖ ^ 2 ≤
          ((N : ℝ) * M + 1) * ∑ x : V', y' x := by
        have hsplit : ∑ x : V', ‖f' (root x.1) - f' x‖ ^ 2 ≤
            ∑ v : Fin n, ((k v - 1 : ℕ) : ℝ) * y' (root v) + ∑ x : V', y' x := by
          dsimp only [V']
          rw [Fintype.sum_sigma, Fintype.sum_sigma, ← Finset.sum_add_distrib]
          apply Finset.sum_le_sum; intro v _
          have hper : ∀ i : Fin (k v), ‖f' (root v) - f' ⟨v, i⟩‖ ^ 2 ≤
              (if i.1 = 0 then 0 else y' (root v)) + y' ⟨v, i⟩ := by
            intro i
            by_cases hi0 : i.1 = 0
            · have hi_eq : (⟨v, i⟩ : V') = root v := Sigma.ext rfl (heq_of_eq (Fin.ext hi0))
              rw [if_pos hi0, zero_add, hi_eq, sub_self, norm_zero, zero_pow (by norm_num)]
              exact hy'_nn _
            · rw [if_neg hi0]
              have hadj : Γ'.Adj (root v) ⟨v, i⟩ := Or.inr ⟨rfl, Or.inl ⟨rfl, hi0⟩⟩
              exact hf'_edge hadj
          calc ∑ i : Fin (k v), ‖f' (root v) - f' ⟨v, i⟩‖ ^ 2
              ≤ ∑ i : Fin (k v), ((if i.1 = 0 then 0 else y' (root v)) + y' ⟨v, i⟩) :=
                Finset.sum_le_sum fun i _ => hper i
            _ = (∑ i : Fin (k v), if i.1 = 0 then (0 : ℝ) else y' (root v)) +
                  ∑ i : Fin (k v), y' ⟨v, i⟩ := Finset.sum_add_distrib
            _ = ((k v - 1 : ℕ) : ℝ) * y' (root v) + ∑ i : Fin (k v), y' ⟨v, i⟩ := by
                congr 1
                have hzero_mem : (⟨0, hk_pos v⟩ : Fin (k v)) ∈ Finset.univ := Finset.mem_univ _
                rw [← Finset.add_sum_erase _ _ hzero_mem]
                simp only [↓reduceIte, zero_add]
                have hconst : ∑ i ∈ Finset.univ.erase (⟨0, hk_pos v⟩ : Fin (k v)),
                    (if i.1 = 0 then (0 : ℝ) else y' (root v)) =
                    ∑ _i ∈ Finset.univ.erase (⟨0, hk_pos v⟩ : Fin (k v)), y' (root v) :=
                  Finset.sum_congr rfl fun i hi => by
                    have hne : i.1 ≠ 0 := fun h0 =>
                      Finset.ne_of_mem_erase hi (Fin.ext h0)
                    rw [if_neg hne]
                rw [hconst, Finset.sum_const, Finset.card_erase_of_mem hzero_mem,
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hroot_le : ∑ v : Fin n, ((k v - 1 : ℕ) : ℝ) * y' (root v) ≤
            (N : ℝ) * M * ∑ x : V', y' x := by
          have hsub : ∑ v : Fin n, y' (root v) ≤ ∑ x : V', y' x := by
            have hroot_inj : Function.Injective root := fun u v h => congrArg Sigma.fst h
            have hmap : ∑ v : Fin n, y' (root v) =
                ∑ x ∈ Finset.univ.map ⟨root, hroot_inj⟩, y' x := by
              rw [Finset.sum_map]; rfl
            rw [hmap]
            exact Finset.sum_le_univ_sum_of_nonneg hy'_nn
          calc ∑ v : Fin n, ((k v - 1 : ℕ) : ℝ) * y' (root v)
              ≤ ∑ v : Fin n, ((N : ℝ) * M) * y' (root v) := by
                apply Finset.sum_le_sum; intro v _
                have hk_sub : ((k v - 1 : ℕ) : ℝ) ≤ (N : ℝ) * M := by
                  have h1 : ((k v - 1 : ℕ) : ℝ) = (k v : ℝ) - 1 := by
                    rw [Nat.cast_sub (hk_pos v)]; simp
                  rw [h1]
                  have h2 := hk_le v
                  have h3 : (N : ℝ) * μ v ≤ (N : ℝ) * M :=
                    mul_le_mul_of_nonneg_left (hM v) (le_of_lt hN_pos)
                  linarith
                exact mul_le_mul_of_nonneg_right hk_sub (hy'_nn _)
            _ = (N : ℝ) * M * ∑ v : Fin n, y' (root v) := (Finset.mul_sum _ _ _).symm
            _ ≤ (N : ℝ) * M * ∑ x : V', y' x :=
                mul_le_mul_of_nonneg_left hsub (by positivity)
        linarith
      have hbound_y : ((N : ℝ) * M + 1) * ∑ x : V', y' x ≤ C₀ * M + C₀ / (N : ℝ) := by
        have h1 : ((N : ℝ) * M + 1) * ∑ x : V', y' x ≤
            ((N : ℝ) * M + 1) * (C₀ / (N' : ℝ)) :=
          mul_le_mul_of_nonneg_left hy'_sum (by positivity)
        have h2 : C₀ / (N' : ℝ) ≤ C₀ / (N : ℝ) :=
          div_le_div_of_nonneg_left (le_of_lt hC₀_pos) hN_pos hN'_ge_N
        have h3 : ((N : ℝ) * M + 1) * (C₀ / (N' : ℝ)) ≤ ((N : ℝ) * M + 1) * (C₀ / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        have h4 : ((N : ℝ) * M + 1) * (C₀ / (N : ℝ)) = C₀ * M + C₀ / (N : ℝ) := by
          field_simp [ne_of_gt hN_pos]
        linarith
      linarith
    have hb_bound : ‖bVec‖ ≤ 3 / 4 := by
      nlinarith [norm_nonneg bVec, hb_sq_bound]
    have hmq_bound : ‖mq‖ ≤ 13 / 16 := by
      have htri : ‖mq‖ ≤ ‖aVec‖ + ‖bVec‖ := by
        rw [hmq_split]; exact norm_add_le aVec bVec
      linarith
    have hS_ge : 1 / 4 ≤ S := by
      rw [hS_eq]
      nlinarith [norm_nonneg mq, hmq_bound]
    have hS_pos : 0 < S := by linarith
    -- Normalize `q'` and compress to dimension `n` via `compress_embedding`.
    let bEmb : Fin n → Fin N' → ℝ := fun v j => (q' v).ofLp j / Real.sqrt S
    have hbEmb_norm : ∀ v : Fin n, vecNormSq (bEmb v) = ‖q' v‖ ^ 2 / S := fun v => by
      unfold vecNormSq bEmb
      rw [PiLp.norm_sq_eq_of_L2, Finset.sum_div]
      apply Finset.sum_congr rfl; intro j _
      rw [div_pow, Real.sq_sqrt (le_of_lt hS_pos), Real.norm_eq_abs, sq_abs]
    have hbEmb_dist : ∀ u v : Fin n, sqDist bEmb u v = ‖f₀ u - f₀ v‖ ^ 2 / S := fun u v => by
      unfold sqDist bEmb
      rw [PiLp.norm_sq_eq_of_L2, Finset.sum_div]
      apply Finset.sum_congr rfl; intro j _
      have hsub : (q' u).ofLp j - (q' v).ofLp j = (f₀ u - f₀ v).ofLp j := by
        change (f₀ u).ofLp j - mq.ofLp j - ((f₀ v).ofLp j - mq.ofLp j) =
          (f₀ u).ofLp j - (f₀ v).ofLp j
        ring
      rw [← sub_div, hsub, div_pow, Real.sq_sqrt (le_of_lt hS_pos), Real.norm_eq_abs, sq_abs]
    have hbEmb_cent : IsCentred μ bEmb := by
      intro j
      dsimp only [bEmb]
      have h1 : ∑ v : Fin n, μ v * ((q' v).ofLp j / Real.sqrt S) =
          (∑ v : Fin n, μ v * (q' v).ofLp j) / Real.sqrt S := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun v _ => by ring
      have h2 : ∑ v : Fin n, μ v * (q' v).ofLp j = (∑ v : Fin n, μ v • q' v).ofLp j := by simp
      rw [h1, h2, hq'_cent]; simp
    obtain ⟨f, hf_norm, hf_dist, hf_cent⟩ := compress_embedding μ bEmb
    have hf_unit : IsUnitEmbedding μ f := by
      refine ⟨hf_cent hbEmb_cent, ?_⟩
      unfold normSq
      have h1 : ∑ v : Fin n, μ v * vecNormSq (f v) = S / S := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl; intro v _
        rw [hf_norm v, hbEmb_norm v]; ring
      rw [h1, div_self (ne_of_gt hS_pos)]
    -- Upper bound `lambda2Star Γ μ` via `supDirichletEnergy Γ μ f`.
    have hbdd : BddBelow { r : ℝ | ∃ g0 : Fin n → Fin n → ℝ,
        IsUnitEmbedding μ g0 ∧ r = supDirichletEnergy Γ μ g0 } := by
      refine ⟨0, ?_⟩
      rintro r ⟨g0, _, rfl⟩
      exact le_csSup (supDirichletEnergy_set_bddAbove Γ μ g0)
        ⟨fun _ _ => 0, zero_mem_admissibleWeights Γ μ, by simp [dirichletEnergy]⟩
    refine (csInf_le hbdd ⟨f, hf_unit, rfl⟩).trans ?_
    apply csSup_le (supDirichletEnergy_set_nonempty Γ μ f)
    rintro r ⟨w, hw, rfl⟩
    have hf₀_edge : ∀ u v : Fin n, Γ.Adj u v →
        ‖f₀ u - f₀ v‖ ^ 2 ≤ (N' : ℝ) * (y' (root u) + y' (root v)) := by
      intro u v huv
      dsimp only [f₀]
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt (le_of_lt hN'_pos)]
      have hadj' : Γ'.Adj (root u) (root v) := Or.inl ⟨rfl, rfl, huv⟩
      exact mul_le_mul_of_nonneg_left (hf'_edge hadj') (le_of_lt hN'_pos)
    have hdir_le : dirichletEnergy w f ≤ (1 / S) * C₀ * M := by
      unfold dirichletEnergy
      have hstep1 : ∑ u : Fin n, ∑ v : Fin n, w u v * sqDist f u v ≤
          ∑ u : Fin n, ∑ v : Fin n,
            w u v * (((N' : ℝ) / S) * (y' (root u) + y' (root v))) := by
        apply Finset.sum_le_sum; intro u _
        apply Finset.sum_le_sum; intro v _
        by_cases huv : Γ.Adj u v
        · rw [hf_dist u v, hbEmb_dist u v]
          have h1 : ‖f₀ u - f₀ v‖ ^ 2 / S ≤ ((N' : ℝ) / S) * (y' (root u) + y' (root v)) := by
            rw [show ((N' : ℝ) / S) * (y' (root u) + y' (root v)) =
                ((N' : ℝ) * (y' (root u) + y' (root v))) / S by ring]
            exact div_le_div_of_nonneg_right (hf₀_edge u v huv) (le_of_lt hS_pos)
          exact mul_le_mul_of_nonneg_left h1 (hw.nonneg u v)
        · rw [hw.support u v huv]; simp
      have hstep2 : ∑ u : Fin n, ∑ v : Fin n,
          w u v * (((N' : ℝ) / S) * (y' (root u) + y' (root v))) =
          2 * ((N' : ℝ) / S) * ∑ v : Fin n, (∑ u : Fin n, w u v) * y' (root v) := by
        have hsplit : ∀ u : Fin n,
            ∑ v : Fin n, w u v * (((N' : ℝ) / S) * (y' (root u) + y' (root v))) =
              ((N' : ℝ) / S) * ((∑ v : Fin n, w u v) * y' (root u)) +
                ((N' : ℝ) / S) * ∑ v : Fin n, w u v * y' (root v) := by
          intro u
          rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro v _; ring
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun u v => w u v * y' (root v))]
        have hsym : ∑ u : Fin n, (∑ v : Fin n, w u v) * y' (root u) =
            ∑ v : Fin n, (∑ u : Fin n, w u v) * y' (root v) :=
          Finset.sum_congr rfl fun v _ => by
            congr 1; exact Finset.sum_congr rfl fun u _ => hw.symm v u
        have hfact : ∑ v : Fin n, ∑ u : Fin n, w u v * y' (root v) =
            ∑ v : Fin n, (∑ u : Fin n, w u v) * y' (root v) :=
          Finset.sum_congr rfl fun v _ => (Finset.sum_mul _ _ _).symm
        rw [hsym, hfact]; ring
      have hstep3 : ∑ v : Fin n, (∑ u : Fin n, w u v) * y' (root v) ≤
          M * ∑ x : V', y' x := by
        have hsub : ∑ v : Fin n, y' (root v) ≤ ∑ x : V', y' x := by
          have hroot_inj : Function.Injective root := fun u v h => congrArg Sigma.fst h
          have hmap : ∑ v : Fin n, y' (root v) =
              ∑ x ∈ Finset.univ.map ⟨root, hroot_inj⟩, y' x := by
            rw [Finset.sum_map]; rfl
          rw [hmap]
          exact Finset.sum_le_univ_sum_of_nonneg hy'_nn
        calc ∑ v : Fin n, (∑ u : Fin n, w u v) * y' (root v)
            ≤ ∑ v : Fin n, M * y' (root v) :=
              Finset.sum_le_sum fun v _ =>
                mul_le_mul_of_nonneg_right ((hw.deg_le v).trans (hM v)) (hy'_nn _)
          _ = M * ∑ v : Fin n, y' (root v) := (Finset.mul_sum _ _ _).symm
          _ ≤ M * ∑ x : V', y' x := mul_le_mul_of_nonneg_left hsub (le_of_lt hM_pos)
      have hstep4 : M * ∑ x : V', y' x ≤ M * (C₀ / (N' : ℝ)) :=
        mul_le_mul_of_nonneg_left hy'_sum (le_of_lt hM_pos)
      have hmul := mul_le_mul_of_nonneg_left (hstep3.trans hstep4)
        (by positivity : (0 : ℝ) ≤ 2 * ((N' : ℝ) / S))
      have hcalc : (1 / 2 : ℝ) * (2 * ((N' : ℝ) / S) * (M * (C₀ / (N' : ℝ)))) =
          (1 / S) * C₀ * M := by
        field_simp [ne_of_gt hN'_pos, ne_of_gt hS_pos]
      have hhalf := mul_le_mul_of_nonneg_left
        ((hstep1.trans_eq hstep2).trans hmul) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      exact hhalf.trans_eq hcalc
    have hinvS : 1 / S ≤ 4 := by
      rw [div_le_iff₀ hS_pos]
      have h4 := mul_le_mul_of_nonneg_left hS_ge (by norm_num : (0 : ℝ) ≤ 4)
      norm_num at h4
      exact h4
    have hfinal : (1 / S) * C₀ * M ≤ 4 * C₀ * M := by
      rw [mul_assoc (1 / S) C₀ M, mul_assoc 4 C₀ M]
      exact mul_le_mul_of_nonneg_right hinvS (le_of_lt (mul_pos hC₀_pos hM_pos))
    have h4C : 4 * C₀ * M = 4032 * Real.pi * ((g : ℝ) + 1) * M := by
      dsimp only [C₀]; ring
    exact hdir_le.trans (hfinal.trans_eq h4C)

end ExactGenusSpectral

/-! ### Unconditional Bounded-Orientable-Genus & Planar Theorems (Exact Zero-Log `O(√((g + 1) n))`) -/

/-- **Unconditional Planar Reweighted Second-Eigenvalue Bound** (exact `g = 0` specialization):
`IsPlanar Γ → lambda2Star Γ μ ≤ 4032 * Real.pi * M` whenever `∀ v, μ v ≤ M`. -/
theorem isPlanar_lambda2Star_le {n : ℕ} (Γ : SimpleGraph (Fin n)) (μ : ProbMeasure n)
    (hΓ : IsPlanar Γ) {M : ℝ} (hM : ∀ v : Fin n, μ v ≤ M) :
    lambda2Star Γ μ ≤ 4032 * Real.pi * M := by
  have h := orientableGenusAtMost_lambda2Star_le Γ μ hΓ hM
  simpa using h

/-- **Unconditional Planar Ball-Entropy Bound** under uniform measure (`n ≥ 2`):
`IsPlanar Γ → ballEntropyProfile π Γ ≤ 1 / 2 + log 2 + log 7`. -/
theorem isPlanar_ballEntropy_le {n : ℕ} {π : ProbMeasure n}
    (hn : 2 ≤ n) (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ))
    (Γ : SimpleGraph (Fin n)) (hΓ : IsPlanar Γ) :
    ballEntropyProfile π Γ ≤ 1 / 2 + Real.log 2 + Real.log 7 := by
  have hedge : ∑ v : Fin n, (deg Γ v : ℝ) ≤ 2 * 3 * (n : ℝ) := by
    linarith [isPlanar_sum_deg_le hΓ]
  have h := ballEntropyProfile_uniform_le_of_edgeBound hn hπ Γ (by norm_num : (0 : ℝ) ≤ 3) hedge
  simpa [show (1 : ℝ) + 2 * 3 = 7 by norm_num] using h

/-- **Unconditional Bounded-Genus Ball-Entropy Bound** under uniform measure (`2 ≤ n`, `g ≤ n`):
`OrientableGenusAtMost Γ g → ballEntropyProfile π Γ ≤ 1 / 2 + log 2 + log 19`. -/
theorem orientableGenusAtMost_ballEntropy_le {n : ℕ} {π : ProbMeasure n}
    (hn : 2 ≤ n) (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ))
    (Γ : SimpleGraph (Fin n)) {g : ℕ} (hgn : g ≤ n) (hΓ : OrientableGenusAtMost Γ g) :
    ballEntropyProfile π Γ ≤ 1 / 2 + Real.log 2 + Real.log 19 := by
  have hgn_r : (g : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgn
  have hedge : ∑ v : Fin n, (deg Γ v : ℝ) ≤ 2 * 9 * (n : ℝ) := by
    linarith [orientableGenusAtMost_sum_deg_le hΓ]
  have h := ballEntropyProfile_uniform_le_of_edgeBound hn hπ Γ (by norm_num : (0 : ℝ) ≤ 9) hedge
  simpa [show (1 : ℝ) + 2 * 9 = 19 by norm_num] using h

/-- **Unconditional Exact Zero-Log Bounded-Orientable-Genus `O(√((g + 1) n))` Balanced Vertex
Separator** for `DirectedCutInput.accepts` (ALL `g ≤ n`, including planar `g = 0`!):
from `OrientableGenusAtMost Γ g` ALONE — with zero Euler edge-density, separator, or eigenvalue
hypotheses — every accepted output yields a constant-fraction balanced
`O(√((g + 1) n) + n δ)` vertex separator with ZERO `log g` factor! -/
theorem accepts_boundedGenus_unconditional (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.accepts x y) (hn4 : 4 ≤ x.1.n)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hπ : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ))
    (hc : x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2))
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3)
    {g : ℕ} (hgn : g ≤ x.1.n) (hΓ : OrientableGenusAtMost Γ g) :
    let G := x.1.toDigraph
    let π := x.1.toMeasure x.2
    let S : Finset (Fin x.1.n) := Output.cutSet y
    3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      directedVertexExpansion G π S ≤
        7 * cutExpansionConst *
          Real.sqrt (4032 * Real.pi * ((g : ℝ) + 1) / (x.1.n : ℝ)) +
          cutExpansionConst * x.1.δ ∧
      min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
        7 * cutExpansionConst *
          Real.sqrt (4032 * Real.pi * ((g : ℝ) + 1) * (x.1.n : ℝ)) +
          cutExpansionConst * (x.1.n : ℝ) * x.1.δ := by
  dsimp only
  set G := x.1.toDigraph
  set π := x.1.toMeasure x.2
  set S : Finset (Fin x.1.n) := Output.cutSet y
  have hn2 : 2 ≤ x.1.n := by omega
  have hn_pos : (0 : ℝ) < (x.1.n : ℝ) := by exact_mod_cast (by omega : 0 < x.1.n)
  have hpi_half : ∀ v : Fin x.1.n, π v ≤ 1 / 2 := fun v => by
    rw [hπ v]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn2)
  have hCg_nn : 0 ≤ 4032 * Real.pi * ((g : ℝ) + 1) := by positivity
  have hhered : ∀ (k : ℕ) (ι : Fin k ↪ Fin x.1.n) (μ : ProbMeasure k),
      (∀ i : Fin k, μ i ≤ 2 * π (ι i)) →
      lambda2Star (Γ.comap ι) μ ≤ 4032 * Real.pi * ((g : ℝ) + 1) * (2 / (x.1.n : ℝ)) := by
    intro k ι μ hμ
    refine orientableGenusAtMost_lambda2Star_le (Γ.comap ι) μ (hΓ.comap ι) ?_
    intro i
    calc μ i ≤ 2 * π (ι i) := hμ i
      _ = 2 / (x.1.n : ℝ) := by rw [hπ (ι i)]; ring
  obtain ⟨hbal, hexp⟩ := DirectedCutInput.accepts_undirected_of_hereditary_lambda2Star
    x y hacc hbi hc hpi_half hk hκ (by positivity) hhered
  have hXi_le : ballEntropyProfile π (shadowGraph G (vertexCapacities G π)) ≤ 5 := by
    rw [shadowGraph_vertexCapacities_bidirected hbi π]
    have h1 := orientableGenusAtMost_ballEntropy_le hn2 hπ Γ hgn hΓ
    have hlog19 : Real.log (19 : ℝ) ≤ 5 * Real.log 2 := by
      calc Real.log (19 : ℝ) ≤ Real.log (2 ^ 5 : ℝ) :=
            Real.log_le_log (by norm_num) (by norm_num)
        _ = 5 * Real.log 2 := by rw [Real.log_pow]; norm_num
    have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    linarith
  have hprod :
      4032 * Real.pi * ((g : ℝ) + 1) * (2 / (x.1.n : ℝ)) *
          ballEntropyProfile π (shadowGraph G (vertexCapacities G π)) ≤
        (49 / 4 : ℝ) * (4032 * Real.pi * ((g : ℝ) + 1) / (x.1.n : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hXi_le
      (by positivity : 0 ≤ 4032 * Real.pi * ((g : ℝ) + 1) * (2 / (x.1.n : ℝ)))
    have h2 : 4032 * Real.pi * ((g : ℝ) + 1) * (2 / (x.1.n : ℝ)) * 5 =
        10 * (4032 * Real.pi * ((g : ℝ) + 1) / (x.1.n : ℝ)) := by ring
    have hnn : 0 ≤ 4032 * Real.pi * ((g : ℝ) + 1) / (x.1.n : ℝ) := by positivity
    linarith
  have hsqrt :
      Real.sqrt (4032 * Real.pi * ((g : ℝ) + 1) * (2 / (x.1.n : ℝ)) *
          ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) ≤
        (7 / 2 : ℝ) * Real.sqrt (4032 * Real.pi * ((g : ℝ) + 1) / (x.1.n : ℝ)) := by
    calc Real.sqrt (4032 * Real.pi * ((g : ℝ) + 1) * (2 / (x.1.n : ℝ)) *
            ballEntropyProfile π (shadowGraph G (vertexCapacities G π)))
        ≤ Real.sqrt ((49 / 4 : ℝ) * (4032 * Real.pi * ((g : ℝ) + 1) / (x.1.n : ℝ))) :=
          Real.sqrt_le_sqrt hprod
      _ = (7 / 2 : ℝ) * Real.sqrt (4032 * Real.pi * ((g : ℝ) + 1) / (x.1.n : ℝ)) := by
          rw [Real.sqrt_mul (by norm_num),
            show Real.sqrt (49 / 4 : ℝ) = 7 / 2 by
              rw [show (49 / 4 : ℝ) = (7 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hc_nn : 0 ≤ cutExpansionConst := by norm_num [cutExpansionConst]
  have hexp' : directedVertexExpansion G π S ≤
      7 * cutExpansionConst *
        Real.sqrt (4032 * Real.pi * ((g : ℝ) + 1) / (x.1.n : ℝ)) +
        cutExpansionConst * x.1.δ := by
    have hmul := mul_le_mul_of_nonneg_left hsqrt (by linarith : 0 ≤ 2 * cutExpansionConst)
    linarith
  have hbal_pos : 0 < min (π.measure S) (π.measure Sᶜ) :=
    lt_of_lt_of_le (by norm_num [cutBalanceConst]) hbal
  have hcard := min_outBoundary_card_le_of_directedVertexExpansion hπ S hexp' hbal_pos
  have hmul_sqrt : (x.1.n : ℝ) * Real.sqrt (4032 * Real.pi * ((g : ℝ) + 1) / (x.1.n : ℝ)) =
      Real.sqrt (4032 * Real.pi * ((g : ℝ) + 1) * (x.1.n : ℝ)) := by
    have hsn_ne : Real.sqrt (x.1.n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
    rw [Real.sqrt_div hCg_nn, Real.sqrt_mul hCg_nn]
    have hsq : Real.sqrt (x.1.n : ℝ) ^ 2 = (x.1.n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
    field_simp [hsn_ne]
    rw [hsq]
  have hcard_eq : (x.1.n : ℝ) *
      (7 * cutExpansionConst *
        Real.sqrt (4032 * Real.pi * ((g : ℝ) + 1) / (x.1.n : ℝ)) +
        cutExpansionConst * x.1.δ) =
      7 * cutExpansionConst *
        Real.sqrt (4032 * Real.pi * ((g : ℝ) + 1) * (x.1.n : ℝ)) +
        cutExpansionConst * (x.1.n : ℝ) * x.1.δ := by
    calc (x.1.n : ℝ) * (7 * cutExpansionConst *
            Real.sqrt (4032 * Real.pi * ((g : ℝ) + 1) / (x.1.n : ℝ)) +
            cutExpansionConst * x.1.δ)
        = 7 * cutExpansionConst *
            ((x.1.n : ℝ) * Real.sqrt (4032 * Real.pi * ((g : ℝ) + 1) / (x.1.n : ℝ))) +
            cutExpansionConst * (x.1.n : ℝ) * x.1.δ := by ring
      _ = 7 * cutExpansionConst *
            Real.sqrt (4032 * Real.pi * ((g : ℝ) + 1) * (x.1.n : ℝ)) +
            cutExpansionConst * (x.1.n : ℝ) * x.1.δ := by rw [hmul_sqrt]
  exact ⟨hbal, hexp', hcard.trans_eq hcard_eq⟩

/-- **Unconditional Planar `O(√n)` Balanced Vertex Separator** for `DirectedCutInput.accepts`:
exact `g = 0` specialization of `accepts_boundedGenus_unconditional` — from `IsPlanar Γ`
(`OrientableGenusAtMost Γ 0`) ALONE, every accepted output yields a constant-fraction balanced
`O(√n + n δ)` vertex separator. -/
theorem accepts_planar_unconditional (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.accepts x y) (hn4 : 4 ≤ x.1.n)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hπ : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ))
    (hc : x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2))
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3)
    (hΓ : IsPlanar Γ) :
    let G := x.1.toDigraph
    let π := x.1.toMeasure x.2
    let S : Finset (Fin x.1.n) := Output.cutSet y
    3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      directedVertexExpansion G π S ≤
        7 * cutExpansionConst * Real.sqrt (4032 * Real.pi / (x.1.n : ℝ)) +
          cutExpansionConst * x.1.δ ∧
      min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
        7 * cutExpansionConst * Real.sqrt (4032 * Real.pi * (x.1.n : ℝ)) +
          cutExpansionConst * (x.1.n : ℝ) * x.1.δ := by
  have h := accepts_boundedGenus_unconditional x y hacc hn4 hbi hπ hc hk hκ (Nat.zero_le _) hΓ
  simpa using h

/-- **Unconditional Planar Word-RAM `TDirectedSpectralCut` Corollary**:
from `IsPlanar Γ` alone, produces constant-fraction balanced `O(√n + n δ)` vertex separators
in near-linear time. -/
theorem tDirectedSpectralCut_planar_unconditional
    (a : ℕ) (h_alg : TDirectedSpectralCut a) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
        x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        IsPlanar Γ →
          3 / (5 * cutBalanceConst) ≤
              min ((x.1.toMeasure x.2).measure (Output.cutSet y))
                ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) ∧
            directedVertexExpansion x.1.toDigraph (x.1.toMeasure x.2) (Output.cutSet y) ≤
              7 * cutExpansionConst * Real.sqrt (4032 * Real.pi / (x.1.n : ℝ)) +
                cutExpansionConst * x.1.δ ∧
            min ((x.1.toDigraph.outBoundary (Output.cutSet y)).card : ℝ)
                ((x.1.toDigraph.outBoundary (Output.cutSet y)ᶜ).card : ℝ) ≤
              7 * cutExpansionConst * Real.sqrt (4032 * Real.pi * (x.1.n : ℝ)) +
                cutExpansionConst * (x.1.n : ℝ) * x.1.δ)) a :=
  h_alg.mono (fun x y hacc =>
    ⟨hacc, fun hn4 {_Γ} hbi hπ hc hk hκ hΓ =>
      accepts_planar_unconditional x y hacc hn4 hbi hπ hc hk hκ hΓ⟩)

/-- **Unconditional Exact Zero-Log Bounded-Orientable-Genus Word-RAM `TDirectedSpectralCut`
Corollary**: from `OrientableGenusAtMost Γ g` (`g ≤ n`, ALL `g : ℕ`!) alone, produces
constant-fraction balanced exact `O(√((g + 1) n) + n δ)` vertex separators in near-linear time
with ZERO `log g` factor! -/
theorem tDirectedSpectralCut_boundedGenus_unconditional
    (a : ℕ) (h_alg : TDirectedSpectralCut a) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
        x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        ∀ {g : ℕ}, g ≤ x.1.n → OrientableGenusAtMost Γ g →
          3 / (5 * cutBalanceConst) ≤
              min ((x.1.toMeasure x.2).measure (Output.cutSet y))
                ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) ∧
            directedVertexExpansion x.1.toDigraph (x.1.toMeasure x.2) (Output.cutSet y) ≤
              7 * cutExpansionConst *
                Real.sqrt (4032 * Real.pi * ((g : ℝ) + 1) / (x.1.n : ℝ)) +
                cutExpansionConst * x.1.δ ∧
            min ((x.1.toDigraph.outBoundary (Output.cutSet y)).card : ℝ)
                ((x.1.toDigraph.outBoundary (Output.cutSet y)ᶜ).card : ℝ) ≤
              7 * cutExpansionConst *
                Real.sqrt (4032 * Real.pi * ((g : ℝ) + 1) * (x.1.n : ℝ)) +
                cutExpansionConst * (x.1.n : ℝ) * x.1.δ)) a :=
  h_alg.mono (fun x y hacc =>
    ⟨hacc, fun hn4 {_Γ} hbi hπ hc hk hκ {_g} hgn hΓ =>
      accepts_boundedGenus_unconditional x y hacc hn4 hbi hπ hc hk hκ hgn hΓ⟩)

end Formalgo.Algorithms.DirectedSpectralCuts.Math
