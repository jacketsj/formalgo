import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.SketchLoops

set_option linter.all false

/-!
# Compiled Word-RAM Π-Space Matrix-Exponential Sketcher (`SketchRegion.lean`)
Top-level Rademacher `tapeFraction` bridge, adaptive SDD risk + soundness, and
the master theorem `sketchRegion (a : ℕ)`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.DirectedSpectral

open Engine MachineKit.Control MachineKit.Control.Layout
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Math
open BlockFlow.Word.Program
open BlockFlow.Word.Applications.Direct
open BlockFlow.Word.Params.Primitives
open scoped Matrix

/-! ### 8.3 Rademacher `tapeFraction` Bridge, Component Cost Bounds, & Parameter Sizing -/

open scoped Classical in
/-- Exact bridge from `tapeFraction` on `N ≥ k * n` fair bits to `radMatProb` on `k × n` Rademacher bits. -/
private theorem tapeFraction_radMatProb_le {n k N : ℕ} (hn : 0 < n) (hN : k * n ≤ N)
    (P : (Fin k → Fin n → Bool) → Prop) :
    (Formalgo.Algorithms.BlockConvexFlow.tapeFraction N
      (fun bs => P (fun j v => bs.getD (j.val * n + v.val) false)) : ℝ) ≤
      radMatProb (k := k) (d := n) P := by
  -- Step 1: exact equality at length `k * n`.
  have hbase : (Formalgo.Algorithms.BlockConvexFlow.tapeFraction (k * n)
      (fun bs => P (fun j v => bs.getD (j.val * n + v.val) false)) : ℝ) =
      radMatProb (k := k) (d := n) P := by
    let e : (Fin (k * n) → Fin 2) ≃ (Fin k → Fin n → Bool) :=
      { toFun := fun b j v =>
          finTwoEquiv (b ⟨j.val * n + v.val, by
            calc j.val * n + v.val < j.val * n + n := Nat.add_lt_add_left v.isLt _
              _ = (j.val + 1) * n := by ring
              _ ≤ k * n := Nat.mul_le_mul_right n j.isLt⟩)
        invFun := fun G idx =>
          finTwoEquiv.symm (G ⟨idx.val / n, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm n k]; exact idx.isLt)⟩
                              ⟨idx.val % n, Nat.mod_lt _ hn⟩)
        left_inv := fun b => by
          ext idx; simp only [Equiv.symm_apply_apply]
          congr 1; exact congrArg b (Fin.ext (Nat.div_add_mod' idx.val n))
        right_inv := fun G => by
          ext j v; simp only [Equiv.apply_symm_apply]
          congr 1 <;> apply Fin.ext
          · dsimp only; rw [Nat.mul_comm j.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
          · dsimp only; rw [Nat.mul_comm j.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt] }
    have hcard : (Finset.univ.filter fun b : Fin (k * n) → Fin 2 =>
          P (fun j v => ((List.ofFn b).map finTwoEquiv).getD (j.val * n + v.val) false)).card =
        (Finset.univ.filter fun G : Fin k → Fin n → Bool => P G).card := by
      refine Finset.card_bij (fun b _ => e b) ?_ ?_ ?_
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        have heq : (fun (j : Fin k) (v : Fin n) =>
            ((List.ofFn b).map finTwoEquiv).getD (j.val * n + v.val) false) = e b := by
          ext j v
          have hlt : j.val * n + v.val < k * n := by
            calc j.val * n + v.val < j.val * n + n := Nat.add_lt_add_left v.isLt _
              _ = (j.val + 1) * n := by ring
              _ ≤ k * n := Nat.mul_le_mul_right n j.isLt
          rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map, List.getElem_ofFn]
          rfl
        rwa [← heq]
      · intro b1 _ b2 _ hab; exact e.injective hab
      · intro G hG
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG
        refine ⟨e.symm G, ?_, e.apply_symm_apply G⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have heq : (fun (j : Fin k) (v : Fin n) =>
            ((List.ofFn (e.symm G)).map finTwoEquiv).getD (j.val * n + v.val) false) = G := by
          ext j v
          have hlt : j.val * n + v.val < k * n := by
            calc j.val * n + v.val < j.val * n + n := Nat.add_lt_add_left v.isLt _
              _ = (j.val + 1) * n := by ring
              _ ≤ k * n := Nat.mul_le_mul_right n j.isLt
          rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map, List.getElem_ofFn]
          change e (e.symm G) j v = G j v
          rw [e.apply_symm_apply]
        rwa [heq]
    unfold Formalgo.Algorithms.BlockConvexFlow.tapeFraction radMatProb
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat, hcard, ← pow_mul, Nat.mul_comm n k]
  -- Step 2: extend to any `N ≥ k * n` via `tapeFraction_cond_slice_le` at `off = 0, len = k * n`.
  have hcond := tapeFraction_cond_slice_le (N := N) (off := 0) (len := k * n) (by omega)
    (fun _ sl => P (fun j v => sl.getD (j.val * n + v.val) false))
    (radMatProb (k := k) (d := n) P)
    (fun _ _ => le_of_eq hbase)
  have hmono : Formalgo.Algorithms.BlockConvexFlow.tapeFraction N
      (fun bs => P (fun j v => bs.getD (j.val * n + v.val) false)) ≤
      Formalgo.Algorithms.BlockConvexFlow.tapeFraction N
      (fun bs => P (fun j v => ((bs.drop 0).take (k * n)).getD (j.val * n + v.val) false)) := by
    apply Formalgo.Algorithms.BlockConvexFlow.tapeFraction_mono
    intro bs _ hP
    have heq : (fun (j : Fin k) (v : Fin n) => ((bs.drop 0).take (k * n)).getD (j.val * n + v.val) false) =
        (fun j v => bs.getD (j.val * n + v.val) false) := by
      ext j v
      have hlt : j.val * n + v.val < k * n := by
        calc j.val * n + v.val < j.val * n + n := Nat.add_lt_add_left v.isLt _
          _ = (j.val + 1) * n := by ring
          _ ≤ k * n := Nat.mul_le_mul_right n j.isLt
      simp only [List.drop_zero, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hlt]
    rwa [heq]
  exact (Rat.cast_le.mpr hmono).trans hcond

private theorem radMatProb_dec_congr {k d : ℕ} (P : (Fin k → Fin d → Bool) → Prop)
    (d1 d2 : DecidablePred P) :
    @radMatProb k d P d1 = @radMatProb k d P d2 := by
  unfold radMatProb
  congr 2
  exact congrArg Finset.card (@Finset.filter_congr_decidable _ Finset.univ P d1 d2)

open scoped Classical in
private theorem tapeFraction_or_le (N : ℕ) (P Q : List Bool → Prop) :
    Formalgo.Algorithms.BlockConvexFlow.tapeFraction N (fun bs => P bs ∨ Q bs) ≤
      Formalgo.Algorithms.BlockConvexFlow.tapeFraction N P +
      Formalgo.Algorithms.BlockConvexFlow.tapeFraction N Q := by
  unfold Formalgo.Algorithms.BlockConvexFlow.tapeFraction
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  norm_cast
  have hsub : (Finset.univ.filter fun bits : Fin N → Fin 2 =>
        P ((List.ofFn bits).map finTwoEquiv) ∨ Q ((List.ofFn bits).map finTwoEquiv)) ⊆
      (Finset.univ.filter fun bits : Fin N → Fin 2 => P ((List.ofFn bits).map finTwoEquiv)) ∪
      (Finset.univ.filter fun bits : Fin N → Fin 2 => Q ((List.ofFn bits).map finTwoEquiv)) := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hb ⊢
    exact hb
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  refine (le_of_eq (congrArg Finset.card (Finset.filter_congr_decidable _ _ _))).trans
    (hcard.trans (le_of_eq ?_))
  exact congrArg₂ (· + ·)
    (congrArg Finset.card (Finset.filter_congr_decidable _ _ _))
    (congrArg Finset.card (Finset.filter_congr_decidable _ _ _))

private theorem sketchRunFn_eq (a C_tS d_tS : ℕ) (sddRun : List ℕ × List ℕ → Output)
    (raw xs : List ℕ)
    (prep : SketchPreproc) (hprep : sketchPreprocess a C_tS d_tS raw = prep)
    (init : (ℕ × List ℕ × List ℕ) × SketchPreproc × List ℕ)
    (hinit : sketchInitYFn (prep, xs) = init)
    (segFin : SegState)
    (hseg : Countdown.run segDone (segStepFn sddRun) prep.1.1.2.2.2
      ((prep.1.1.2.2.2, 0, init.1.1), init.1.2, init.2) = segFin) :
    sketchRunFn a C_tS d_tS sddRun (raw, xs) = sketchPackFn segFin := by
  subst hprep; subst hinit; subst hseg; rfl

/-- Helper: startup Π-Frobenius norm lower bound `1 / 8 ≤ ‖𝒫 · diag(q) · G‖_Π`. -/
private theorem sketch_yExact0_frob_lo {n k : ℕ} (hn_pos : 0 < n) (hk_pos : 0 < k)
    (π : ProbMeasure n) (vTop : Fin n → ℝ)
    (hv_unit : ∑ i : Fin n, (vTop i) ^ 2 = 1) (hv_U : projU π *ᵥ vTop = vTop)
    (G : Fin k → Fin n → Bool)
    (hanti : (k : ℝ) / 48 ≤ ∑ j : Fin k, (radDot vTop (G j)) ^ 2)
    (q : Fin n → ℝ) {δ_sqrt ζ : ℝ} (hδ_nn : 0 ≤ δ_sqrt) (hζ_le4 : ζ ≤ 1 / 4)
    (hq_err : ∀ v : Fin n, |Real.sqrt (π v) * q v - 1| ≤ δ_sqrt)
    (hδsq_le : δ_sqrt ≤ ζ / (1000 * Real.sqrt (n : ℝ))) :
    (1 / 8 : ℝ) ≤ piFrobNorm π (piProj π * (Matrix.diagonal q * radMatrix G)) := by
  set Y_exact0 : Matrix (Fin n) (Fin k) ℝ := piProj π * (Matrix.diagonal q * radMatrix G)
  set W0 := piSqrt π * Y_exact0
  set W0e := projU π * radMatrix G
  have hW0_eq : W0 = projU π * (Matrix.diagonal (fun v => Real.sqrt (π v) * q v) * radMatrix G) := by
    dsimp only [W0, Y_exact0]
    rw [← Matrix.mul_assoc, piSqrt_mul_piProj, Matrix.mul_assoc, ← Matrix.mul_assoc (piSqrt π),
      piSqrt, Matrix.diagonal_mul_diagonal]
  have hW0_diff : frobNorm (W0 - W0e) ≤ δ_sqrt * Real.sqrt ((n : ℝ) * (k : ℝ)) := by
    have h1 : W0 - W0e = projU π * (Matrix.diagonal (fun v => Real.sqrt (π v) * q v - 1) * radMatrix G) := by
      rw [hW0_eq]
      have hI : W0e = projU π * (Matrix.diagonal (fun _ : Fin n => (1 : ℝ)) * radMatrix G) := by
        simp [W0e, Matrix.diagonal_one]
      conv_lhs => arg 2; rw [hI]
      rw [← Matrix.mul_sub, ← Matrix.sub_mul, ← Matrix.diagonal_sub]
    rw [h1]
    have hP := piFrobNorm_piProj_mul_le π
      (piInvSqrt π * (Matrix.diagonal (fun v => Real.sqrt (π v) * q v - 1) * radMatrix G))
    unfold piFrobNorm at hP
    rw [← Matrix.mul_assoc, piSqrt_mul_piProj, Matrix.mul_assoc,
      ← Matrix.mul_assoc (piSqrt π), piSqrt_mul_piInvSqrt, Matrix.one_mul] at hP
    have hP' : frobNorm (projU π * (Matrix.diagonal (fun v => Real.sqrt (π v) * q v - 1) * radMatrix G)) ≤
        frobNorm (Matrix.diagonal (fun v => Real.sqrt (π v) * q v - 1) * radMatrix G) := by
      simpa [Matrix.mul_assoc, piSqrt_mul_piInvSqrt] using hP
    have hsq : frobSq (Matrix.diagonal (fun v => Real.sqrt (π v) * q v - 1) * radMatrix G) ≤
        δ_sqrt ^ 2 * ((n : ℝ) * (k : ℝ)) := by
      unfold frobSq
      calc _ ≤ ∑ _i : Fin n, ∑ _j : Fin k, δ_sqrt ^ 2 := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            have he : (Matrix.diagonal (fun v => Real.sqrt (π v) * q v - 1) * radMatrix G) i j =
                (Real.sqrt (π i) * q i - 1) * radSign (G j i) := by
              simp [Matrix.mul_apply, Matrix.diagonal_apply, radMatrix]
            rw [he, mul_pow]
            have hr1 : (radSign (G j i)) ^ 2 = 1 := by cases G j i <;> norm_num [radSign]
            rw [hr1, mul_one, ← sq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (Real.sqrt (π i) * q i - 1)]) (hq_err i)
        _ = δ_sqrt ^ 2 * ((n : ℝ) * (k : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    calc _ ≤ Real.sqrt (δ_sqrt ^ 2 * ((n : ℝ) * (k : ℝ))) := hP'.trans (Real.sqrt_le_sqrt hsq)
      _ = δ_sqrt * Real.sqrt ((n : ℝ) * (k : ℝ)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hδ_nn]
  have hW0e_lo : Real.sqrt ((k : ℝ) / 48) ≤ frobNorm W0e := by
    have hcol : ∀ j : Fin k, vTop ⬝ᵥ (fun i => W0e i j) = radDot vTop (G j) := by
      intro j
      have hPs : (projU π).IsSymm := projU_isSymm π
      have hdot : vTop ⬝ᵥ (fun i => W0e i j) = (projU π *ᵥ vTop) ⬝ᵥ (fun i => radMatrix G i j) := by
        simp only [W0e, dotProduct, Matrix.mul_apply, Matrix.mulVec]
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro l _; rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _
        have hE : projU π i l = projU π l i := congr_fun (congr_fun hPs.eq l) i
        rw [hE]; ring
      rw [hdot, hv_U]; simp [dotProduct, radDot, radMatrix]
    have hsq : (k : ℝ) / 48 ≤ frobSq W0e := by
      calc (k : ℝ) / 48 ≤ ∑ j : Fin k, (radDot vTop (G j)) ^ 2 := hanti
        _ = ∑ j : Fin k, (vTop ⬝ᵥ fun i => W0e i j) ^ 2 := by
            apply Finset.sum_congr rfl; intro j _; rw [hcol j]
        _ ≤ ∑ j : Fin k, ∑ i : Fin n, (W0e i j) ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) vTop (fun i => W0e i j)
            rwa [hv_unit, one_mul] at hcs
        _ = frobSq W0e := Finset.sum_comm
    exact Real.sqrt_le_sqrt hsq
  have hsk_lo : Real.sqrt (k : ℝ) / 7 ≤ Real.sqrt ((k : ℝ) / 48) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 7), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7),
      ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg _; nlinarith
  have hdiff_hi : δ_sqrt * Real.sqrt ((n : ℝ) * (k : ℝ)) ≤ Real.sqrt (k : ℝ) / 1000 := by
    rw [Real.sqrt_mul (Nat.cast_nonneg n)]
    have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos))
    have hmul : δ_sqrt * Real.sqrt (n : ℝ) ≤ ζ / 1000 := by
      have := mul_le_mul_of_nonneg_right hδsq_le (Real.sqrt_nonneg (n : ℝ))
      refine this.trans_eq ?_; field_simp [hsn_ne]
    calc δ_sqrt * (Real.sqrt (n : ℝ) * Real.sqrt (k : ℝ))
        = (δ_sqrt * Real.sqrt (n : ℝ)) * Real.sqrt (k : ℝ) := by ring
      _ ≤ (ζ / 1000) * Real.sqrt (k : ℝ) := mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg _)
      _ ≤ (1 / 1000) * Real.sqrt (k : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      _ = Real.sqrt (k : ℝ) / 1000 := by ring
  have htri := (abs_le.mp (abs_frobNorm_sub_le W0 W0e)).1
  have hsk1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
    simpa using Real.sqrt_le_sqrt this
  change (1 / 8 : ℝ) ≤ frobNorm W0
  linarith

/-- Helper: operator norm bound `‖E_π Z‖_Π ≤ 3 ‖Z‖_Π` for `E_π = Π^{-1/2} exp(C / b) Π^{1/2}`. -/
private theorem sketch_exp_piFrobNorm_le3 (a : ℕ) (S : SketchInstance) (hV : S.Valid)
    (Z : Matrix (Fin S.n) (Fin (mkSketchParams a S).k_JL) ℝ) :
    let π := S.probMeasure hV
    let P := mkSketchParams a S
    let C := mmwuExpMatU S.digraph π S.σReal S.ε₀Real S.κReal S.ηReal S.xReal S.dReal
    let E_pi := piInvSqrt π * NormedSpace.exp (((1 : ℝ) / P.b) • C) * piSqrt π
    piFrobNorm π (E_pi * Z) ≤ 3 * piFrobNorm π Z := by
  intro π P C E_pi
  have hb_pos : 0 < P.b := by dsimp [P, mkSketchParams, SketchInstance.numSegs]; omega
  have hC_bds := mmwuExpMatU_bounds S.digraph π hV.σ_pos hV.ε₀_nonneg hV.κ_pos hV.η_nonneg
    (fun s e => S.xReal_nonneg s e) (fun s v => S.dReal_nonneg s v)
  set X_U := ((1 : ℝ) / P.b) • C
  have hX_psd : X_U.PosSemidef := hC_bds.1.smul (by positivity)
  have hηtb := eta_t_div_two_b_le_one a S hV
  have hX_le1 : ((1 : Matrix (Fin S.n) (Fin S.n) ℝ) - X_U).PosSemidef := by
    have h1 : (1 : Matrix (Fin S.n) (Fin S.n) ℝ) - X_U =
        ((1 - S.ηReal * (S.t : ℝ) / (2 * (P.b : ℝ))) • (1 : Matrix (Fin S.n) (Fin S.n) ℝ)) +
        ((1 : ℝ) / P.b) • (((S.ηReal * (S.t : ℝ) / 2) • (1 : Matrix (Fin S.n) (Fin S.n) ℝ)) - C) := by
      rw [smul_sub, smul_smul]; ext i j; simp only [X_U, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]; split_ifs <;> ring
    rw [h1]
    exact (Matrix.PosSemidef.one.smul (by linarith)).add (hC_bds.2.smul (by positivity))
  have hHerm := hX_psd.1
  let U : Matrix (Fin S.n) (Fin S.n) ℝ := hHerm.eigenvectorUnitary
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
  have hUsU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU_frob : ∀ M : Matrix (Fin S.n) (Fin P.k_JL) ℝ, frobSq (U * M) = frobSq M := by
    intro M; rw [frobSq_eq_trace_mul_transpose, frobSq_eq_trace_mul_transpose, Matrix.transpose_mul]
    have hUt : Uᵀ = star U := rfl; rw [hUt]
    calc (U * M * (Mᵀ * star U)).trace = (U * (M * Mᵀ * star U)).trace := by simp only [Matrix.mul_assoc]
      _ = (M * Mᵀ * star U * U).trace := Matrix.trace_mul_comm _ _
      _ = (M * Mᵀ).trace := by rw [Matrix.mul_assoc (M * Mᵀ), hUsU, Matrix.mul_one]
  have hUs_frob : ∀ M : Matrix (Fin S.n) (Fin P.k_JL) ℝ, frobSq (star U * M) = frobSq M := by
    intro M; rw [← hU_frob (star U * M), ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have heig_le1 : ∀ i : Fin S.n, hHerm.eigenvalues i ≤ 1 := by
    intro i
    have hspec : X_U = U * Matrix.diagonal hHerm.eigenvalues * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hHerm.spectral_theorem
    have h1U : (1 : Matrix (Fin S.n) (Fin S.n) ℝ) = U * Matrix.diagonal (fun _ => (1 : ℝ)) * star U := by
      simp [Matrix.diagonal_one, hUU]
    have hdiag : (U * Matrix.diagonal (fun j => 1 - hHerm.eigenvalues j) * star U).PosSemidef := by
      have heq : (1 : Matrix (Fin S.n) (Fin S.n) ℝ) - X_U =
          U * Matrix.diagonal (fun j => 1 - hHerm.eigenvalues j) * star U := by
        rw [h1U]; conv_lhs => arg 2; rw [hspec]
        rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
      rwa [← heq]
    have hD := (Matrix.IsUnit.posSemidef_star_right_conjugate_iff
      (Unitary.isUnit_coe (U := hHerm.eigenvectorUnitary))).mp hdiag
    linarith [Matrix.posSemidef_diagonal_iff.mp hD i]
  have he3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have hEZ : piSqrt π * (E_pi * Z) =
      U * (Matrix.diagonal (fun i => Real.exp (hHerm.eigenvalues i)) * (star U * (piSqrt π * Z))) := by
    have h1 : piSqrt π * (E_pi * Z) = NormedSpace.exp X_U * (piSqrt π * Z) := by
      dsimp only [E_pi, X_U]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, piSqrt_mul_piInvSqrt,
        Matrix.one_mul, Matrix.mul_assoc]
    rw [h1, exp_isHermitian_spectral hHerm]; simp only [U, Matrix.mul_assoc]
  have hsq : frobSq (piSqrt π * (E_pi * Z)) ≤ 9 * frobSq (piSqrt π * Z) := by
    rw [hEZ, hU_frob, ← hUs_frob (piSqrt π * Z)]
    unfold frobSq; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hent : (Matrix.diagonal (fun r => Real.exp (hHerm.eigenvalues r)) * (star U * (piSqrt π * Z))) i j =
        Real.exp (hHerm.eigenvalues i) * (star U * (piSqrt π * Z)) i j := by
      simp [Matrix.mul_apply, Matrix.diagonal_apply]
    rw [hent, mul_pow]
    have he_le : Real.exp (hHerm.eigenvalues i) ≤ 3 := (Real.exp_le_exp.mpr (heig_le1 i)).trans he3
    exact mul_le_mul_of_nonneg_right (by nlinarith [Real.exp_pos (hHerm.eigenvalues i)]) (sq_nonneg _)
  calc piFrobNorm π (E_pi * Z) = Real.sqrt (frobSq (piSqrt π * (E_pi * Z))) := rfl
    _ ≤ Real.sqrt (9 * frobSq (piSqrt π * Z)) := Real.sqrt_le_sqrt hsq
    _ = 3 * piFrobNorm π Z := by rw [Real.sqrt_mul (by norm_num)]; norm_num; rfl

/-- Helper: unconditional RHS bound on the replayed Taylor state for any `(idx, pref)`. -/
private theorem sketchReplay_rhs_bound (a C_tS d_tS : ℕ) (S : SketchInstance) (hV : S.Valid)
    (prep : SketchPreproc) (hprep : SketchPreprocSpec a C_tS d_tS S prep)
    (sddRun : List ℕ × List ℕ → Output) (idx : ℕ) (hidx : idx < (mkSketchParams a S).N_sdd)
    (pref : List Bool) :
    let P := mkSketchParams a S
    have ht_pos : 0 < S.t := by
      by_contra h0; have : S.t = 0 := by omega
      have hN0 : (mkSketchParams a S).N_sdd = 0 := by dsimp [mkSketchParams]; rw [this, Nat.mul_zero]
      omega
    have hk_pos : 0 < P.k_JL := by
      dsimp [P, mkSketchParams]
      have : 1 ≤ S.D_ζ ^ 2 := Nat.pow_pos (by have := hV.D_ζ_ge4; omega)
      have : 4 ≤ Nat.clog 2 (10 * S.n ^ 2) + (a + 2) * Nat.clog 2 S.R + 4 := by omega
      nlinarith
    let col : Fin P.k_JL := ⟨(idx / S.t) % P.k_JL, Nat.mod_lt _ hk_pos⟩
    let r := ((idx / S.t) / P.k_JL) % P.d_Tay
    let seg := ((idx / S.t) / P.k_JL) / P.d_Tay
    let xsp := pref.map fun b => if b then 1 else 0
    let init_p := sketchInitYFn (prep, xsp)
    let seg_p := Countdown.run segDone (segStepFn sddRun) seg ((P.b, 0, init_p.1.1), init_p.1.2, (prep, xsp))
    let tay_p := Countdown.run taylorDone (taylorStepFn sddRun) r
      ((P.d_Tay, 1, seg_p.1.2.1, seg_p.1.2.2), (seg_p.2.1, seg_p.2.1), (prep, xsp))
    let rhs := colRhsOf S P.k_JL prep.2.2.1 tay_p.2.1.1.1 tay_p.2.1.1.2 col
    ∀ v : Fin S.n, rhs.1 v ≤ 2 * S.D_π * S.D_π * P.yCap ∧ rhs.2 v ≤ 2 * S.D_π * S.D_π * P.yCap := by
  intro P ht_pos hk_pos col r seg xsp init_p seg_p tay_p rhs
  have hDY_pos : 0 < P.D_Y := by
    have : 2 * P.N_sdd + S.R + 2 ≤ P.D_Y := le_max_right _ _; omega
  have hpi_sum : ∑ v : Fin S.n, prep.2.2.1.getD v.val 0 = S.D_π := by
    rw [← hV.piNum_sum]; apply Finset.sum_congr rfl; intro v _; exact hprep.piL_get v
  have hinit_meta : init_p.1.2.1.length = S.n * P.k_JL ∧ init_p.1.2.2.length = S.n * P.k_JL ∧
      (∀ w ∈ init_p.1.2.1, w ≤ P.yCap) ∧ (∀ w ∈ init_p.1.2.2, w ≤ P.yCap) := by
    dsimp only [init_p, sketchInitYFn]
    rw [hprep.n_eq, hprep.Dπ_eq, hprep.k_eq, hprep.Dq_eq, hprep.DY_eq, hprep.yCap_eq]
    refine ⟨by simp [sketchNormKeepFn, P], by simp [sketchNormKeepFn, P], ?_, ?_⟩
    · intro w hw; simp only [sketchNormKeepFn, List.mem_map, List.mem_range] at hw
      obtain ⟨i, _, rfl⟩ := hw; unfold cenRescalePosWord; dsimp only [P]; split_ifs <;> omega
    · intro w hw; simp only [sketchNormKeepFn, List.mem_map, List.mem_range] at hw
      obtain ⟨i, _, rfl⟩ := hw; unfold cenRescaleNegWord; dsimp only [P]; split_ifs <;> omega
  have hseg_inv := seg_yCap_inv sddRun seg ((P.b, 0, init_p.1.1), init_p.1.2, (prep, xsp))
    (hinit_meta.1.trans hinit_meta.2.1.symm)
    (by rw [hprep.yCap_eq]; exact hinit_meta.2.2.1) (by rw [hprep.yCap_eq]; exact hinit_meta.2.2.2)
  dsimp only at hseg_inv
  rw [hprep.yCap_eq] at hseg_inv
  have htay_inv := taylor_yCap_inv sddRun r
    ((P.d_Tay, 1, seg_p.1.2.1, seg_p.1.2.2), (seg_p.2.1, seg_p.2.1), (prep, xsp))
    (by rw [hseg_inv.2.1, hseg_inv.2.2.1, hinit_meta.1, hinit_meta.2.1])
    (by rw [hprep.yCap_eq]; exact hseg_inv.2.2.2.1) (by rw [hprep.yCap_eq]; exact hseg_inv.2.2.2.2)
    (by rw [hprep.yCap_eq]; exact hseg_inv.2.2.2.1) (by rw [hprep.yCap_eq]; exact hseg_inv.2.2.2.2)
  have hvCap : ∀ i, tay_p.2.1.1.1.getD i 0 ≤ P.yCap ∧ tay_p.2.1.1.2.getD i 0 ≤ P.yCap := by
    rw [hprep.yCap_eq] at htay_inv
    intro i; constructor
    · by_cases h : i < tay_p.2.1.1.1.length
      · rw [List.getD_eq_getElem _ _ h]; exact htay_inv.1 _ (List.getElem_mem h)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
    · by_cases h : i < tay_p.2.1.1.2.length
      · rw [List.getD_eq_getElem _ _ h]; exact htay_inv.2.1 _ (List.getElem_mem h)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
  exact (rhsTab_spec hV.D_π_pos hDY_pos col prep.2.2.1 tay_p.2.1.1.1 tay_p.2.1.1.2
    (S.probMeasure hV) (fun v => by rw [hprep.piL_get v]; rfl) hpi_sum hvCap).1

/-- Deterministic replay `SDDInput` at call index `idx < P.N_sdd` from tape prefix `pref`. -/
private def sketchReplaySDDInput (a C_tS d_tS : ℕ) (S : SketchInstance) (hV : S.Valid)
    (prep : SketchPreproc) (hprep : SketchPreprocSpec a C_tS d_tS S prep)
    (sddRun : List ℕ × List ℕ → Output) (idx : ℕ) (hidx : idx < (mkSketchParams a S).N_sdd)
    (pref : List Bool) : SDDInput :=
  let P := mkSketchParams a S
  have ht_pos : 0 < S.t := by
    by_contra h0; have : S.t = 0 := by omega
    have hN0 : (mkSketchParams a S).N_sdd = 0 := by dsimp [mkSketchParams]; rw [this, Nat.mul_zero]
    omega
  have hk_pos : 0 < P.k_JL := by
    dsimp [P, mkSketchParams]
    have : 1 ≤ S.D_ζ ^ 2 := Nat.pow_pos (by have := hV.D_ζ_ge4; omega)
    have : 4 ≤ Nat.clog 2 (10 * S.n ^ 2) + (a + 2) * Nat.clog 2 S.R + 4 := by omega
    nlinarith
  let s : Fin S.t := ⟨idx % S.t, Nat.mod_lt _ ht_pos⟩
  let col : Fin P.k_JL := ⟨(idx / S.t) % P.k_JL, Nat.mod_lt _ hk_pos⟩
  let r := ((idx / S.t) / P.k_JL) % P.d_Tay
  let seg := ((idx / S.t) / P.k_JL) / P.d_Tay
  let xsp := pref.map fun b => if b then 1 else 0
  let init_p := sketchInitYFn (prep, xsp)
  let seg_p := Countdown.run segDone (segStepFn sddRun) seg ((P.b, 0, init_p.1.1), init_p.1.2, (prep, xsp))
  let tay_p := Countdown.run taylorDone (taylorStepFn sddRun) r
    ((P.d_Tay, 1, seg_p.1.2.1, seg_p.1.2.2), (seg_p.2.1, seg_p.2.1), (prep, xsp))
  let rhs := colRhsOf S P.k_JL prep.2.2.1 tay_p.2.1.1.1 tay_p.2.1.1.2 col
  let I := sketchSDDInstance S s P.D_Y P.D_Y prep.1.2.2.2.1 rhs.1 rhs.2
  have hrhs_b := sketchReplay_rhs_bound a C_tS d_tS S hV prep hprep sddRun idx hidx pref
  have hIv := sketchSDDInstance_uncond_valid a C_tS d_tS S hV s rhs.1 rhs.2 hrhs_b
  ⟨I, by dsimp [I]; rw [hprep.sddIters_eq]; exact hIv.1⟩

private theorem sketchReplaySDDInput_props (a C_tS d_tS : ℕ) (S : SketchInstance) (hV : S.Valid)
    (prep : SketchPreproc) (hprep : SketchPreprocSpec a C_tS d_tS S prep)
    (sddRun : List ℕ × List ℕ → Output) (idx : ℕ) (hidx : idx < (mkSketchParams a S).N_sdd)
    (pref : List Bool) :
    let I := sketchReplaySDDInput a C_tS d_tS S hV prep hprep sddRun idx hidx pref
    C_tS * PublicInput.size I * (logScale I) ^ d_tS ≤ prep.1.2.2.2.2.1 ∧
    2 * (mkSketchParams a S).N_sdd + S.R + 2 ≤ PublicInput.R I := by
  intro I
  set P := mkSketchParams a S
  have ht_pos : 0 < S.t := by
    by_contra h0; have : S.t = 0 := by omega
    have hN0 : (mkSketchParams a S).N_sdd = 0 := by dsimp [mkSketchParams]; rw [this, Nat.mul_zero]
    omega
  have hk_pos : 0 < P.k_JL := by
    dsimp [P, mkSketchParams]
    have : 1 ≤ S.D_ζ ^ 2 := Nat.pow_pos (by have := hV.D_ζ_ge4; omega)
    have : 4 ≤ Nat.clog 2 (10 * S.n ^ 2) + (a + 2) * Nat.clog 2 S.R + 4 := by omega
    nlinarith
  set s : Fin S.t := ⟨idx % S.t, Nat.mod_lt _ ht_pos⟩
  set col : Fin P.k_JL := ⟨(idx / S.t) % P.k_JL, Nat.mod_lt _ hk_pos⟩
  set r := ((idx / S.t) / P.k_JL) % P.d_Tay
  set seg := ((idx / S.t) / P.k_JL) / P.d_Tay
  set xsp := pref.map fun b => if b then 1 else 0
  set init_p := sketchInitYFn (prep, xsp)
  set seg_p := Countdown.run segDone (segStepFn sddRun) seg ((P.b, 0, init_p.1.1), init_p.1.2, (prep, xsp))
  set tay_p := Countdown.run taylorDone (taylorStepFn sddRun) r
    ((P.d_Tay, 1, seg_p.1.2.1, seg_p.1.2.2), (seg_p.2.1, seg_p.2.1), (prep, xsp))
  set rhs := colRhsOf S P.k_JL prep.2.2.1 tay_p.2.1.1.1 tay_p.2.1.1.2 col
  have hrhs_b := sketchReplay_rhs_bound a C_tS d_tS S hV prep hprep sddRun idx hidx pref
  have hIv := sketchSDDInstance_uncond_valid a C_tS d_tS S hV s rhs.1 rhs.2 hrhs_b
  dsimp only at hIv
  constructor
  · change C_tS * ((S.n + S.m + 1) * (prep.1.2.2.2.1 + 1)) *
      (Nat.clog 2 (sketchSDDInstance S s P.D_Y P.D_Y prep.1.2.2.2.1 rhs.1 rhs.2).R + 1) ^ d_tS ≤
      prep.1.2.2.2.2.1
    rw [hprep.sddSliceLen_eq, hprep.sddIters_eq]
    exact hIv.2.2.2
  · change 2 * P.N_sdd + S.R + 2 ≤ (sketchSDDInstance S s P.D_Y P.D_Y prep.1.2.2.2.1 rhs.1 rhs.2).R
    rw [hprep.sddIters_eq]; exact hIv.2.2.1

/-- Helper: tape-prefix replay gives `sddCallOK` for every SDD call in segment `seg < P.b`. -/
private theorem sketch_replay_sddCallOK (a C_tS d_tS : ℕ) (S : SketchInstance) (hV : S.Valid)
    (prep : SketchPreproc) (hprep : SketchPreprocSpec a C_tS d_tS S prep)
    (sddRun : List ℕ × List ℕ → Output)
    (hSDD_sound : ∀ (I : SDDInput) (xs : List ℕ),
      (sddRun (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode I), xs)).1 = 1 →
      SDDInput.accepts I (sddRun (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode I), xs)))
    (bs : List Bool)
    (hN : (mkSketchParams a S).k_JL * S.n + (mkSketchParams a S).N_sdd * prep.1.2.2.2.2.1 ≤ bs.length)
    (hfl0 : (sketchInitYFn (prep, bs.map fun b => if b then 1 else 0)).1.1 = 0)
    (hgood : ∀ (idx : ℕ) (hidx : idx < (mkSketchParams a S).N_sdd),
      let P := mkSketchParams a S
      let slLen := prep.1.2.2.2.2.1
      let off := P.k_JL * S.n + idx * slLen
      let I := sketchReplaySDDInput a C_tS d_tS S hV prep hprep sddRun idx hidx (bs.take off)
      (sddRun (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode I),
        ((bs.drop off).take slLen).map fun b => if b then 1 else 0)).1 = 1)
    (seg : ℕ) (hseg_lt : seg < (mkSketchParams a S).b) :
    let P := mkSketchParams a S
    let xs := bs.map fun b => if b then 1 else 0
    let init := sketchInitYFn (prep, xs)
    let segSt := Countdown.run segDone (segStepFn sddRun) seg ((P.b, 0, 0), init.1.2, (prep, xs))
    segSt.1.1 = P.b - seg → segSt.1.2.1 = seg * P.d_Tay * P.k_JL * S.t →
    segSt.1.2.2 = 0 → segSt.2.2 = (prep, xs) →
    ∀ (r : Fin P.d_Tay) (col : Fin P.k_JL) (s : Fin S.t),
      let st_r := Countdown.run taylorDone (taylorStepFn sddRun) r.val
        ((P.d_Tay, 1, seg * P.d_Tay * P.k_JL * S.t, 0), (segSt.2.1, segSt.2.1), (prep, xs))
      let rhs := colRhsOf S P.k_JL prep.2.2.1 st_r.2.1.1.1 st_r.2.1.1.2 col
      sddCallOK a S prep sddRun xs
        (seg * P.d_Tay * P.k_JL * S.t + (r.val * P.k_JL + col.val) * S.t + s.val) s rhs.1 rhs.2 := by
  intro P xs init segSt hrem_s hsl_s hfl_s hpt_s r col s
  have hk_pos : 0 < P.k_JL := Nat.zero_lt_of_lt col.isLt
  have hd_pos : 0 < P.d_Tay := Nat.zero_lt_of_lt r.isLt
  have ht_pos : 0 < S.t := Nat.zero_lt_of_lt s.isLt
  set slLen := prep.1.2.2.2.2.1
  set idx := ((seg * P.d_Tay + r.val) * P.k_JL + col.val) * S.t + s.val
  have hidx_eq : seg * P.d_Tay * P.k_JL * S.t + (r.val * P.k_JL + col.val) * S.t + s.val = idx := by
    dsimp [idx]; ring
  have hidx_lt : idx < P.N_sdd := by
    have hseg_lt' : seg < P.b := hseg_lt
    change ((seg * P.d_Tay + r.val) * P.k_JL + col.val) * S.t + s.val < P.b * P.d_Tay * P.k_JL * S.t
    have h1 : col.val * S.t + s.val < P.k_JL * S.t := by
      calc col.val * S.t + s.val < col.val * S.t + S.t := Nat.add_lt_add_left s.isLt _
        _ = (col.val + 1) * S.t := by ring
        _ ≤ P.k_JL * S.t := Nat.mul_le_mul_right _ col.isLt
    have h2 : (r.val * P.k_JL + col.val) * S.t + s.val < P.d_Tay * P.k_JL * S.t := by
      have : (r.val * P.k_JL + col.val) * S.t + s.val = r.val * (P.k_JL * S.t) + (col.val * S.t + s.val) := by ring
      calc _ < r.val * (P.k_JL * S.t) + P.k_JL * S.t := by omega
        _ = (r.val + 1) * (P.k_JL * S.t) := by ring
        _ ≤ P.d_Tay * (P.k_JL * S.t) := Nat.mul_le_mul_right _ r.isLt
        _ = P.d_Tay * P.k_JL * S.t := by ring
    have h3 : ((seg * P.d_Tay + r.val) * P.k_JL + col.val) * S.t + s.val =
        seg * (P.d_Tay * P.k_JL * S.t) + ((r.val * P.k_JL + col.val) * S.t + s.val) := by ring
    calc _ < seg * (P.d_Tay * P.k_JL * S.t) + P.d_Tay * P.k_JL * S.t := by omega
      _ = (seg + 1) * (P.d_Tay * P.k_JL * S.t) := by ring
      _ ≤ P.b * (P.d_Tay * P.k_JL * S.t) := Nat.mul_le_mul_right _ hseg_lt'
      _ = P.b * P.d_Tay * P.k_JL * S.t := by ring
  have hmod_s : idx % S.t = s.val := by
    dsimp [idx]; rw [Nat.mul_comm _ S.t, Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]
  have hq1 : idx / S.t = (seg * P.d_Tay + r.val) * P.k_JL + col.val := by
    dsimp [idx]; rw [Nat.mul_comm _ S.t, Nat.mul_add_div ht_pos, Nat.div_eq_of_lt s.isLt, Nat.add_zero]
  have hmod_col : (idx / S.t) % P.k_JL = col.val := by
    rw [hq1, Nat.mul_comm _ P.k_JL, Nat.mul_add_mod, Nat.mod_eq_of_lt col.isLt]
  have hq2 : (idx / S.t) / P.k_JL = seg * P.d_Tay + r.val := by
    rw [hq1, Nat.mul_comm _ P.k_JL, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt col.isLt, Nat.add_zero]
  have hmod_r : ((idx / S.t) / P.k_JL) % P.d_Tay = r.val := by
    rw [hq2, Nat.mul_comm _ P.d_Tay, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  have hdiv_seg : ((idx / S.t) / P.k_JL) / P.d_Tay = seg := by
    rw [hq2, Nat.mul_comm _ P.d_Tay, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
  set off := P.k_JL * S.n + idx * slLen
  set pref := bs.take off
  set xsp := pref.map fun b => if b then 1 else 0
  have htk : xsp.take off = xs.take off := by
    dsimp [xsp, pref, xs]; rw [List.map_take, List.take_take, Nat.min_self]
  have hinit_eq := sketchInitY_tape_prefix prep
    (by rw [hprep.k_eq, hprep.n_eq]; change P.k_JL * S.n ≤ P.k_JL * S.n + idx * slLen; omega) htk
  have hseg_pre := segLoop_tape_prefix sddRun prep htk seg P.b 0 init.1.1 init.1.2 (by
    rw [hprep.k_eq, hprep.n_eq, hprep.dTay_eq, hprep.t_eq]
    change P.k_JL * S.n + (0 + seg * (P.d_Tay * (P.k_JL * S.t))) * slLen ≤ P.k_JL * S.n + idx * slLen
    have : seg * (P.d_Tay * (P.k_JL * S.t)) ≤ ((seg * P.d_Tay + r.val) * P.k_JL + col.val) * S.t + s.val := by
      have : ((seg * P.d_Tay + r.val) * P.k_JL + col.val) * S.t + s.val =
          seg * (P.d_Tay * (P.k_JL * S.t)) + (r.val * (P.k_JL * S.t) + col.val * S.t + s.val) := by ring
      omega
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by dsimp only [idx]; omega)) _)
  have hinit_fl_eq : (sketchInitYFn (prep, xsp)).1.1 = 0 := by rw [hinit_eq]; exact hfl0
  have hinit_y_eq : (sketchInitYFn (prep, xsp)).1.2 = init.1.2 := by rw [hinit_eq]
  have hseg_p_eq :
      (Countdown.run segDone (segStepFn sddRun) seg ((P.b, 0, (sketchInitYFn (prep, xsp)).1.1),
        (sketchInitYFn (prep, xsp)).1.2, (prep, xsp))).1 = segSt.1 ∧
      (Countdown.run segDone (segStepFn sddRun) seg ((P.b, 0, (sketchInitYFn (prep, xsp)).1.1),
        (sketchInitYFn (prep, xsp)).1.2, (prep, xsp))).2.1 = segSt.2.1 := by
    dsimp only at hseg_pre
    rw [hfl0] at hseg_pre
    rw [hinit_fl_eq, hinit_y_eq]
    exact hseg_pre
  have htay_pre := taylorLoop_tape_prefix sddRun prep htk r.val P.d_Tay 1
    (seg * P.d_Tay * P.k_JL * S.t) 0 (segSt.2.1, segSt.2.1) (by
    rw [hprep.k_eq, hprep.n_eq, hprep.t_eq]
    change P.k_JL * S.n + (seg * P.d_Tay * P.k_JL * S.t + r.val * (P.k_JL * S.t)) * slLen ≤
      P.k_JL * S.n + idx * slLen
    have : seg * P.d_Tay * P.k_JL * S.t + r.val * (P.k_JL * S.t) ≤
        ((seg * P.d_Tay + r.val) * P.k_JL + col.val) * S.t + s.val := by
      have : ((seg * P.d_Tay + r.val) * P.k_JL + col.val) * S.t + s.val =
          seg * P.d_Tay * P.k_JL * S.t + r.val * (P.k_JL * S.t) + (col.val * S.t + s.val) := by ring
      omega
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ this) _)
  set st_r := Countdown.run taylorDone (taylorStepFn sddRun) r.val
    ((P.d_Tay, 1, seg * P.d_Tay * P.k_JL * S.t, 0), (segSt.2.1, segSt.2.1), (prep, xs))
  set rhs := colRhsOf S P.k_JL prep.2.2.1 st_r.2.1.1.1 st_r.2.1.1.2 col
  set I_rep := sketchReplaySDDInput a C_tS d_tS S hV prep hprep sddRun idx hidx_lt pref
  have hI_eq : I_rep.1 = sketchSDDInstance S s P.D_Y P.D_Y prep.1.2.2.2.1 rhs.1 rhs.2 := by
    dsimp only [I_rep, sketchReplaySDDInput]
    have hs_fin : (⟨idx % S.t, Nat.mod_lt _ ht_pos⟩ : Fin S.t) = s := Fin.ext hmod_s
    have hcol_fin : (⟨(idx / S.t) % P.k_JL, Nat.mod_lt _ hk_pos⟩ : Fin P.k_JL) = col := Fin.ext hmod_col
    rw [hs_fin, hcol_fin, hmod_r, hdiv_seg]
    have hseg_s1 : (Countdown.run segDone (segStepFn sddRun) seg
        ((P.b, 0, (sketchInitYFn (prep, xsp)).1.1), (sketchInitYFn (prep, xsp)).1.2, (prep, xsp))).1.2.1 =
        seg * P.d_Tay * P.k_JL * S.t := by rw [hseg_p_eq.1, hsl_s]
    have hseg_s2 : (Countdown.run segDone (segStepFn sddRun) seg
        ((P.b, 0, (sketchInitYFn (prep, xsp)).1.1), (sketchInitYFn (prep, xsp)).1.2, (prep, xsp))).1.2.2 = 0 := by
      rw [hseg_p_eq.1, hfl_s]
    have hseg_y : (Countdown.run segDone (segStepFn sddRun) seg
        ((P.b, 0, (sketchInitYFn (prep, xsp)).1.1), (sketchInitYFn (prep, xsp)).1.2, (prep, xsp))).2.1 =
        segSt.2.1 := hseg_p_eq.2
    rw [hseg_s1, hseg_s2, hseg_y]
    have htay_y : (Countdown.run taylorDone (taylorStepFn sddRun) r.val
        ((P.d_Tay, 1, seg * P.d_Tay * P.k_JL * S.t, 0), (segSt.2.1, segSt.2.1), (prep, xsp))).2.1.1 =
        st_r.2.1.1 := congrArg Prod.fst htay_pre.2
    rw [congrArg Prod.fst htay_y, congrArg Prod.snd htay_y]
  have hoff_le : off + slLen ≤ bs.length := by
    have hN' : P.k_JL * S.n + P.N_sdd * slLen ≤ bs.length := hN
    change P.k_JL * S.n + idx * slLen + slLen ≤ bs.length
    have : (idx + 1) * slLen ≤ P.N_sdd * slLen := Nat.mul_le_mul_right _ hidx_lt
    have : idx * slLen + slLen = (idx + 1) * slLen := by ring
    omega
  have hfl1 := hgood idx hidx_lt
  have hsl_eq := sliceBitOffset_of_bools off slLen bs hoff_le
  have hacc1 := hSDD_sound I_rep
    (((bs.drop off).take slLen).map fun b => if b then 1 else 0) hfl1
  dsimp only [sddCallOK]
  rw [hidx_eq]
  change let y := sddRun (Formalgo.Code.encode (Value := ℕ)
      (sketchSDDInstance S s P.D_Y P.D_Y prep.1.2.2.2.1 rhs.1 rhs.2).sections,
      sliceBitOffset ((off, slLen), xs))
    y.1 = 1 ∧ 0 < y.2.1 ∧ _
  have hraw_eq : Formalgo.Code.encode (Value := ℕ)
      (sketchSDDInstance S s P.D_Y P.D_Y prep.1.2.2.2.1 rhs.1 rhs.2).sections =
      Formalgo.Code.encode (Value := ℕ) (PublicInput.encode I_rep) := by
    change _ = Formalgo.Code.encode (Value := ℕ) I_rep.1.sections
    rw [hI_eq]
  rw [hraw_eq, hsl_eq]
  refine ⟨hfl1, hacc1.1, fun hIv => ?_⟩
  have hsub_eq : (⟨sketchSDDInstance S s P.D_Y P.D_Y prep.1.2.2.2.1 rhs.1 rhs.2, hIv⟩ : SDDInput) =
      I_rep := Subtype.ext hI_eq.symm
  rw [hsub_eq]
  exact hacc1

/-- Helper: finalize `y.1 = 1 ∧ SketchInput.accepts x y` from the final segment state and
the segment-by-segment approximation sequence `Yseq`. -/
private theorem sketch_good_tape_pack_accepts (a C_tS d_tS : ℕ) (x : SketchInput)
    (prep : SketchPreproc) (hprep : SketchPreprocSpec a C_tS d_tS x.1 prep)
    (xs : List ℕ) (bs : List Bool) (y : Output) (segFin : SegState)
    (hrun_eq : y = sketchPackFn segFin)
    (hfl_b : segFin.1.2.2 = 0) (hpt_b : segFin.2.2 = (prep, xs))
    (Yalg : ℕ → Matrix (Fin x.1.n) (Fin (mkSketchParams a x.1).k_JL) ℝ)
    (hYalg_b : Yalg (mkSketchParams a x.1).b = fun v j =>
      ((segFin.2.1.1.getD (v.val * (mkSketchParams a x.1).k_JL + j.val) 0 : ℝ) -
       (segFin.2.1.2.getD (v.val * (mkSketchParams a x.1).k_JL + j.val) 0 : ℝ)) /
        (mkSketchParams a x.1).D_Y)
    (hPYb_lo : (1 / 2 : ℝ) ≤ piFrobNorm (x.1.probMeasure x.2)
      (piProj (x.1.probMeasure x.2) * Yalg (mkSketchParams a x.1).b))
    (q : Fin x.1.n → ℝ)
    (hq_err : ∀ v : Fin x.1.n,
      |Real.sqrt ((x.1.probMeasure x.2) v) * q v - 1| ≤ 2 / ((mkSketchParams a x.1).D_q : ℝ))
    (hδsq_le : 2 / ((mkSketchParams a x.1).D_q : ℝ) ≤ x.1.ζReal / (1000 * Real.sqrt (x.1.n : ℝ)))
    (sc : ℕ → ℝ) (hsc_pos : ∀ j ≤ (mkSketchParams a x.1).b, 0 < sc j)
    (hYstep :
      let S := x.1
      let π := S.probMeasure x.2
      let P := mkSketchParams a S
      let G : Fin P.k_JL → Fin S.n → Bool := fun j v => bs.getD (j.val * S.n + v.val) false
      let Y_exact0 : Matrix (Fin S.n) (Fin P.k_JL) ℝ := piProj π * (Matrix.diagonal q * radMatrix G)
      let E_pi := piInvSqrt π *
        NormedSpace.exp (((1 : ℝ) / P.b) •
          mmwuExpMatU S.digraph π S.σReal S.ε₀Real S.κReal S.ηReal S.xReal S.dReal) *
        piSqrt π
      let Yseq : ℕ → Matrix (Fin S.n) (Fin P.k_JL) ℝ := fun j =>
        if j = 0 then Y_exact0 else sc j • (piProj π * Yalg j)
      ∀ j < P.b, piFrobNorm π (Yseq (j + 1) - E_pi * Yseq j) ≤
        (1 / (P.D_seg_inv : ℝ)) * piFrobNorm π (Yseq j))
    (lamMax : ℝ) (vTop : Fin x.1.n → ℝ)
    (hlam0 : 0 ≤ lamMax)
    (hC_le_lam : (lamMax • (1 : Matrix (Fin x.1.n) (Fin x.1.n) ℝ) -
      mmwuExpMatU x.1.digraph (x.1.probMeasure x.2) x.1.σReal x.1.ε₀Real x.1.κReal x.1.ηReal
        x.1.xReal x.1.dReal).PosSemidef)
    (hv_unit : ∑ i : Fin x.1.n, (vTop i) ^ 2 = 1)
    (hv_U : projU (x.1.probMeasure x.2) *ᵥ vTop = vTop)
    (hv_eig : mmwuExpMatU x.1.digraph (x.1.probMeasure x.2) x.1.σReal x.1.ε₀Real x.1.κReal
      x.1.ηReal x.1.xReal x.1.dReal *ᵥ vTop = lamMax • vTop)
    (hanti : ((mkSketchParams a x.1).k_JL : ℝ) / 48 ≤
      ∑ j : Fin (mkSketchParams a x.1).k_JL,
        (radDot vTop (fun v => bs.getD (j.val * x.1.n + v.val) false)) ^ 2)
    (hjl_pair : ∀ u v : Fin x.1.n,
      let xMat : Fin x.1.n → Fin x.1.n → ℝ := fun u i =>
        (piInvSqrt (x.1.probMeasure x.2) *
          (NormedSpace.exp (mmwuExpMatU x.1.digraph (x.1.probMeasure x.2) x.1.σReal x.1.ε₀Real
            x.1.κReal x.1.ηReal x.1.xReal x.1.dReal) * projU (x.1.probMeasure x.2))) u i
      |(1 / ((mkSketchParams a x.1).k_JL : ℝ)) *
          (∑ j : Fin (mkSketchParams a x.1).k_JL,
            (radDot (fun i => xMat u i - xMat v i) (fun w => bs.getD (j.val * x.1.n + w.val) false)) ^ 2) -
        sqDist xMat u v| ≤ x.1.ζReal * sqDist xMat u v)
    (hjl_vert : ∀ v : Fin x.1.n,
      let xMat : Fin x.1.n → Fin x.1.n → ℝ := fun u i =>
        (piInvSqrt (x.1.probMeasure x.2) *
          (NormedSpace.exp (mmwuExpMatU x.1.digraph (x.1.probMeasure x.2) x.1.σReal x.1.ε₀Real
            x.1.κReal x.1.ηReal x.1.xReal x.1.dReal) * projU (x.1.probMeasure x.2))) u i
      |(1 / ((mkSketchParams a x.1).k_JL : ℝ)) *
          (∑ j : Fin (mkSketchParams a x.1).k_JL,
            (radDot (xMat v) (fun w => bs.getD (j.val * x.1.n + w.val) false)) ^ 2) -
        vecNormSq (xMat v)| ≤ x.1.ζReal * vecNormSq (xMat v)) :
    y.1 = 1 ∧ SketchInput.accepts x y := by
  let S := x.1
  have hV : S.Valid := x.2
  let π := S.probMeasure hV
  let P := mkSketchParams a S
  have hn2 : 2 ≤ S.n := hV.n_ge2
  have hn_pos : 0 < S.n := by omega
  have hDπ_pos : 0 < S.D_π := hV.D_π_pos
  have hDζ_ge4 : 4 ≤ S.D_ζ := hV.D_ζ_ge4
  have hb_pos : 0 < P.b := by dsimp [P, mkSketchParams, SketchInstance.numSegs]; omega
  have hk_pos : 0 < P.k_JL := by
    dsimp [P, mkSketchParams]
    have : 1 ≤ S.D_ζ ^ 2 := by nlinarith
    have : 4 ≤ Nat.clog 2 (10 * S.n ^ 2) + (a + 2) * Nat.clog 2 S.R + 4 := by omega
    nlinarith
  have hDY_pos : 0 < P.D_Y := by
    have : 2 * P.N_sdd + S.R + 2 ≤ P.D_Y := le_max_right _ _
    omega
  have hζ_pos : 0 < S.ζReal := by
    unfold SketchInstance.ζReal; exact div_pos one_pos (Nat.cast_pos.mpr (by omega))
  have hζ_le4 : S.ζReal ≤ 1 / 4 := by
    unfold SketchInstance.ζReal; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hDζ_ge4)
  let C := mmwuExpMatU S.digraph π S.σReal S.ε₀Real S.κReal S.ηReal S.xReal S.dReal
  let Bstar := NormedSpace.exp C * projU π
  let G : Fin P.k_JL → Fin S.n → Bool := fun j v => bs.getD (j.val * S.n + v.val) false
  let Y_exact0 : Matrix (Fin S.n) (Fin P.k_JL) ℝ := piProj π * (Matrix.diagonal q * radMatrix G)
  have hpk := sketchPack_spec hk_pos hDπ_pos hDY_pos segFin π hfl_b
    (by rw [hpt_b]; exact hprep.n_eq) (by rw [hpt_b]; exact hprep.Dπ_eq)
    (by rw [hpt_b]; exact hprep.k_eq) (by rw [hpt_b]; exact hprep.DY_eq)
    (fun v => by rw [hpt_b, hprep.piL_get v]; rfl)
  rw [← hrun_eq] at hpk
  refine ⟨hpk.1, ?_⟩
  unfold SketchInput.accepts
  dsimp only
  rw [hpk.2.2.1]
  have hYeq : (fun (v : Fin S.n) (j : Fin P.k_JL) =>
      readNumber y.2.1 (y.2.2.2.getD (v.val * P.k_JL + j.val) (0, 0))) = piProj π * Yalg P.b := by
    ext v j
    rw [hYalg_b]
    exact hpk.2.2.2.2 v j
  have hYout_pos : 0 < piFrobSq π (piProj π * Yalg P.b) := by
    unfold piFrobSq
    rw [← frobNorm_sq]
    exact sq_pos_of_pos (by unfold piFrobNorm at hPYb_lo; linarith only [hPYb_lo])
  refine ⟨by rw [hpk.2.1]; exact Nat.mul_pos hDπ_pos hDY_pos, hk_pos, hpk.2.2.2.1, ?_, ?_, ?_⟩
  · rw [hYeq, ← Matrix.mul_assoc, piProj_mul_self]
  · rw [hYeq]; exact hYout_pos
  · intro x_c d_c hxc hdc
    let Yseq : ℕ → Matrix (Fin S.n) (Fin P.k_JL) ℝ := fun j =>
      if j = 0 then Y_exact0 else sc j • (piProj π * Yalg j)
    have hδseg_le : (1 / (P.D_seg_inv : ℝ)) ≤ S.ζReal / (1000 * (P.b : ℝ) * Real.sqrt (S.n : ℝ)) := by
      have hsn : Real.sqrt (S.n : ℝ) ≤ (S.n : ℝ) := by
        have h1 : (1 : ℝ) ≤ S.n := by exact_mod_cast hn_pos
        have : (S.n : ℝ) ≤ (S.n : ℝ) ^ 2 := by nlinarith
        simpa [Real.sqrt_sq (Nat.cast_nonneg S.n)] using Real.sqrt_le_sqrt this
      have hDζr : (0 : ℝ) < S.D_ζ := by exact_mod_cast (by omega : 0 < S.D_ζ)
      have hbr : (0 : ℝ) < (S.numSegs : ℝ) := by exact_mod_cast hb_pos
      have hnr : (0 : ℝ) < (S.n : ℝ) := Nat.cast_pos.mpr hn_pos
      have hsnr : (0 : ℝ) < Real.sqrt (S.n : ℝ) := Real.sqrt_pos.mpr hnr
      dsimp only [P, mkSketchParams, SketchInstance.ζReal]
      push_cast
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hprod := mul_le_mul_of_nonneg_left hsn (mul_nonneg (le_of_lt hbr) (le_of_lt hDζr))
      nlinarith only [hprod]
    have hspa := sketch_payoff_approx hn2 hk_pos hb_pos S.digraph π hV.σ_pos hV.ε₀_nonneg hV.κ_pos
      hV.η_nonneg hζ_pos hζ_le4 (by positivity) hδsq_le (by positivity) hδseg_le
      (fun s e => S.xReal_nonneg s e) (fun s v => S.dReal_nonneg s v)
      q hq_err G Yseq rfl hYstep lamMax hlam0 hC_le_lam vTop hv_unit hv_U hv_eig
      hanti hjl_pair hjl_vert
    have hpa_M := hspa.2 hxc hdc
    have hscb_pos : 0 < sc P.b := hsc_pos P.b le_rfl
    have hYb_eq : Yseq P.b = sc P.b • (piProj π * Yalg P.b) := by
      dsimp only [Yseq]; rw [if_neg (Nat.ne_of_gt hb_pos)]
    have hB_scale : (frobSq (piSqrt π * Yseq P.b))⁻¹ • ((piSqrt π * Yseq P.b) * (piSqrt π * Yseq P.b)ᵀ) =
        (frobSq (piSqrt π * (piProj π * Yalg P.b)))⁻¹ •
          ((piSqrt π * (piProj π * Yalg P.b)) * (piSqrt π * (piProj π * Yalg P.b))ᵀ) := by
      rw [hYb_eq, Matrix.mul_smul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hf_sc : frobSq (sc P.b • (piSqrt π * (piProj π * Yalg P.b))) =
          (sc P.b) ^ 2 * frobSq (piSqrt π * (piProj π * Yalg P.b)) := by
        unfold frobSq; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
        simp [mul_pow]
      rw [hf_sc, mul_inv, smul_smul]
      congr 1; field_simp [ne_of_gt hscb_pos]
    have hYout_cen : piProj π * (piProj π * Yalg P.b) = piProj π * Yalg P.b := by
      rw [← Matrix.mul_assoc, piProj_mul_self]
    have hbridge := piSpace_payoff_eq_regLoss S.digraph π S.σReal S.ε₀Real S.κReal x_c d_c
      (piProj π * Yalg P.b) hYout_cen hYout_pos
    dsimp only at hbridge
    have hYeq_pt : ∀ (v : Fin S.n) (j : Fin P.k_JL),
        readNumber y.2.1 (y.2.2.2.getD (v.val * P.k_JL + j.val) (0, 0)) =
          (piProj π * Yalg P.b) v j := fun v j => congrFun (congrFun hYeq v) j
    simp only [hYeq_pt, hYeq]
    rw [hbridge]
    rw [hB_scale] at hpa_M
    have hsub_tr : (regLossMatrix S.digraph π S.σReal S.ε₀Real S.κReal x_c d_c *
          ((frobSq (piSqrt π * (piProj π * Yalg P.b)))⁻¹ •
            ((piSqrt π * (piProj π * Yalg P.b)) * (piSqrt π * (piProj π * Yalg P.b))ᵀ) -
           (frobSq Bstar)⁻¹ • (Bstar * Bstarᵀ))).trace =
        (regLossMatrix S.digraph π S.σReal S.ε₀Real S.κReal x_c d_c *
          ((frobSq (piSqrt π * (piProj π * Yalg P.b)))⁻¹ •
            ((piSqrt π * (piProj π * Yalg P.b)) * (piSqrt π * (piProj π * Yalg P.b))ᵀ))).trace -
        (regLossMatrix S.digraph π S.σReal S.ε₀Real S.κReal x_c d_c *
          ((frobSq Bstar)⁻¹ • (Bstar * Bstarᵀ))).trace := by
      rw [Matrix.mul_sub, Matrix.trace_sub]
    rwa [hsub_tr] at hpa_M

/-- Helper: on any good tape (passing Rademacher JL/anti-concentration and all replayed SDD calls),
`sketchRunFn` outputs `y.1 = 1 ∧ x.accepts y`. -/
private theorem sketch_good_tape_accepts (a C_tS d_tS : ℕ) (x : SketchInput)
    (prep : SketchPreproc) (hprep : SketchPreprocSpec a C_tS d_tS x.1 prep)
    (sddRun : List ℕ × List ℕ → Output)
    (hSDD_sound : ∀ (I : SDDInput) (xs : List ℕ),
      (sddRun (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode I), xs)).1 = 1 →
      SDDInput.accepts I (sddRun (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode I), xs)))
    (lamMax : ℝ) (vTop : Fin x.1.n → ℝ)
    (hlam0 : 0 ≤ lamMax)
    (hC_le_lam : (lamMax • (1 : Matrix (Fin x.1.n) (Fin x.1.n) ℝ) -
      mmwuExpMatU x.1.digraph (x.1.probMeasure x.2) x.1.σReal x.1.ε₀Real x.1.κReal x.1.ηReal
        x.1.xReal x.1.dReal).PosSemidef)
    (hv_unit : ∑ i : Fin x.1.n, (vTop i) ^ 2 = 1)
    (hv_U : projU (x.1.probMeasure x.2) *ᵥ vTop = vTop)
    (hv_eig : mmwuExpMatU x.1.digraph (x.1.probMeasure x.2) x.1.σReal x.1.ε₀Real x.1.κReal
      x.1.ηReal x.1.xReal x.1.dReal *ᵥ vTop = lamMax • vTop)
    (bs : List Bool)
    (hN : (mkSketchParams a x.1).k_JL * x.1.n + (mkSketchParams a x.1).N_sdd * prep.1.2.2.2.2.1 ≤ bs.length)
    (hanti : ((mkSketchParams a x.1).k_JL : ℝ) / 48 ≤
      ∑ j : Fin (mkSketchParams a x.1).k_JL,
        (radDot vTop (fun v => bs.getD (j.val * x.1.n + v.val) false)) ^ 2)
    (hjl_pair : ∀ u v : Fin x.1.n,
      let xMat : Fin x.1.n → Fin x.1.n → ℝ := fun u i =>
        (piInvSqrt (x.1.probMeasure x.2) *
          (NormedSpace.exp (mmwuExpMatU x.1.digraph (x.1.probMeasure x.2) x.1.σReal x.1.ε₀Real
            x.1.κReal x.1.ηReal x.1.xReal x.1.dReal) * projU (x.1.probMeasure x.2))) u i
      |(1 / ((mkSketchParams a x.1).k_JL : ℝ)) *
          (∑ j : Fin (mkSketchParams a x.1).k_JL,
            (radDot (fun i => xMat u i - xMat v i) (fun w => bs.getD (j.val * x.1.n + w.val) false)) ^ 2) -
        sqDist xMat u v| ≤ x.1.ζReal * sqDist xMat u v)
    (hjl_vert : ∀ v : Fin x.1.n,
      let xMat : Fin x.1.n → Fin x.1.n → ℝ := fun u i =>
        (piInvSqrt (x.1.probMeasure x.2) *
          (NormedSpace.exp (mmwuExpMatU x.1.digraph (x.1.probMeasure x.2) x.1.σReal x.1.ε₀Real
            x.1.κReal x.1.ηReal x.1.xReal x.1.dReal) * projU (x.1.probMeasure x.2))) u i
      |(1 / ((mkSketchParams a x.1).k_JL : ℝ)) *
          (∑ j : Fin (mkSketchParams a x.1).k_JL,
            (radDot (xMat v) (fun w => bs.getD (j.val * x.1.n + w.val) false)) ^ 2) -
        vecNormSq (xMat v)| ≤ x.1.ζReal * vecNormSq (xMat v))
    (hgood : ∀ (idx : ℕ) (hidx : idx < (mkSketchParams a x.1).N_sdd),
      let P := mkSketchParams a x.1
      let slLen := prep.1.2.2.2.2.1
      let off := P.k_JL * x.1.n + idx * slLen
      let I := sketchReplaySDDInput a C_tS d_tS x.1 x.2 prep hprep sddRun idx hidx (bs.take off)
      (sddRun (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode I),
        ((bs.drop off).take slLen).map fun b => if b then 1 else 0)).1 = 1)
    (hprep_eq : prep = sketchPreprocess a C_tS d_tS (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x))) :
    let y := sketchRunFn a C_tS d_tS sddRun
      (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), bs.map fun b => if b then 1 else 0)
    y.1 = 1 ∧ SketchInput.accepts x y := by
  let S := x.1
  have hV : S.Valid := x.2
  let π := S.probMeasure hV
  let P := mkSketchParams a S
  let raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
  have hn2 : 2 ≤ S.n := hV.n_ge2
  have hn_pos : 0 < S.n := by omega
  have hDπ_pos : 0 < S.D_π := hV.D_π_pos
  have hDζ_ge4 : 4 ≤ S.D_ζ := hV.D_ζ_ge4
  have hb_pos : 0 < P.b := by dsimp [P, mkSketchParams, SketchInstance.numSegs]; omega
  have hk_pos : 0 < P.k_JL := by
    dsimp [P, mkSketchParams]
    have : 1 ≤ S.D_ζ ^ 2 := by nlinarith
    have : 4 ≤ Nat.clog 2 (10 * S.n ^ 2) + (a + 2) * Nat.clog 2 S.R + 4 := by omega
    nlinarith
  have hd_ge2 : 2 ≤ P.d_Tay := by dsimp [P, mkSketchParams]; omega
  have hDq_pos : 0 < P.D_q := by dsimp [P, mkSketchParams]; nlinarith
  have hDseg_pos : 0 < P.D_seg_inv := by
    dsimp [P, mkSketchParams]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hb_pos) hn_pos) (by omega)
  have hDY_ge : 64 * (P.d_Tay + 1) * P.k_JL * P.D_seg_inv ≤ P.D_Y := le_max_left _ _
  have hDY_ge2 : 2 * P.N_sdd + S.R + 2 ≤ P.D_Y := le_max_right _ _
  have hDY_pos : 0 < P.D_Y := by omega
  have hDYr : (0 : ℝ) < P.D_Y := Nat.cast_pos.mpr hDY_pos
  have hDsegr : (0 : ℝ) < P.D_seg_inv := Nat.cast_pos.mpr hDseg_pos
  have hζ_pos : 0 < S.ζReal := by
    unfold SketchInstance.ζReal; exact div_pos one_pos (Nat.cast_pos.mpr (by omega))
  have hζ_le4 : S.ζReal ≤ 1 / 4 := by
    unfold SketchInstance.ζReal; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hDζ_ge4)
  let C := mmwuExpMatU S.digraph π S.σReal S.ε₀Real S.κReal S.ηReal S.xReal S.dReal
  let Bstar := NormedSpace.exp C * projU π
  let xs := bs.map fun b => if b then 1 else 0
  let G : Fin P.k_JL → Fin S.n → Bool := fun j v => bs.getD (j.val * S.n + v.val) false
  let q : Fin S.n → ℝ := fun v => (approxInvSqrtPiNum S.D_π (S.piNum v) P.D_q : ℝ) / P.D_q
  let δ_sqrt : ℝ := 2 / (P.D_q : ℝ)
  have hq_err : ∀ v : Fin S.n, |Real.sqrt (π v) * q v - 1| ≤ δ_sqrt := fun v => by
    have hpi_le : S.piNum v ≤ S.D_π := by
      rw [← hV.piNum_sum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    exact approxInvSqrtPi_rel_err (hV.piNum_pos v) hpi_le hDq_pos
  have hδsq_le : δ_sqrt ≤ S.ζReal / (1000 * Real.sqrt (S.n : ℝ)) := by
    have hsn : Real.sqrt (S.n : ℝ) ≤ (S.n : ℝ) := by
      have h1 : (1 : ℝ) ≤ S.n := by exact_mod_cast hn_pos
      have : (S.n : ℝ) ≤ (S.n : ℝ) ^ 2 := by nlinarith
      simpa [Real.sqrt_sq (Nat.cast_nonneg S.n)] using Real.sqrt_le_sqrt this
    dsimp only [δ_sqrt, P, mkSketchParams, SketchInstance.ζReal]
    push_cast
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hDζr : (0 : ℝ) < S.D_ζ := by exact_mod_cast (by omega : 0 < S.D_ζ)
    nlinarith only [hsn, hDζr]
  let Y_exact0 : Matrix (Fin S.n) (Fin P.k_JL) ℝ := piProj π * (Matrix.diagonal q * radMatrix G)
  have hYex0_lo : (1 / 8 : ℝ) ≤ piFrobNorm π Y_exact0 :=
    sketch_yExact0_frob_lo hn_pos hk_pos π vTop hv_unit hv_U G hanti q (by positivity) hζ_le4 hq_err hδsq_le
  have hinit_sp := sketchInitY_spec a C_tS d_tS S hV prep hprep bs (by dsimp only [P, S] at hN ⊢; omega)
  dsimp only at hinit_sp
  obtain ⟨hfl0, α0, hα0_pos, hα0_err, hY0_1mP, hY0_lo, hY0_hi, hPY0_lo, hPY0_hi⟩ :=
    hinit_sp.2.2.2.2.2 hYex0_lo
  let init := sketchInitYFn (prep, xs)
  let s0 : SegState := ((P.b, 0, 0), init.1.2, (prep, xs))
  let segSt : ℕ → SegState := fun s => Countdown.run segDone (segStepFn sddRun) s s0
  let Yalg : ℕ → Matrix (Fin S.n) (Fin P.k_JL) ℝ := fun s v j =>
    (((segSt s).2.1.1.getD (v.val * P.k_JL + j.val) 0 : ℝ) -
     ((segSt s).2.1.2.getD (v.val * P.k_JL + j.val) 0 : ℝ)) / P.D_Y
  let E_pi := piInvSqrt π * NormedSpace.exp (((1 : ℝ) / P.b) • C) * piSqrt π
  have hE_op_le3 : ∀ Z : Matrix (Fin S.n) (Fin P.k_JL) ℝ, piFrobNorm π (E_pi * Z) ≤ 3 * piFrobNorm π Z :=
    sketch_exp_piFrobNorm_le3 a S hV
  have hsk_Dseg : Real.sqrt (P.k_JL : ℝ) / (P.D_Y : ℝ) ≤ 1 / (192 * (P.D_seg_inv : ℝ)) := by
    have hsq_k : Real.sqrt (P.k_JL : ℝ) ≤ (P.k_JL : ℝ) := by
      have hk1 : (1 : ℝ) ≤ P.k_JL := by exact_mod_cast hk_pos
      have : (P.k_JL : ℝ) ≤ (P.k_JL : ℝ) ^ 2 := by nlinarith
      simpa [Real.sqrt_sq (Nat.cast_nonneg P.k_JL)] using Real.sqrt_le_sqrt this
    have hDY_r : 64 * ((P.d_Tay + 1 : ℕ) : ℝ) * (P.k_JL : ℝ) * (P.D_seg_inv : ℝ) ≤ (P.D_Y : ℝ) := by
      exact_mod_cast hDY_ge
    have hd3 : (3 : ℝ) ≤ ((P.d_Tay + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ P.d_Tay + 1)
    rw [div_le_div_iff₀ hDYr (by positivity)]
    have h3k : 3 * Real.sqrt (P.k_JL : ℝ) ≤ ((P.d_Tay + 1 : ℕ) : ℝ) * (P.k_JL : ℝ) :=
      mul_le_mul hd3 hsq_k (Real.sqrt_nonneg _) (by positivity)
    have h192 : 192 * Real.sqrt (P.k_JL : ℝ) * (P.D_seg_inv : ℝ) ≤
        64 * ((P.d_Tay + 1 : ℕ) : ℝ) * (P.k_JL : ℝ) * (P.D_seg_inv : ℝ) := by
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h3k (by norm_num : (0 : ℝ) ≤ 64)) (le_of_lt hDsegr)
      linarith only [this]
    linarith only [h192, hDY_r]
  let mkYseq : (ℕ → ℝ) → ℕ → Matrix (Fin S.n) (Fin P.k_JL) ℝ := fun sc j =>
    if j = 0 then Y_exact0 else sc j • (piProj π * Yalg j)
  have hseg_ind : ∀ seg ≤ P.b,
      (segSt seg).1.1 = P.b - seg ∧ (segSt seg).1.2.1 = seg * P.d_Tay * P.k_JL * S.t ∧
      (segSt seg).1.2.2 = 0 ∧ (segSt seg).2.2 = (prep, xs) ∧
      (segSt seg).2.1.1.length = S.n * P.k_JL ∧ (segSt seg).2.1.2.length = S.n * P.k_JL ∧
      (∀ i, (segSt seg).2.1.1.getD i 0 ≤ P.yCap ∧ (segSt seg).2.1.2.getD i 0 ≤ P.yCap) ∧
      (1 / 2 : ℝ) ≤ piFrobNorm π (piProj π * Yalg seg) ∧ piFrobNorm π (Yalg seg) ≤ 2 ∧
      piFrobNorm π (((1 : Matrix (Fin S.n) (Fin S.n) ℝ) - piProj π) * Yalg seg) ≤ Real.sqrt (P.k_JL : ℝ) / P.D_Y ∧
      ∃ sc : ℕ → ℝ, (∀ j ≤ seg, 0 < sc j) ∧ sc 0 = α0 ∧
        ∀ j < seg, piFrobNorm π (mkYseq sc (j + 1) - E_pi * mkYseq sc j) ≤
          (1 / (P.D_seg_inv : ℝ)) * piFrobNorm π (mkYseq sc j) := by
    intro seg
    induction seg with
    | zero =>
      intro _
      have hcap0 : ∀ i, init.1.2.1.getD i 0 ≤ P.yCap ∧ init.1.2.2.getD i 0 ≤ P.yCap := by
        intro i; constructor
        · by_cases h : i < init.1.2.1.length
          · rw [List.getD_eq_getElem _ _ h]; exact hinit_sp.2.2.2.1 _ (List.getElem_mem h)
          · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
        · by_cases h : i < init.1.2.2.length
          · rw [List.getD_eq_getElem _ _ h]; exact hinit_sp.2.2.2.2.1 _ (List.getElem_mem h)
          · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
      refine ⟨rfl, by simp [segSt, s0, Countdown.run], rfl, rfl,
        hinit_sp.2.1, hinit_sp.2.2.1, hcap0, hPY0_lo, hY0_hi, hY0_1mP,
        fun _ => α0, fun _ _ => hα0_pos, rfl, fun _ hj => by omega⟩
    | succ seg ih =>
      intro hseg_le
      obtain ⟨hrem, hsl, hfl, hpt, hl1, hl2, hcap, hPY_lo, hY_hi, h1mP, sc, hsc_pos, hsc0, hstep_prev⟩ :=
        ih (by omega)
      have hseg_lt : seg < P.b := by omega
      have hstep_run : segSt (seg + 1) = segStepFn sddRun (segSt seg) := by
        have hgen : ∀ (k : ℕ) (st : SegState),
            (Countdown.run segDone (segStepFn sddRun) k st).1.2.2 = 0 →
            Countdown.run segDone (segStepFn sddRun) (k + 1) st =
              segStepFn sddRun (Countdown.run segDone (segStepFn sddRun) k st) := by
          intro k
          induction k with
          | zero =>
            intro st h0
            simp only [Countdown.run, segDone] at h0 ⊢
            rw [if_pos h0]
          | succ k ihk =>
            intro st h0
            by_cases hs0 : st.1.2.2 = 0
            · have h0' : (Countdown.run segDone (segStepFn sddRun) k (segStepFn sddRun st)).1.2.2 = 0 := by
                simpa [Countdown.run, segDone, hs0] using h0
              have hL : Countdown.run segDone (segStepFn sddRun) (k + 2) st =
                  Countdown.run segDone (segStepFn sddRun) (k + 1) (segStepFn sddRun st) := by
                rw [Countdown.run]; simp only [segDone, if_pos hs0]
              have hR : Countdown.run segDone (segStepFn sddRun) (k + 1) st =
                  Countdown.run segDone (segStepFn sddRun) k (segStepFn sddRun st) := by
                rw [Countdown.run]; simp only [segDone, if_pos hs0]
              rw [hL, hR]; exact ihk (segStepFn sddRun st) h0'
            · simp only [Countdown.run, segDone, if_neg hs0] at h0
              exact absurd h0 hs0
        exact hgen seg s0 hfl
      have hrem_eq : P.b - seg = (P.b - (seg + 1)) + 1 := by omega
      have hst_shape : segSt seg =
          (((P.b - (seg + 1)) + 1, seg * P.d_Tay * P.k_JL * S.t, 0), (segSt seg).2.1, (prep, xs)) := by
        ext <;> simp only [hrem, hrem_eq, hsl, hfl, hpt]
      have hsdd_seg := sketch_replay_sddCallOK a C_tS d_tS S hV prep hprep sddRun hSDD_sound
        bs hN hfl0 hgood seg hseg_lt hrem hsl hfl hpt
      have hss := segStep_spec a C_tS d_tS S hV prep hprep sddRun xs (P.b - (seg + 1))
        (seg * P.d_Tay * P.k_JL * S.t) (segSt seg).2.1.1 (segSt seg).2.1.2 ⟨hl1, hl2⟩ hcap
        hPY_lo hY_hi h1mP hsdd_seg
      dsimp only at hss
      rw [← hst_shape, ← hstep_run] at hss
      obtain ⟨α_n, hαn_pos, hαn_err⟩ := hss.2.2.2.2.2.2.2.2.2.2
      let sc' : ℕ → ℝ := fun j => if j ≤ seg then sc j else sc seg * α_n
      have hsc'_pos : ∀ j ≤ seg + 1, 0 < sc' j := by
        intro j hj; dsimp only [sc']; split_ifs with h
        · exact hsc_pos j h
        · exact mul_pos (hsc_pos seg le_rfl) hαn_pos
      have hsc'0 : sc' 0 = α0 := by dsimp only [sc']; rw [if_pos (Nat.zero_le _), hsc0]
      refine ⟨hss.1, by rw [hss.2.1]; ring, hss.2.2.1, hss.2.2.2.2.2.1,
        hss.2.2.2.1, hss.2.2.2.2.1, hss.2.2.2.2.2.2.1, hss.2.2.2.2.2.2.2.1,
        hss.2.2.2.2.2.2.2.2.1, hss.2.2.2.2.2.2.2.2.2.1, sc', hsc'_pos, hsc'0, ?_⟩
      intro j hj
      by_cases hjs : j < seg
      · have hprev := hstep_prev j hjs
        have heq1 : mkYseq sc' (j + 1) = mkYseq sc (j + 1) := by
          dsimp only [mkYseq, sc']
          simp only [Nat.succ_ne_zero, ↓reduceIte, if_pos (show j + 1 ≤ seg by omega)]
        have heq0 : mkYseq sc' j = mkYseq sc j := by
          dsimp only [mkYseq, sc']; by_cases hj0 : j = 0
          · simp only [hj0, ↓reduceIte]
          · simp only [hj0, ↓reduceIte, if_pos (le_of_lt hjs)]
        rw [heq1, heq0]; exact hprev
      · have hje : j = seg := by omega
        subst j
        have hsc'_next : sc' (seg + 1) = sc seg * α_n := by dsimp only [sc']; rw [if_neg (by omega)]
        have hsc'_cur : sc' seg = sc seg := by dsimp only [sc']; rw [if_pos le_rfl]
        cases seg with
        | zero =>
          dsimp only [mkYseq]
          simp only [Nat.zero_add, one_ne_zero, ↓reduceIte, hsc'_next, hsc0]
          have hP0 : piProj π * Y_exact0 = Y_exact0 := by
            simp only [Y_exact0, ← Matrix.mul_assoc, piProj_mul_self]
          have hα0P_err : piFrobNorm π (α0 • (piProj π * Yalg 0) - Y_exact0) ≤
              (1 / (12 * (P.D_seg_inv : ℝ))) * piFrobNorm π Y_exact0 := by
            have h1 : α0 • (piProj π * Yalg 0) - Y_exact0 = piProj π * (α0 • Yalg 0 - Y_exact0) := by
              rw [Matrix.mul_sub, Matrix.mul_smul, hP0]
            rw [h1]
            have h2 := (piFrobNorm_piProj_mul_le π _).trans hα0_err
            have h16 : 16 * Real.sqrt (P.k_JL : ℝ) / P.D_Y ≤ 1 / (12 * (P.D_seg_inv : ℝ)) := by
              rw [mul_div_assoc]
              have hring : 16 * (1 / (192 * (P.D_seg_inv : ℝ))) = 1 / (12 * (P.D_seg_inv : ℝ)) := by ring
              linarith only [hsk_Dseg, hring]
            exact h2.trans (mul_le_mul_of_nonneg_right h16 (frobNorm_nonneg _))
          have hα0P_hi : piFrobNorm π (α0 • (piProj π * Yalg 0)) ≤ (13 / 12 : ℝ) * piFrobNorm π Y_exact0 := by
            have htri := (abs_le.mp (abs_frobNorm_sub_le (piSqrt π * (α0 • (piProj π * Yalg 0)))
              (piSqrt π * Y_exact0))).2
            rw [← Matrix.mul_sub] at htri
            have h12 : 1 / (12 * (P.D_seg_inv : ℝ)) ≤ 1 / 12 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              have : (1 : ℝ) ≤ P.D_seg_inv := by exact_mod_cast hDseg_pos
              linarith
            have h12m := mul_le_mul_of_nonneg_right h12 (frobNorm_nonneg (piSqrt π * Y_exact0))
            unfold piFrobNorm at hα0P_err ⊢
            linarith only [htri, hα0P_err, h12m]
          have htri := frobNorm_sub_le (piSqrt π * ((α0 * α_n) • (piProj π * Yalg 1)))
            (piSqrt π * (E_pi * (α0 • (piProj π * Yalg 0)))) (piSqrt π * (E_pi * Y_exact0))
          simp only [← Matrix.mul_sub] at htri
          have hpartA : piFrobNorm π ((α0 * α_n) • (piProj π * Yalg 1) - E_pi * (α0 • (piProj π * Yalg 0))) ≤
              (17 / (32 * (P.D_seg_inv : ℝ))) * piFrobNorm π (α0 • (piProj π * Yalg 0)) := by
            have hrw : (α0 * α_n) • (piProj π * Yalg 1) - E_pi * (α0 • (piProj π * Yalg 0)) =
                α0 • (α_n • (piProj π * Yalg 1) - E_pi * (piProj π * Yalg 0)) := by
              rw [smul_sub, smul_smul, Matrix.mul_smul]
            rw [hrw]
            have hscL : piFrobNorm π (α0 • (α_n • (piProj π * Yalg 1) - E_pi * (piProj π * Yalg 0))) =
                α0 * piFrobNorm π (α_n • (piProj π * Yalg 1) - E_pi * (piProj π * Yalg 0)) := by
              unfold piFrobNorm; rw [Matrix.mul_smul, frobNorm_smul, abs_of_pos hα0_pos]
            have hscR : piFrobNorm π (α0 • (piProj π * Yalg 0)) = α0 * piFrobNorm π (piProj π * Yalg 0) := by
              unfold piFrobNorm; rw [Matrix.mul_smul, frobNorm_smul, abs_of_pos hα0_pos]
            rw [hscL, hscR]
            have hmul := mul_le_mul_of_nonneg_left hαn_err (le_of_lt hα0_pos)
            linarith only [hmul]
          have hpartB : piFrobNorm π (E_pi * (α0 • (piProj π * Yalg 0) - Y_exact0)) ≤
              (1 / (4 * (P.D_seg_inv : ℝ))) * piFrobNorm π Y_exact0 := by
            have h1 := (hE_op_le3 _).trans (mul_le_mul_of_nonneg_left hα0P_err (by norm_num))
            have h2 : 3 * (1 / (12 * (P.D_seg_inv : ℝ)) * piFrobNorm π Y_exact0) =
                (1 / (4 * (P.D_seg_inv : ℝ))) * piFrobNorm π Y_exact0 := by ring
            linarith only [h1, h2]
          have hA2 : (17 / (32 * (P.D_seg_inv : ℝ))) * piFrobNorm π (α0 • (piProj π * Yalg 0)) ≤
              (221 / (384 * (P.D_seg_inv : ℝ))) * piFrobNorm π Y_exact0 := by
            have hmul := mul_le_mul_of_nonneg_left hα0P_hi (by positivity : (0 : ℝ) ≤ 17 / (32 * (P.D_seg_inv : ℝ)))
            have hring : 17 / (32 * (P.D_seg_inv : ℝ)) * ((13 / 12 : ℝ) * piFrobNorm π Y_exact0) =
                (221 / (384 * (P.D_seg_inv : ℝ))) * piFrobNorm π Y_exact0 := by ring
            linarith only [hmul, hring]
          have h317 : (221 / (384 * (P.D_seg_inv : ℝ))) * piFrobNorm π Y_exact0 +
              (1 / (4 * (P.D_seg_inv : ℝ))) * piFrobNorm π Y_exact0 ≤
              (1 / (P.D_seg_inv : ℝ)) * piFrobNorm π Y_exact0 := by
            have hsum : (221 / (384 * (P.D_seg_inv : ℝ))) + (1 / (4 * (P.D_seg_inv : ℝ))) =
                317 / (384 * (P.D_seg_inv : ℝ)) := by ring
            have hle : 317 / (384 * (P.D_seg_inv : ℝ)) ≤ 1 / (P.D_seg_inv : ℝ) := by
              rw [div_le_div_iff₀ (by positivity) hDsegr]; linarith
            have hmul := mul_le_mul_of_nonneg_right hle (frobNorm_nonneg (piSqrt π * Y_exact0))
            unfold piFrobNorm at hmul ⊢
            have hdist : (221 / (384 * (P.D_seg_inv : ℝ))) * frobNorm (piSqrt π * Y_exact0) +
                (1 / (4 * (P.D_seg_inv : ℝ))) * frobNorm (piSqrt π * Y_exact0) =
                (317 / (384 * (P.D_seg_inv : ℝ))) * frobNorm (piSqrt π * Y_exact0) := by
              rw [← add_mul, hsum]
            linarith only [hdist, hmul]
          unfold piFrobNorm at hpartA hpartB hA2 h317 ⊢
          linarith only [htri, hpartA, hpartB, hA2, h317]
        | succ seg' =>
          dsimp only [mkYseq]
          simp only [Nat.succ_ne_zero, ↓reduceIte, hsc'_next, hsc'_cur]
          have hscp : 0 < sc (seg' + 1) := hsc_pos (seg' + 1) le_rfl
          have hrw : (sc (seg' + 1) * α_n) • (piProj π * Yalg (seg' + 2)) -
              E_pi * (sc (seg' + 1) • (piProj π * Yalg (seg' + 1))) =
              sc (seg' + 1) • (α_n • (piProj π * Yalg (seg' + 2)) - E_pi * (piProj π * Yalg (seg' + 1))) := by
            rw [smul_sub, smul_smul, Matrix.mul_smul]
          rw [hrw]
          have hscL : piFrobNorm π (sc (seg' + 1) • (α_n • (piProj π * Yalg (seg' + 2)) -
              E_pi * (piProj π * Yalg (seg' + 1)))) =
              sc (seg' + 1) * piFrobNorm π (α_n • (piProj π * Yalg (seg' + 2)) -
                E_pi * (piProj π * Yalg (seg' + 1))) := by
            unfold piFrobNorm; rw [Matrix.mul_smul, frobNorm_smul, abs_of_pos hscp]
          have hscR : piFrobNorm π (sc (seg' + 1) • (piProj π * Yalg (seg' + 1))) =
              sc (seg' + 1) * piFrobNorm π (piProj π * Yalg (seg' + 1)) := by
            unfold piFrobNorm; rw [Matrix.mul_smul, frobNorm_smul, abs_of_pos hscp]
          rw [hscL, hscR]
          have h17 : 17 / (32 * (P.D_seg_inv : ℝ)) ≤ 1 / (P.D_seg_inv : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hDsegr]; linarith
          have h1 := mul_le_mul_of_nonneg_left hαn_err (le_of_lt hscp)
          have h2 := mul_le_mul_of_nonneg_right h17 (frobNorm_nonneg (piSqrt π * (piProj π * Yalg (seg' + 1))))
          have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hscp)
          unfold piFrobNorm at h1 ⊢
          have hassoc : sc (seg' + 1) * (17 / (32 * (P.D_seg_inv : ℝ)) *
              frobNorm (piSqrt π * (piProj π * Yalg (seg' + 1)))) =
              17 / (32 * (P.D_seg_inv : ℝ)) * (sc (seg' + 1) *
              frobNorm (piSqrt π * (piProj π * Yalg (seg' + 1)))) := by ring
          have hassoc2 : sc (seg' + 1) * (1 / (P.D_seg_inv : ℝ) *
              frobNorm (piSqrt π * (piProj π * Yalg (seg' + 1)))) =
              1 / (P.D_seg_inv : ℝ) * (sc (seg' + 1) *
              frobNorm (piSqrt π * (piProj π * Yalg (seg' + 1)))) := by ring
          linarith only [h1, h3, hassoc, hassoc2]
  obtain ⟨_, _, hfl_b, hpt_b, _, _, _, hPYb_lo, _, _, sc, hsc_pos, _, hYstep⟩ := hseg_ind P.b le_rfl
  have hrun_eq : sketchRunFn a C_tS d_tS sddRun (raw, xs) = sketchPackFn (segSt P.b) := by
    refine sketchRunFn_eq a C_tS d_tS sddRun raw xs prep hprep_eq.symm init rfl (segSt P.b) ?_
    dsimp only [segSt, s0]
    rw [hprep.b_eq, hfl0, hinit_sp.1]
  exact sketch_good_tape_pack_accepts a C_tS d_tS x prep hprep xs bs
    (sketchRunFn a C_tS d_tS sddRun (raw, xs)) (segSt P.b) hrun_eq hfl_b hpt_b Yalg rfl hPYb_lo
    q hq_err hδsq_le sc hsc_pos hYstep lamMax vTop hlam0 hC_le_lam hv_unit hv_U hv_eig
    hanti hjl_pair hjl_vert

open scoped Classical in
private theorem sketchRegion_risk_and_soundness (a C_tS d_tS : ℕ)
    (sddRun : List ℕ × List ℕ → Output)
    (hSDD_sound : ∀ (I : SDDInput) (xs : List ℕ),
      (sddRun (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode I), xs)).1 = 1 →
      SDDInput.accepts I (sddRun (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode I), xs)))
    (hSDD_risk : ∀ (I : SDDInput) (N : ℕ),
      C_tS * PublicInput.size I * (logScale I) ^ d_tS ≤ N →
      ∃ bad : List Bool → Prop,
        (Formalgo.Algorithms.BlockConvexFlow.tapeFraction N bad : ℝ) ≤
          1 / (PublicInput.R I : ℝ) ^ (a + 3) ∧
        ∀ bs : List Bool, bs.length = N → ¬ bad bs →
          (sddRun (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode I),
            bs.map fun b => if b then 1 else 0)).1 = 1)
    (x : SketchInput) (N : ℕ)
    (hN : (mkSketchParams a x.1).k_JL * x.1.n +
      (mkSketchParams a x.1).N_sdd *
        (sketchPreprocess a C_tS d_tS (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x))).1.2.2.2.2.1 ≤ N) :
    ∃ bad : List Bool → Prop,
      (Formalgo.Algorithms.BlockConvexFlow.tapeFraction N bad : ℝ) ≤ 1 / (PublicInput.R x : ℝ) ^ a ∧
      ∀ bs : List Bool, bs.length = N → ¬ bad bs →
        let y := sketchRunFn a C_tS d_tS sddRun
          (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), bs.map fun b => if b then 1 else 0)
        y.1 = 1 ∧ SketchInput.accepts x y := by
  set S := x.1
  have hV : S.Valid := x.2
  set π := S.probMeasure hV
  set P := mkSketchParams a S
  set raw := Formalgo.Code.encode (Value := ℕ) S.sections
  set prep := sketchPreprocess a C_tS d_tS raw
  have hprep : SketchPreprocSpec a C_tS d_tS S prep := sketchPreprocess_spec a C_tS d_tS S hV
  set slLen := prep.1.2.2.2.2.1
  have hN' : P.k_JL * S.n + P.N_sdd * slLen ≤ N := hN
  have hn2 : 2 ≤ S.n := hV.n_ge2
  have hn_pos : 0 < S.n := by omega
  have hDζ_ge4 : 4 ≤ S.D_ζ := hV.D_ζ_ge4
  have hR2 : 2 ≤ S.R := hV.R_ge_two
  have hRr_pos : (0 : ℝ) < S.R := by exact_mod_cast (by omega : 0 < S.R)
  have hk_pos : 0 < P.k_JL := by
    dsimp [P, mkSketchParams]
    have : 1 ≤ S.D_ζ ^ 2 := by nlinarith
    have : 4 ≤ Nat.clog 2 (10 * S.n ^ 2) + (a + 2) * Nat.clog 2 S.R + 4 := by omega
    nlinarith
  have hζ_pos : 0 < S.ζReal := by
    unfold SketchInstance.ζReal; exact div_pos one_pos (Nat.cast_pos.mpr (by omega))
  have hζ_le4 : S.ζReal ≤ 1 / 4 := by
    unfold SketchInstance.ζReal; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hDζ_ge4)
  -- 1. Top eigenvector `vTop ∈ U` of `C = mmwuExpMatU` + Rademacher bad event `badRad`.
  set C := mmwuExpMatU S.digraph π S.σReal S.ε₀Real S.κReal S.ηReal S.xReal S.dReal
  have hC_bds := mmwuExpMatU_bounds S.digraph π hV.σ_pos hV.ε₀_nonneg hV.κ_pos hV.η_nonneg
    (fun s e => S.xReal_nonneg s e) (fun s v => S.dReal_nonneg s v)
  obtain ⟨lamMax, vTop, hlam0, hC_le_lam, hv_unit, hv_U, hv_eig⟩ :=
    exists_top_eigenvector_in_U hn2 π hC_bds.1
      (projU_mul_mmwuExpMatU S.digraph π S.σReal S.ε₀Real S.κReal S.ηReal S.xReal S.dReal).1
  set Bstar := NormedSpace.exp C * projU π
  let xMat : Fin S.n → Fin S.n → ℝ := fun u i => (piInvSqrt π * Bstar) u i
  let radEventBad : (Fin P.k_JL → Fin S.n → Bool) → Prop := fun G =>
    (∑ j : Fin P.k_JL, (radDot vTop (G j)) ^ 2) < (P.k_JL : ℝ) / 48 ∨
    (∃ u v : Fin S.n,
      S.ζReal * sqDist xMat u v <
        |(1 / (P.k_JL : ℝ)) * (∑ j : Fin P.k_JL, (radDot (fun i => xMat u i - xMat v i) (G j)) ^ 2) -
          sqDist xMat u v|) ∨
    (∃ v : Fin S.n,
      S.ζReal * vecNormSq (xMat v) <
        |(1 / (P.k_JL : ℝ)) * (∑ j : Fin P.k_JL, (radDot (xMat v) (G j)) ^ 2) -
          vecNormSq (xMat v)|)
  let badRad : List Bool → Prop := fun bs =>
    radEventBad (fun j v => bs.getD (j.val * S.n + v.val) false)
  have hbadRad_prob : (Formalgo.Algorithms.BlockConvexFlow.tapeFraction N badRad : ℝ) ≤
      1 / (2 * (S.R : ℝ) ^ a) := by
    have h1 := tapeFraction_radMatProb_le hn_pos (show P.k_JL * S.n ≤ N by omega) radEventBad
    have h2 := rademacher_sketch_good_prob hn_pos hk_pos vTop hv_unit xMat hζ_pos (by linarith)
    have h3 := mkSketchParams_rad_prob_le a S hV
    exact h1.trans ((radMatProb_dec_congr _ _ _).trans_le (h2.trans h3))
  -- 2. Adaptive SDD bad event `badSDD` across all `idx < P.N_sdd`.
  let offOf : ℕ → ℕ := fun idx => P.k_JL * S.n + idx * slLen
  let sddInOf : (idx : ℕ) → idx < P.N_sdd → List Bool → SDDInput :=
    fun idx hidx pref => sketchReplaySDDInput a C_tS d_tS S hV prep hprep sddRun idx hidx pref
  have hsddIn_props : ∀ (idx : ℕ) (hidx : idx < P.N_sdd) (pref : List Bool),
      C_tS * PublicInput.size (sddInOf idx hidx pref) * (logScale (sddInOf idx hidx pref)) ^ d_tS ≤ slLen ∧
      2 * P.N_sdd + S.R + 2 ≤ PublicInput.R (sddInOf idx hidx pref) :=
    fun idx hidx pref => sketchReplaySDDInput_props a C_tS d_tS S hV prep hprep sddRun idx hidx pref
  let condBadSDD : ℕ → List Bool → List Bool → Prop := fun idx pref sl =>
    if hidx : idx < P.N_sdd then
      Classical.choose (hSDD_risk (sddInOf idx hidx pref) slLen (hsddIn_props idx hidx pref).1) sl
    else False
  let stepBadSDD : ℕ → List Bool → Prop := fun idx bs =>
    condBadSDD idx (bs.take (offOf idx)) ((bs.drop (offOf idx)).take slLen)
  let badSDD : List Bool → Prop := fun bs => ∃ idx < P.N_sdd, stepBadSDD idx bs
  have hbadSDD_prob : (Formalgo.Algorithms.BlockConvexFlow.tapeFraction N badSDD : ℝ) ≤
      1 / (2 * (S.R : ℝ) ^ a) := by
    have hunion := tapeFraction_exists_range_le N P.N_sdd stepBadSDD
    have heach : ∀ idx ∈ Finset.range P.N_sdd,
        (Formalgo.Algorithms.BlockConvexFlow.tapeFraction N (stepBadSDD idx) : ℝ) ≤
          1 / ((2 * P.N_sdd + S.R + 2 : ℕ) : ℝ) ^ (a + 3) := by
      intro idx hidx_m
      have hidx : idx < P.N_sdd := Finset.mem_range.mp hidx_m
      have hoff_le : offOf idx + slLen ≤ N := by
        dsimp only [offOf]
        have : (idx + 1) * slLen ≤ P.N_sdd * slLen := Nat.mul_le_mul_right _ hidx
        have : idx * slLen + slLen = (idx + 1) * slLen := by ring
        omega
      refine tapeFraction_cond_slice_le (N := N) (off := offOf idx) (len := slLen) hoff_le
        (condBadSDD idx) _ fun pref _ => ?_
      dsimp only [condBadSDD]
      simp only [dif_pos hidx]
      have hspec := Classical.choose_spec (hSDD_risk (sddInOf idx hidx pref) slLen (hsddIn_props idx hidx pref).1)
      have hR_le : ((2 * P.N_sdd + S.R + 2 : ℕ) : ℝ) ≤ (PublicInput.R (sddInOf idx hidx pref) : ℝ) := by
        exact_mod_cast (hsddIn_props idx hidx pref).2
      have hpow_le : ((2 * P.N_sdd + S.R + 2 : ℕ) : ℝ) ^ (a + 3) ≤
          (PublicInput.R (sddInOf idx hidx pref) : ℝ) ^ (a + 3) :=
        pow_le_pow_left₀ (by positivity) hR_le (a + 3)
      exact hspec.1.trans (one_div_le_one_div_of_le (by positivity) hpow_le)
    have hsum : ∑ idx ∈ Finset.range P.N_sdd,
        (Formalgo.Algorithms.BlockConvexFlow.tapeFraction N (stepBadSDD idx) : ℝ) ≤
        (P.N_sdd : ℝ) / ((2 * P.N_sdd + S.R + 2 : ℕ) : ℝ) ^ (a + 3) := by
      calc _ ≤ ∑ _idx ∈ Finset.range P.N_sdd, (1 / ((2 * P.N_sdd + S.R + 2 : ℕ) : ℝ) ^ (a + 3)) :=
            Finset.sum_le_sum heach
        _ = (P.N_sdd : ℝ) / ((2 * P.N_sdd + S.R + 2 : ℕ) : ℝ) ^ (a + 3) := by
            simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    have hfin : (P.N_sdd : ℝ) / ((2 * P.N_sdd + S.R + 2 : ℕ) : ℝ) ^ (a + 3) ≤
        1 / (2 * (S.R : ℝ) ^ a) := by
      have hD_pos : (0 : ℝ) < ((2 * P.N_sdd + S.R + 2 : ℕ) : ℝ) := by positivity
      have hR_le_D : (S.R : ℝ) ≤ ((2 * P.N_sdd + S.R + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : S.R ≤ 2 * P.N_sdd + S.R + 2)
      have hpow_a : (S.R : ℝ) ^ a ≤ ((2 * P.N_sdd + S.R + 2 : ℕ) : ℝ) ^ a :=
        pow_le_pow_left₀ (le_of_lt hRr_pos) hR_le_D a
      have h2N : 2 * (P.N_sdd : ℝ) ≤ ((2 * P.N_sdd + S.R + 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * P.N_sdd ≤ 2 * P.N_sdd + S.R + 2)
      have hD1 : (1 : ℝ) ≤ ((2 * P.N_sdd + S.R + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * P.N_sdd + S.R + 2)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hpow_split : ((2 * P.N_sdd + S.R + 2 : ℕ) : ℝ) ^ (a + 3) =
          ((2 * P.N_sdd + S.R + 2 : ℕ) : ℝ) ^ a * ((2 * P.N_sdd + S.R + 2 : ℕ) : ℝ) *
          ((2 * P.N_sdd + S.R + 2 : ℕ) : ℝ) * ((2 * P.N_sdd + S.R + 2 : ℕ) : ℝ) := by
        rw [pow_add]; ring
      rw [hpow_split]
      have h1 : (P.N_sdd : ℝ) * (2 * (S.R : ℝ) ^ a) = (2 * (P.N_sdd : ℝ)) * (S.R : ℝ) ^ a := by ring
      have h2 : (2 * (P.N_sdd : ℝ)) * (S.R : ℝ) ^ a ≤
          ((2 * P.N_sdd + S.R + 2 : ℕ) : ℝ) * ((2 * P.N_sdd + S.R + 2 : ℕ) : ℝ) ^ a :=
        mul_le_mul h2N hpow_a (by positivity) (by positivity)
      have h3 : (1 : ℝ) ≤ ((2 * P.N_sdd + S.R + 2 : ℕ) : ℝ) * ((2 * P.N_sdd + S.R + 2 : ℕ) : ℝ) := by nlinarith
      have h4 : ((2 * P.N_sdd + S.R + 2 : ℕ) : ℝ) * ((2 * P.N_sdd + S.R + 2 : ℕ) : ℝ) ^ a ≤
          ((2 * P.N_sdd + S.R + 2 : ℕ) : ℝ) ^ a * ((2 * P.N_sdd + S.R + 2 : ℕ) : ℝ) *
          ((2 * P.N_sdd + S.R + 2 : ℕ) : ℝ) * ((2 * P.N_sdd + S.R + 2 : ℕ) : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left h3
          (mul_nonneg (pow_nonneg (le_of_lt hD_pos) a) (le_of_lt hD_pos))
        linarith only [hm]
      linarith only [h1, h2, h4]
    exact hunion.trans (hsum.trans hfin)
  -- 3. Combine `bad := badRad ∨ badSDD`.
  let bad : List Bool → Prop := fun bs => badRad bs ∨ badSDD bs
  refine ⟨bad, ?_, ?_⟩
  · have hsub : Formalgo.Algorithms.BlockConvexFlow.tapeFraction N bad ≤
        Formalgo.Algorithms.BlockConvexFlow.tapeFraction N badRad +
        Formalgo.Algorithms.BlockConvexFlow.tapeFraction N badSDD :=
      tapeFraction_or_le N badRad badSDD
    have hcr : (Formalgo.Algorithms.BlockConvexFlow.tapeFraction N bad : ℝ) ≤
        (Formalgo.Algorithms.BlockConvexFlow.tapeFraction N badRad : ℝ) +
        (Formalgo.Algorithms.BlockConvexFlow.tapeFraction N badSDD : ℝ) := by
      exact_mod_cast hsub
    have hhalf : 1 / (2 * (S.R : ℝ) ^ a) + 1 / (2 * (S.R : ℝ) ^ a) = 1 / (S.R : ℝ) ^ a := by
      field_simp [ne_of_gt (pow_pos hRr_pos a)]; ring
    change (Formalgo.Algorithms.BlockConvexFlow.tapeFraction N bad : ℝ) ≤ 1 / (S.R : ℝ) ^ a
    linarith only [hcr, hbadRad_prob, hbadSDD_prob, hhalf]
  · intro bs hbs hnotbad
    have hgoodRad : ¬ badRad bs := fun h => hnotbad (Or.inl h)
    have hgoodSDD : ∀ idx < P.N_sdd, ¬ stepBadSDD idx bs := fun idx hidx h => hnotbad (Or.inr ⟨idx, hidx, h⟩)
    have hanti : (P.k_JL : ℝ) / 48 ≤
        ∑ j : Fin P.k_JL, (radDot vTop (fun v => bs.getD (j.val * S.n + v.val) false)) ^ 2 := by
      by_contra hlt; push Not at hlt; exact hgoodRad (Or.inl hlt)
    have hjl_pair : ∀ u v : Fin S.n,
        |(1 / (P.k_JL : ℝ)) * (∑ j : Fin P.k_JL,
          (radDot (fun i => xMat u i - xMat v i) (fun w => bs.getD (j.val * S.n + w.val) false)) ^ 2) -
          sqDist xMat u v| ≤ S.ζReal * sqDist xMat u v := by
      intro u v; by_contra hlt; push Not at hlt; exact hgoodRad (Or.inr (Or.inl ⟨u, v, hlt⟩))
    have hjl_vert : ∀ v : Fin S.n,
        |(1 / (P.k_JL : ℝ)) * (∑ j : Fin P.k_JL,
          (radDot (xMat v) (fun w => bs.getD (j.val * S.n + w.val) false)) ^ 2) -
          vecNormSq (xMat v)| ≤ S.ζReal * vecNormSq (xMat v) := by
      intro v; by_contra hlt; push Not at hlt; exact hgoodRad (Or.inr (Or.inr ⟨v, hlt⟩))
    have hgood_call : ∀ (idx : ℕ) (hidx : idx < P.N_sdd),
        (sddRun (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode (sddInOf idx hidx (bs.take (offOf idx)))),
          ((bs.drop (offOf idx)).take slLen).map fun b => if b then 1 else 0)).1 = 1 := by
      intro idx hidx
      have hnot_idx : ¬ stepBadSDD idx bs := hgoodSDD idx hidx
      dsimp only [stepBadSDD, condBadSDD] at hnot_idx
      rw [dif_pos hidx] at hnot_idx
      have hspec := Classical.choose_spec
        (hSDD_risk (sddInOf idx hidx (bs.take (offOf idx))) slLen (hsddIn_props idx hidx (bs.take (offOf idx))).1)
      have hoff_le : offOf idx + slLen ≤ bs.length := by
        dsimp only [offOf]
        have : (idx + 1) * slLen ≤ P.N_sdd * slLen := Nat.mul_le_mul_right _ hidx
        have : idx * slLen + slLen = (idx + 1) * slLen := by ring
        omega
      have hsl_len : ((bs.drop (offOf idx)).take slLen).length = slLen := by simp; omega
      exact hspec.2 ((bs.drop (offOf idx)).take slLen) hsl_len hnot_idx
    exact sketch_good_tape_accepts a C_tS d_tS x prep hprep sddRun hSDD_sound
      lamMax vTop hlam0 hC_le_lam hv_unit hv_U hv_eig bs
      (by change P.k_JL * S.n + P.N_sdd * slLen ≤ bs.length; omega) hanti hjl_pair hjl_vert hgood_call rfl

private theorem sketchPackFn_flag (s : SegState) :
    (sketchPackFn s).1 = 0 ∨ (sketchPackFn s).1 = 1 := by
  unfold sketchPackFn; dsimp only; split_ifs <;> simp

private theorem sketchInitY_yCap_meta (a C_tS d_tS : ℕ) (S : SketchInstance)
    (prep : SketchPreproc) (hprep : SketchPreprocSpec a C_tS d_tS S prep) (xs : List ℕ) :
    let P := mkSketchParams a S
    let init := sketchInitYFn (prep, xs)
    init.2 = (prep, xs) ∧ init.1.2.1.length = S.n * P.k_JL ∧
      init.1.2.2.length = S.n * P.k_JL ∧
      (∀ w ∈ init.1.2.1, w ≤ P.yCap) ∧ (∀ w ∈ init.1.2.2, w ≤ P.yCap) := by
  intro P init
  dsimp only [init, sketchInitYFn]
  rw [hprep.n_eq, hprep.Dπ_eq, hprep.k_eq, hprep.Dq_eq, hprep.DY_eq, hprep.yCap_eq]
  refine ⟨rfl, by simp [sketchNormKeepFn, P], by simp [sketchNormKeepFn, P], ?_, ?_⟩
  · intro w hw; simp only [sketchNormKeepFn, List.mem_map, List.mem_range] at hw
    obtain ⟨i, _, rfl⟩ := hw; unfold cenRescalePosWord; dsimp only [P]; split_ifs <;> omega
  · intro w hw; simp only [sketchNormKeepFn, List.mem_map, List.mem_range] at hw
    obtain ⟨i, _, rfl⟩ := hw; unfold cenRescaleNegWord; dsimp only [P]; split_ifs <;> omega

private theorem matMean_ub (k D_π yCap : ℕ) (piL y1 y2 : List ℕ)
    (hpiB : ∀ w ∈ piL, w ≤ D_π) (hcap1 : ∀ w ∈ y1, w ≤ yCap) (hcap2 : ∀ w ∈ y2, w ≤ yCap) :
    ∀ (rem idx : ℕ) (mp mn : List ℕ) (B : ℕ),
      (∀ w ∈ mp, w ≤ B) → (∀ w ∈ mn, w ≤ B) →
      let f := Countdown.run matMeanDone matMeanStep rem
        ((rem, idx, k), (mp, mn), (piL, y1, y2))
      (∀ w ∈ f.2.1.1, w ≤ B + rem * (D_π * yCap)) ∧
      (∀ w ∈ f.2.1.2, w ≤ B + rem * (D_π * yCap)) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ h1 h2; simp only [Countdown.run, zero_mul, add_zero]; exact ⟨h1, h2⟩
  | succ rem ih =>
    intro idx mp mn B h1 h2
    simp only [Countdown.run, matMeanDone, ↓reduceIte, matMeanStep]
    have hpi_l : piL.getD (idx / k) 0 ≤ D_π := by
      by_cases h : idx / k < piL.length
      · rw [List.getD_eq_getElem _ _ h]; exact hpiB _ (List.getElem_mem h)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
    have hs1_l : y1.getD idx 0 ≤ yCap := by
      by_cases h : idx < y1.length
      · rw [List.getD_eq_getElem _ _ h]; exact hcap1 _ (List.getElem_mem h)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
    have hs2_l : y2.getD idx 0 ≤ yCap := by
      by_cases h : idx < y2.length
      · rw [List.getD_eq_getElem _ _ h]; exact hcap2 _ (List.getElem_mem h)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
    have htp : piL.getD (idx / k) 0 * y1.getD idx 0 ≤ D_π * yCap := Nat.mul_le_mul hpi_l hs1_l
    have htn : piL.getD (idx / k) 0 * y2.getD idx 0 ≤ D_π * yCap := Nat.mul_le_mul hpi_l hs2_l
    have hmp_l : mp.getD (idx % k) 0 ≤ B := by
      by_cases h : idx % k < mp.length
      · rw [List.getD_eq_getElem _ _ h]; exact h1 _ (List.getElem_mem h)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
    have hmn_l : mn.getD (idx % k) 0 ≤ B := by
      by_cases h : idx % k < mn.length
      · rw [List.getD_eq_getElem _ _ h]; exact h2 _ (List.getElem_mem h)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
    have hsetP : ∀ w ∈ mp.set (idx % k) (mp.getD (idx % k) 0 + piL.getD (idx / k) 0 * y1.getD idx 0),
        w ≤ B + D_π * yCap :=
      list_mem_set_le (fun w hm => (h1 w hm).trans (Nat.le_add_right _ _)) (Nat.add_le_add hmp_l htp)
    have hsetN : ∀ w ∈ mn.set (idx % k) (mn.getD (idx % k) 0 + piL.getD (idx / k) 0 * y2.getD idx 0),
        w ≤ B + D_π * yCap :=
      list_mem_set_le (fun w hm => (h2 w hm).trans (Nat.le_add_right _ _)) (Nat.add_le_add hmn_l htn)
    have hih := ih (idx + 1) _ _ (B + D_π * yCap) hsetP hsetN
    have hring : B + D_π * yCap + rem * (D_π * yCap) = B + (rem + 1) * (D_π * yCap) := by ring
    rw [hring] at hih; exact hih

private theorem sketchMetric_ent_bound (a M nk D_π yCap : ℕ) (hM1 : 1 ≤ M)
    (hnk_M : nk ≤ (100 * (a + 12)) * M ^ 4)
    (hDπ_M : D_π ≤ M)
    (hyCap_M : yCap ≤ (5000000000 * (a + 12)) * M ^ 9) :
    (nk + 1) * (D_π * yCap) < ((1000000000000 * (a + 12) ^ 2) + 1000) * M ^ 18 := by
  have hM4 : 1 ≤ M ^ 4 := Nat.one_le_pow 4 M hM1
  have hM18 : 1 ≤ M ^ 18 := Nat.one_le_pow 18 M hM1
  have hnk1 : nk + 1 ≤ (101 * (a + 12)) * M ^ 4 := by nlinarith only [hnk_M, hM4]
  have hDπ_y : D_π * yCap ≤ (5000000000 * (a + 12)) * M ^ 10 := by
    calc D_π * yCap ≤ M * ((5000000000 * (a + 12)) * M ^ 9) := Nat.mul_le_mul hDπ_M hyCap_M
      _ = (5000000000 * (a + 12)) * M ^ 10 := by
          rw [Nat.mul_left_comm, ← pow_succ']
  have h14 : M ^ 14 ≤ M ^ 18 := Nat.pow_le_pow_right hM1 (by decide)
  have hprod : (nk + 1) * (D_π * yCap) ≤
      ((101 * (a + 12)) * (5000000000 * (a + 12))) * M ^ 14 := by
    calc _ ≤ ((101 * (a + 12)) * M ^ 4) * ((5000000000 * (a + 12)) * M ^ 10) :=
          Nat.mul_le_mul hnk1 hDπ_y
      _ = ((101 * (a + 12)) * (5000000000 * (a + 12))) * (M ^ 4 * M ^ 10) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (M ^ 4), ← Nat.mul_assoc]
      _ = ((101 * (a + 12)) * (5000000000 * (a + 12))) * M ^ 14 := by rw [← pow_add]
  have hcoef : (101 * (a + 12)) * (5000000000 * (a + 12)) < (1000000000000 * (a + 12) ^ 2) + 1000 := by
    nlinarith only []
  have h14m := Nat.mul_le_mul_left ((101 * (a + 12)) * (5000000000 * (a + 12))) h14
  nlinarith only [hprod, h14m, hcoef, hM18]

private theorem output_code_length (fl den : ℕ) (xs ys : List (ℕ × ℕ)) :
    (Formalgo.Code.encode (Value := ℕ) ((fl, den, xs, ys) : Output)).length =
      4 + 2 * xs.length + 2 * ys.length := by
  change (([fl] ++ ([den] ++
    ((xs.length :: xs.flatMap (fun p : ℕ × ℕ => [p.1, p.2])) ++
      (ys.length :: ys.flatMap (fun p : ℕ × ℕ => [p.1, p.2])))))).length = _
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_flatMap]
  have hlen2 : ∀ l : List (ℕ × ℕ), (l.map (fun _ : ℕ × ℕ => 0 + 1 + 1)).sum = 2 * l.length := by
    intro l
    have hm : l.map (fun _ : ℕ × ℕ => 0 + 1 + 1) = List.replicate l.length 2 := by
      apply List.ext_getElem (by simp); intro i _ _; simp
    rw [hm, List.sum_replicate, smul_eq_mul]; omega
  rw [hlen2 xs, hlen2 ys]; omega

private theorem sketchRegion_metric_bound (a C_tS d_tS : ℕ)
    (sddRun : List ℕ × List ℕ → Output) (x : SketchInput) (xs : List ℕ) :
    let raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
    let C_met : ℕ := (1000000000000 * (a + 12) ^ 2) + 1000
    inputMetric (sketchRunFn a C_tS d_tS sddRun (raw, xs)) ≤
      C_met * (inputMetric raw + inputMetric xs + PublicInput.R x + 2) ^ 18 := by
  intro raw C_met
  let S := x.1
  have hV : S.Valid := x.2
  let P := mkSketchParams a S
  let L := logScale x
  obtain ⟨prep, hprep_eq⟩ : ∃ p, sketchPreprocess a C_tS d_tS raw = p := ⟨_, rfl⟩
  have hprep : SketchPreprocSpec a C_tS d_tS S prep := by
    rw [← hprep_eq]; exact sketchPreprocess_spec a C_tS d_tS S hV
  have hpb := sketchParams_poly_bounds a C_tS d_tS x
  dsimp only at hpb
  have hL_def : L = Nat.clog 2 S.R + 1 := rfl
  obtain ⟨init, hinit_eq⟩ : ∃ z, sketchInitYFn (prep, xs) = z := ⟨_, rfl⟩
  obtain ⟨segFin, hseg_eq⟩ : ∃ sf, Countdown.run segDone (segStepFn sddRun) prep.1.1.2.2.2
      ((prep.1.1.2.2.2, 0, init.1.1), init.1.2, init.2) = sf := ⟨_, rfl⟩
  obtain ⟨M, hM_eq⟩ : ∃ m, inputMetric raw + inputMetric xs + S.R + 2 = m := ⟨_, rfl⟩
  have hRp_le_M : S.R + 2 ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have hM18 : 1 ≤ M ^ 18 := Nat.one_le_pow 18 M hM1
  change inputMetric (sketchRunFn a C_tS d_tS sddRun (raw, xs)) ≤
    C_met * (inputMetric raw + inputMetric xs + S.R + 2) ^ 18
  rw [hM_eq, sketchRunFn_eq a C_tS d_tS sddRun raw xs prep hprep_eq init hinit_eq segFin hseg_eq]
  unfold sketchPackFn
  dsimp only
  split_ifs with hfl
  · have hinit_meta := sketchInitY_yCap_meta a C_tS d_tS S prep hprep xs
    dsimp only at hinit_meta
    rw [hinit_eq] at hinit_meta
    have hseg_inv := seg_yCap_inv sddRun prep.1.1.2.2.2 ((prep.1.1.2.2.2, 0, init.1.1), init.1.2, init.2)
      (hinit_meta.2.1.trans hinit_meta.2.2.1.symm)
      (by rw [hinit_meta.1, hprep.yCap_eq]; exact hinit_meta.2.2.2.1)
      (by rw [hinit_meta.1, hprep.yCap_eq]; exact hinit_meta.2.2.2.2)
    dsimp only at hseg_inv
    rw [hseg_eq] at hseg_inv
    have hpt : segFin.2.2 = (prep, xs) := hseg_inv.1.trans hinit_meta.1
    have hcap1 : ∀ w ∈ segFin.2.1.1, w ≤ P.yCap := by
      have := hseg_inv.2.2.2.1; rw [hinit_meta.1, hprep.yCap_eq] at this; exact this
    have hcap2 : ∀ w ∈ segFin.2.1.2, w ≤ P.yCap := by
      have := hseg_inv.2.2.2.2; rw [hinit_meta.1, hprep.yCap_eq] at this; exact this
    have hpiB : ∀ w ∈ prep.2.2.1, w ≤ S.D_π := by
      intro w hw; obtain ⟨v, hv, rfl⟩ := List.mem_iff_getElem.mp hw
      have hvlt : v < S.n := by rw [← hprep.piL_len]; exact hv
      rw [← List.getD_eq_getElem _ 0 hv, hprep.piL_get ⟨v, hvlt⟩, ← hV.piNum_sum]
      exact Finset.single_le_sum (f := fun u : Fin S.n => S.piNum u)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨v, hvlt⟩ : Fin S.n))
    have hL_le_M : L ≤ M := by
      have : L ≤ S.R + 2 := by have := nat_clog_two_le_self S.R; omega
      omega
    have hk_M : P.k_JL ≤ (100 * (a + 12)) * M ^ 3 := by
      have h1 : S.D_ζ ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by unfold SketchInstance.R at hRp_le_M; omega) 2
      calc P.k_JL ≤ (100 * (a + 12)) * S.D_ζ ^ 2 * L := hpb.2.1
        _ ≤ (100 * (a + 12)) * M ^ 2 * M := Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) hL_le_M
        _ = (100 * (a + 12)) * M ^ 3 := by rw [Nat.mul_assoc, ← pow_succ]
    have hnk_M : S.n * P.k_JL ≤ (100 * (a + 12)) * M ^ 4 := by
      calc S.n * P.k_JL ≤ M * ((100 * (a + 12)) * M ^ 3) :=
            Nat.mul_le_mul (by unfold SketchInstance.R at hRp_le_M; omega) hk_M
        _ = (100 * (a + 12)) * M ^ 4 := by rw [Nat.mul_left_comm, ← pow_succ']
    have hDY_M : P.D_Y ≤ (400000000 * (a + 12)) * M ^ 8 :=
      hpb.2.2.2.2.2.1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hRp_le_M 8))
    have hyCap_M : P.yCap ≤ (5000000000 * (a + 12)) * M ^ 9 :=
      hpb.2.2.2.2.2.2.1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hRp_le_M 9))
    have hm0 := matMean_ub P.k_JL S.D_π P.yCap prep.2.2.1 segFin.2.1.1 segFin.2.1.2
      hpiB hcap1 hcap2 (S.n * P.k_JL) 0 (List.replicate P.k_JL 0) (List.replicate P.k_JL 0) 0
      (fun w hw => by simp [List.mem_replicate] at hw; omega)
      (fun w hw => by simp [List.mem_replicate] at hw; omega)
    simp only [Nat.zero_add] at hm0
    have hent_M : (S.n * P.k_JL + 1) * (S.D_π * P.yCap) < C_met * M ^ 18 :=
      sketchMetric_ent_bound a M (S.n * P.k_JL) S.D_π P.yCap hM1 hnk_M
        (by unfold SketchInstance.R at hRp_le_M; omega) hyCap_M
    apply Engine.WordMetric.metric_le
    · rw [hpt, hprep.n_eq, hprep.Dπ_eq, hprep.k_eq, hprep.DY_eq]
      rw [Engine.WordMetric.prod_iff, Engine.WordMetric.prod_iff, Engine.WordMetric.prod_iff,
        Engine.WordMetric.nat_iff, Engine.WordMetric.nat_iff, Engine.WordMetric.list_iff,
        Engine.WordMetric.list_iff]
      have hc2 : 2 ≤ C_met := by dsimp only [C_met]; omega
      refine ⟨by nlinarith only [hc2, hM18],
        by have h1 : S.D_π * P.D_Y ≤ (400000000 * (a + 12)) * M ^ 9 := by
             calc S.D_π * P.D_Y ≤ M * ((400000000 * (a + 12)) * M ^ 8) :=
                   Nat.mul_le_mul (by unfold SketchInstance.R at hRp_le_M; omega) hDY_M
               _ = (400000000 * (a + 12)) * M ^ 9 := by rw [Nat.mul_left_comm, ← pow_succ']
           have h9 : M ^ 9 ≤ M ^ 18 := Nat.pow_le_pow_right hM1 (by decide)
           have h9m := Nat.mul_le_mul_left (400000000 * (a + 12)) h9
           have hcD : 400000000 * (a + 12) < C_met := by dsimp only [C_met]; nlinarith only []
           nlinarith only [h1, h9m, hcD, hM18],
        ⟨by simp; nlinarith only [hc2, hM18], fun p hp => by
          simp at hp; subst hp
          rw [Engine.WordMetric.prod_iff, Engine.WordMetric.nat_iff, Engine.WordMetric.nat_iff]
          have h3 : M ^ 3 ≤ M ^ 18 := Nat.pow_le_pow_right hM1 (by decide)
          have h3m := Nat.mul_le_mul_left (100 * (a + 12)) h3
          have hcK : 100 * (a + 12) < C_met := by dsimp only [C_met]; nlinarith only []
          exact ⟨by nlinarith only [hk_M, h3m, hcK, hM18], by nlinarith only [hc2, hM18]⟩⟩,
        ⟨by simp [zipPairs]
            have h4 : M ^ 4 ≤ M ^ 18 := Nat.pow_le_pow_right hM1 (by decide)
            have h4m := Nat.mul_le_mul_left (100 * (a + 12)) h4
            have hcK : 100 * (a + 12) ≤ C_met := by dsimp only [C_met]; nlinarith only []
            nlinarith only [hnk_M, h4m, hcK, hM18],
         fun p hp => by
          simp only [zipPairs, List.mem_map, List.mem_range] at hp
          obtain ⟨i, hi, rfl⟩ := hp
          have hlt : i < S.n * P.k_JL := by simpa using hi
          rw [Engine.WordMetric.prod_iff, Engine.WordMetric.nat_iff, Engine.WordMetric.nat_iff]
          rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact hlt),
            List.getElem_map, List.getElem_range,
            List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact hlt),
            List.getElem_map, List.getElem_range]
          unfold packPosWord packNegWord; dsimp only [Countdown.output, matMeanRem]
          have hs1_l : segFin.2.1.1.getD i 0 ≤ P.yCap := by
            by_cases h : i < segFin.2.1.1.length
            · rw [List.getD_eq_getElem _ _ h]; exact hcap1 _ (List.getElem_mem h)
            · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
          have hs2_l : segFin.2.1.2.getD i 0 ≤ P.yCap := by
            by_cases h : i < segFin.2.1.2.length
            · rw [List.getD_eq_getElem _ _ h]; exact hcap2 _ (List.getElem_mem h)
            · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
          set mm := Countdown.run matMeanDone matMeanStep (S.n * P.k_JL)
            ((S.n * P.k_JL, 0, P.k_JL), (List.replicate P.k_JL 0, List.replicate P.k_JL 0),
             (prep.2.2.1, segFin.2.1.1, segFin.2.1.2))
          have hm1_l : mm.2.1.1.getD (i % P.k_JL) 0 ≤ (S.n * P.k_JL) * (S.D_π * P.yCap) := by
            by_cases h : i % P.k_JL < mm.2.1.1.length
            · rw [List.getD_eq_getElem _ _ h]; exact hm0.1 _ (List.getElem_mem h)
            · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
          have hm2_l : mm.2.1.2.getD (i % P.k_JL) 0 ≤ (S.n * P.k_JL) * (S.D_π * P.yCap) := by
            by_cases h : i % P.k_JL < mm.2.1.2.length
            · rw [List.getD_eq_getElem _ _ h]; exact hm0.2 _ (List.getElem_mem h)
            · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
          have hring : S.D_π * P.yCap + (S.n * P.k_JL) * (S.D_π * P.yCap) = (S.n * P.k_JL + 1) * (S.D_π * P.yCap) := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
          have hP_le : S.D_π * segFin.2.1.1.getD i 0 + mm.2.1.2.getD (i % P.k_JL) 0 ≤
              (S.n * P.k_JL + 1) * (S.D_π * P.yCap) := by
            have := Nat.mul_le_mul_left S.D_π hs1_l; omega
          have hN_le : S.D_π * segFin.2.1.2.getD i 0 + mm.2.1.1.getD (i % P.k_JL) 0 ≤
              (S.n * P.k_JL + 1) * (S.D_π * P.yCap) := by
            have := Nat.mul_le_mul_left S.D_π hs2_l; omega
          exact ⟨le_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt hP_le hent_M)),
                 le_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt hN_le hent_M))⟩⟩⟩
    · rw [hpt, hprep.n_eq, hprep.Dπ_eq, hprep.k_eq, hprep.DY_eq, output_code_length]
      simp only [List.length_cons, List.length_nil, zipPairs, List.length_map, List.length_range]
      have h4 : M ^ 4 ≤ M ^ 18 := Nat.pow_le_pow_right hM1 (by decide)
      have h4m := Nat.mul_le_mul_left (100 * (a + 12)) h4
      have hcK : 200 * (a + 12) + 6 ≤ C_met := by dsimp only [C_met]; nlinarith only []
      nlinarith only [hnk_M, h4m, hcK, hM18]
  · apply Engine.WordMetric.metric_le
    · rw [Engine.WordMetric.prod_iff, Engine.WordMetric.prod_iff, Engine.WordMetric.prod_iff,
        Engine.WordMetric.nat_iff, Engine.WordMetric.nat_iff, Engine.WordMetric.list_iff]
      have hc2 : 2 ≤ C_met := by dsimp only [C_met]; omega
      exact ⟨Nat.zero_le _, by nlinarith only [hc2, hM18],
        ⟨Nat.zero_le _, fun _ h => by simp at h⟩, ⟨Nat.zero_le _, fun _ h => by simp at h⟩⟩
    · rw [output_code_length]
      simp only [List.length_nil]
      have hc4 : 4 ≤ C_met := by dsimp only [C_met]; omega
      nlinarith only [hc4, hM18]

private theorem sketchRegion_k_bound (a C_tS d_tS : ℕ)
    (sddRun : List ℕ × List ℕ → Output) (x : SketchInput) (xs : List ℕ) :
    let raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
    ((sketchRunFn a C_tS d_tS sddRun (raw, xs)).2.2.1.getD 0 (0, 0)).1 ≤
      (100 * (a + 12)) * x.1.D_ζ ^ 2 * logScale x := by
  intro raw
  let S := x.1
  have hV : S.Valid := x.2
  let P := mkSketchParams a S
  let L := logScale x
  obtain ⟨prep, hprep_eq⟩ : ∃ p, sketchPreprocess a C_tS d_tS raw = p := ⟨_, rfl⟩
  have hprep : SketchPreprocSpec a C_tS d_tS S prep := by
    rw [← hprep_eq]; exact sketchPreprocess_spec a C_tS d_tS S hV
  have hpb := sketchParams_poly_bounds a C_tS d_tS x
  dsimp only at hpb
  obtain ⟨init, hinit_eq⟩ : ∃ z, sketchInitYFn (prep, xs) = z := ⟨_, rfl⟩
  obtain ⟨segFin, hseg_eq⟩ : ∃ sf, Countdown.run segDone (segStepFn sddRun) prep.1.1.2.2.2
      ((prep.1.1.2.2.2, 0, init.1.1), init.1.2, init.2) = sf := ⟨_, rfl⟩
  have hinit_meta := sketchInitY_yCap_meta a C_tS d_tS S prep hprep xs
  dsimp only at hinit_meta
  rw [hinit_eq] at hinit_meta
  have hseg_inv := seg_yCap_inv sddRun prep.1.1.2.2.2 ((prep.1.1.2.2.2, 0, init.1.1), init.1.2, init.2)
    (hinit_meta.2.1.trans hinit_meta.2.2.1.symm)
    (by rw [hinit_meta.1, hprep.yCap_eq]; exact hinit_meta.2.2.2.1)
    (by rw [hinit_meta.1, hprep.yCap_eq]; exact hinit_meta.2.2.2.2)
  dsimp only at hseg_inv
  rw [hseg_eq] at hseg_inv
  have hpt : segFin.2.2 = (prep, xs) := hseg_inv.1.trans hinit_meta.1
  rw [sketchRunFn_eq a C_tS d_tS sddRun raw xs prep hprep_eq init hinit_eq segFin hseg_eq]
  unfold sketchPackFn
  dsimp only
  split_ifs with hfl
  · dsimp only; rw [hpt, hprep.k_eq]; exact hpb.2.1
  · exact Nat.zero_le _

private theorem sketchRegion_tapeNeed_le (a C_tS d_tS : ℕ) (x : SketchInput) :
    let raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
    let C_logS : ℕ := 12000000000 * (a + 12) + 2100
    let C_it : ℕ := 4000000000 * (a + 12) + 500
    let C_sl : ℕ := C_tS * (C_it + 1) * C_logS ^ d_tS
    let C_tape : ℕ := 100 * (a + 12) + (3000 * (a + 12)) * C_sl
    let d_tape : ℕ := d_tS + 3
    (mkSketchParams a x.1).k_JL * x.1.n +
      (mkSketchParams a x.1).N_sdd * (sketchPreprocess a C_tS d_tS raw).1.2.2.2.2.1 ≤
      C_tape * PublicInput.size x * (logScale x) ^ d_tape := by
  intro raw C_logS C_it C_sl C_tape d_tape
  set S := x.1
  have hV : S.Valid := x.2
  set P := mkSketchParams a S
  set L := logScale x
  set prep := sketchPreprocess a C_tS d_tS raw
  have hprep : SketchPreprocSpec a C_tS d_tS S prep := sketchPreprocess_spec a C_tS d_tS S hV
  have hpb := sketchParams_poly_bounds a C_tS d_tS x
  dsimp only at hpb
  have hL_def : L = Nat.clog 2 S.R + 1 := rfl
  have hL1 : 1 ≤ L := by omega
  have hsl_le : prep.1.2.2.2.2.1 ≤ C_sl * (S.n + S.m + 1) * L ^ (d_tS + 1) := by
    rw [hprep.sddSliceLen_eq]
    have h1_raw : 2 * Nat.clog 2 (2 * S.n * (2 * S.D_π * S.D_π * P.yCap + 1) * S.sddDM * P.D_Y + 2) + 2 ≤
        C_it * L := hpb.2.2.2.2.2.2.2.1
    have h1 : (2 * Nat.clog 2 (2 * S.n * (2 * S.D_π * S.D_π * P.yCap + 1) * S.sddDM * P.D_Y + 2) + 2) + 1 ≤
        (C_it + 1) * L := by
      have hdist : (C_it + 1) * L = C_it * L + L := by ring
      omega
    have hLog_raw : Nat.clog 2 (sketchSDDRBound S.n S.m S.D_π S.sddDM
        (S.σNum * S.κNum * S.ε₀Den * S.D_x * S.D_d)
        (S.D_π * S.σNum * S.ε₀Num * S.κDen * S.D_x)
        (S.D_π * S.σDen * S.κNum * S.ε₀Den * S.D_d) S.xMaxNum S.dMaxNum P.D_Y P.yCap
        (2 * Nat.clog 2 (2 * S.n * (2 * S.D_π * S.D_π * P.yCap + 1) * S.sddDM * P.D_Y + 2) + 2)) + 1 ≤
        C_logS * L := hpb.2.2.2.2.2.2.2.2.2
    have h2 : (Nat.clog 2 (sketchSDDRBound S.n S.m S.D_π S.sddDM
        (S.σNum * S.κNum * S.ε₀Den * S.D_x * S.D_d)
        (S.D_π * S.σNum * S.ε₀Num * S.κDen * S.D_x)
        (S.D_π * S.σDen * S.κNum * S.ε₀Den * S.D_d) S.xMaxNum S.dMaxNum P.D_Y P.yCap
        (2 * Nat.clog 2 (2 * S.n * (2 * S.D_π * S.D_π * P.yCap + 1) * S.sddDM * P.D_Y + 2) + 2)) + 1) ^ d_tS ≤
        C_logS ^ d_tS * L ^ d_tS := by
      calc _ ≤ (C_logS * L) ^ d_tS := Nat.pow_le_pow_left hLog_raw d_tS
        _ = C_logS ^ d_tS * L ^ d_tS := mul_pow _ _ _
    calc _ ≤ C_tS * ((S.n + S.m + 1) * ((C_it + 1) * L)) * (C_logS ^ d_tS * L ^ d_tS) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left C_tS (Nat.mul_le_mul_left (S.n + S.m + 1) h1)) h2
      _ = C_sl * (S.n + S.m + 1) * L ^ (d_tS + 1) := by dsimp [C_sl]; rw [pow_succ']; ring
  have hsz_x : PublicInput.size x = (S.n + S.m + 1) * S.D_ζ ^ 2 * (P.b + 1) * (S.t + 1) := rfl
  have hpart1 : P.k_JL * S.n ≤ (100 * (a + 12)) * PublicInput.size x * L ^ d_tape := by
    have h1 : S.n ≤ S.n + S.m + 1 := by omega
    have h2 : 1 ≤ (P.b + 1) * (S.t + 1) := by nlinarith
    have hLp : L ≤ L ^ d_tape := by
      simpa only [pow_one] using Nat.pow_le_pow_right hL1 (show 1 ≤ d_tape by dsimp only [d_tape]; omega)
    calc P.k_JL * S.n ≤ ((100 * (a + 12)) * S.D_ζ ^ 2 * L) * (S.n + S.m + 1) := Nat.mul_le_mul hpb.2.1 h1
      _ = (100 * (a + 12)) * ((S.n + S.m + 1) * S.D_ζ ^ 2) * L := by ring
      _ ≤ (100 * (a + 12)) * ((S.n + S.m + 1) * S.D_ζ ^ 2 * ((P.b + 1) * (S.t + 1))) * L ^ d_tape := by
          have hsub : (S.n + S.m + 1) * S.D_ζ ^ 2 ≤ (S.n + S.m + 1) * S.D_ζ ^ 2 * ((P.b + 1) * (S.t + 1)) :=
            Nat.le_mul_of_pos_right _ h2
          exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hsub) hLp
      _ = (100 * (a + 12)) * PublicInput.size x * L ^ d_tape := by rw [hsz_x]; ring
  have hpart2 : P.N_sdd * prep.1.2.2.2.2.1 ≤ ((3000 * (a + 12)) * C_sl) * PublicInput.size x * L ^ d_tape := by
    calc P.N_sdd * prep.1.2.2.2.2.1
        ≤ ((3000 * (a + 12)) * S.D_ζ ^ 2 * (P.b + 1) * (S.t + 1) * L ^ 2) *
          (C_sl * (S.n + S.m + 1) * L ^ (d_tS + 1)) := Nat.mul_le_mul hpb.2.2.2.2.1 hsl_le
      _ = ((3000 * (a + 12)) * C_sl) * ((S.n + S.m + 1) * S.D_ζ ^ 2 * (P.b + 1) * (S.t + 1)) *
          (L ^ 2 * L ^ (d_tS + 1)) := by ring
      _ = ((3000 * (a + 12)) * C_sl) * PublicInput.size x * L ^ d_tape := by
          rw [← pow_add, hsz_x]; congr 2; dsimp only [d_tape]; omega
  have hdist : C_tape * PublicInput.size x * L ^ d_tape =
      (100 * (a + 12)) * PublicInput.size x * L ^ d_tape +
      ((3000 * (a + 12)) * C_sl) * PublicInput.size x * L ^ d_tape := by dsimp [C_tape]; ring
  omega

/-- **Master Theorem: Compiled Word-RAM Π-Space Matrix-Exponential Sketcher (`sketchRegion`)**:
For every inverse-polynomial failure exponent `a : ℕ`, there is a compiled `VerifiedRegion`
computing a centered Π-space sketch `Y ∈ ℝ^{n × k_JL}` (`k_JL = Θ(log(n R) / ζ²)`) over
`sddSolverRegion (a + 3)` with:
- binary flag `y.1 ∈ {0, 1}`,
- unconditional near-linear cost `O((PublicInput.size x + xs.length + 1) · polylog R)`
  (`= Õ((n + m + 1) · (b + 1) · (t + 1) / ζ²)`),
- polynomial output `inputMetric`,
- failure probability `≤ 1 / R^a` on any tape length `N ≥ tapeNeed`, off which BOTH `y.1 = 1`
  AND `x.accepts y` hold (simultaneously approximating `(M̃_{x,d} · Q_t).trace` within `4 ζ`
  for ALL `x ≥ 0, d ≥ 0`)! -/
theorem sketchRegion (a : ℕ) :
    ∃ (run : List ℕ × List ℕ → Output)
      (R_reg : VerifiedRegion run)
      (C_tape d_tape C_cost d_cost C_met d_met C_k : ℕ),
      ∀ (x : SketchInput),
        let raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
        let tapeNeed := C_tape * PublicInput.size x * (logScale x) ^ d_tape
        (∀ xs : List ℕ, (run (raw, xs)).1 = 0 ∨ (run (raw, xs)).1 = 1) ∧
        (∀ xs : List ℕ,
          R_reg.plan.cost (raw, xs) ≤
            C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost) ∧
        (∀ xs : List ℕ,
          inputMetric (run (raw, xs)) ≤
            C_met * (inputMetric raw + inputMetric xs + PublicInput.R x + 2) ^ d_met) ∧
        (∀ xs : List ℕ,
          ((run (raw, xs)).2.2.1.getD 0 (0, 0)).1 ≤ C_k * x.1.D_ζ ^ 2 * logScale x) ∧
        (∀ N : ℕ, tapeNeed ≤ N →
          ∃ bad : List Bool → Prop,
            (Formalgo.Algorithms.BlockConvexFlow.tapeFraction N bad : ℝ) ≤
              1 / (PublicInput.R x : ℝ) ^ a ∧
            ∀ bs : List Bool, bs.length = N → ¬ bad bs →
              let y := run (raw, bs.map fun b => if b then 1 else 0)
              y.1 = 1 ∧ SketchInput.accepts x y) := by
  obtain ⟨sddRun, R_sdd, C_tS, d_tS, C_cS, d_cS, _, _, hSDD⟩ := sddSolverRegion (a + 3)
  let C_logS : ℕ := 12000000000 * (a + 12) + 2100
  let C_it : ℕ := 4000000000 * (a + 12) + 500
  let C_sl : ℕ := C_tS * (C_it + 1) * C_logS ^ d_tS
  let C_sddSt : ℕ := C_cS * (C_it + 1 + C_sl + 1) * C_logS ^ d_cS + 6 * C_sl + 200
  let C_mCol : ℕ := C_sddSt + 100
  let C_tay : ℕ := (100 * (a + 12)) * (C_mCol + 20) + 10
  let C_seg : ℕ := 30 * (C_tay + 5) + (6000 * (a + 12) + 5000) + 200
  let C_cost : ℕ := C_seg + (500 * (a + 12) + 20 * d_tS + C_tS + 1000) +
    (6000 * (a + 12) + 5000) + 5000 * (a + 12) + 500
  let d_cost : ℕ := d_tS + d_cS + 4
  let C_tape : ℕ := 100 * (a + 12) + (3000 * (a + 12)) * C_sl
  let d_tape : ℕ := d_tS + 3
  let C_met : ℕ := (1000000000000 * (a + 12) ^ 2) + 1000
  let C_k : ℕ := 100 * (a + 12)
  refine ⟨sketchRunFn a C_tS d_tS sddRun, sketchFullRegion a C_tS d_tS sddRun R_sdd,
    C_tape, d_tape, C_cost, d_cost, C_met, 18, C_k, ?_⟩
  intro x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro xs
    exact sketchPackFn_flag _
  · intro xs
    have h := sketchRegion_cost_bound a C_tS d_tS C_cS d_cS sddRun R_sdd
      (fun I sl => (hSDD I).2.2.1 sl) x xs
    refine le_trans h (le_of_eq ?_)
    rfl
  · intro xs
    exact sketchRegion_metric_bound a C_tS d_tS sddRun x xs
  · intro xs
    exact sketchRegion_k_bound a C_tS d_tS sddRun x xs
  · intro N hN
    exact sketchRegion_risk_and_soundness a C_tS d_tS sddRun
      (fun I xs h1 => (hSDD I).1 xs h1) (fun I N' hN' => (hSDD I).2.2.2.2 N' hN')
      x N ((sketchRegion_tapeNeed_le a C_tS d_tS x).trans hN)

end BlockFlow.Word.DirectedSpectral
