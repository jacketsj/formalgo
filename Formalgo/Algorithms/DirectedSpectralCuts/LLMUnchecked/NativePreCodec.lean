import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.PreCodec
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.NativePostCodec

set_option linter.all false

/-! # Native homogeneity-scaling pre-codecs for `DirectedSpectralCuts`

LLM-generated; not checked by a human.

Adapts native `CutInput` / `OptInput` (with `Option ℕ` capacities, `Option ℚ` balance `κ`, and
`ℚ` accuracy parameters `δ, ε ∈ (0, 1]`) to the internal `DirectedCutData` / `DirectedSpectralData`
formats in linear WordRAM time by scaling capacities by `S / U` where `S = δ.den`.
-/

set_option synthInstance.maxSize 512

namespace Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.NativePreCodec

open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.Flow.LLMUnchecked.StreamCodecs
open Formalgo.Algorithms.Flow.LLMUnchecked.ChannelHelpers
open Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Word
open Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Codec
open Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.PreCodec
open Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.NativePostCodec

/-! ## 1. Native inputs, validity, scaling adapter, and `Code.encode` characterizations -/

/-- Native mixed-capacity cut input matching `DirectedSpectralCuts.CutInput`. -/
abbrev NativeCutInput :=
  Σ n m, Σ G : MultiDigraph (Fin n) (Fin m),
    (Fin n → ℕ) × (Fin n → Option ℕ) × (G.edgeSet → Option ℕ) × Option ℚ × ℚ

/-- Native optimization input matching `DirectedSpectralCuts.OptInput`. -/
abbrev NativeOptInput := NativeCutInput × ℚ

/-- Exact native validity predicate for `NativeCutInput`. -/
def NativeValidCut {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (w : Fin n → ℕ) (cV : Fin n → Option ℕ) (cE : G.edgeSet → Option ℕ)
    (κ : Option ℚ) (δ : ℚ) : Prop :=
  G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ ∧
  2 ≤ n ∧ (∀ v, 0 < w v) ∧
  (∀ v k, cV v = some k → 0 < k) ∧
  (∀ e k, cE e = some k → 0 < k) ∧
  (∀ e, (cE e).isSome ∨ (cV (G.endpoints e).2).isSome) ∧
  (∀ q, κ = some q → 1 ≤ q ∧ ∀ v, (w v : ℝ) / (∑ u : Fin n, (w u : ℝ)) ≤ (q : ℝ) / (1 + (q : ℝ))) ∧
  0 < δ ∧ δ ≤ 1

/-- Exact native validity predicate for `NativeOptInput`. -/
def NativeValidOpt (x : NativeOptInput) : Prop :=
  let (⟨_, _, G, w, cV, cE, κ, δ⟩, ε) := x
  NativeValidCut G w cV cE κ δ ∧ 0 < ε ∧ ε ≤ 1

noncomputable def isValidNativeCut (x : NativeCutInput) : Bool :=
  open Classical in
  let ⟨_, _, G, w, cV, cE, κ, δ⟩ := x
  decide (NativeValidCut G w cV cE κ δ)

noncomputable def isValidNativeOpt (x : NativeOptInput) : Bool :=
  open Classical in
  decide (NativeValidOpt x)

def optRatNum : Option ℚ → ℕ
  | none => 0
  | some q => q.num.natAbs

def optRatDen : Option ℚ → ℕ
  | none => 1
  | some q => q.den

def optRatMax : Option ℚ → ℕ
  | none => 1
  | some q => max q.num.natAbs q.den

def optRatEnc : Option ℚ → List ℕ
  | none => [0]
  | some q => [1, if q.num < 0 then 1 else 0, q.num.natAbs, q.den]

def scaledCV (S : ℕ) {n : ℕ} (cV : Fin n → Option ℕ) : Fin n → Option ℕ :=
  fun v => (cV v).map (· * S)

def scaledCE (S : ℕ) {α : Type*} (cE : α → Option ℕ) : α → Option ℕ :=
  fun e => (cE e).map (· * S)

def kappaToNatPair (κ : Option ℚ) : Option (ℕ × ℕ) :=
  κ.map fun q => (q.num.natAbs, q.den)

def nativeEps (U : ℕ) (ε : ℚ) : ℕ :=
  (ε.num.natAbs * U) / ε.den

noncomputable def nativeU (eden : ℕ) {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (w : Fin n → ℕ) (cV : Fin n → Option ℕ) (cE : G.edgeSet → Option ℕ)
    (κ : Option ℚ) (δ : ℚ) : ℕ :=
  open Classical in
  let W := (List.ofFn w).foldr max 0
  let CV := (List.ofFn fun v : Fin n => (cV v).getD 0).foldr max 0
  let CE := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (cE e).getD 0).foldr max 0
  max (max (max (max (optRatNum κ) (optRatDen κ)) δ.den) (2 * eden))
      (max (max W CV) CE)

noncomputable def nativeMCut (x : NativeCutInput) : ℕ :=
  let ⟨_, _, _, w, cV, cE, κ, δ⟩ := x
  max (max (sSup (Set.range w)) (sSup (Set.range fun v => (cV v).getD 0)))
    (max (sSup (Set.range fun e => (cE e).getD 0))
      (max (κ.elim 0 fun q => max q.num.natAbs q.den) δ.den))

noncomputable def nativeMOpt (x : NativeOptInput) : ℕ :=
  let (⟨_, _, _, w, cV, cE, κ, δ⟩, ε) := x
  max (max (sSup (Set.range w)) (sSup (Set.range fun v => (cV v).getD 0)))
    (max (sSup (Set.range fun e => (cE e).getD 0))
      (max (κ.elim 0 fun q => max q.num.natAbs q.den) (max δ.den ε.den)))

theorem foldr_max_ge_mem {l : List ℕ} {a : ℕ} (ha : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => cases ha
  | cons x t ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp ha with rfl | ht
    · exact le_max_left _ _
    · exact le_trans (ih ht) (le_max_right _ _)

theorem foldr_max_le_all {l : List ℕ} {B : ℕ} (h : ∀ a ∈ l, a ≤ B) : l.foldr max 0 ≤ B := by
  induction l with
  | nil => exact Nat.zero_le B
  | cons x t ih =>
    simp only [List.foldr_cons]
    exact max_le (h x List.mem_cons_self) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem sSup_range_eq_foldr_max {α : Type*} [Fintype α] (f : α → ℕ) (l : List α)
    (hl : ∀ a : α, a ∈ l) :
    sSup (Set.range f) = (l.map f).foldr max 0 := by
  apply le_antisymm
  · by_cases hne : (Set.range f).Nonempty
    · refine csSup_le hne ?_
      rintro _ ⟨a, rfl⟩
      exact foldr_max_ge_mem (List.mem_map.mpr ⟨a, hl a, rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact Nat.zero_le _
  · refine foldr_max_le_all ?_
    intro y hy
    rcases List.mem_map.mp hy with ⟨a, _, rfl⟩
    exact le_csSup (Set.toFinite _).bddAbove ⟨a, rfl⟩

theorem nativeU_ge_M_cut (x : NativeCutInput) :
    nativeMCut x ≤ nativeU 1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 := by
  classical
  rcases x with ⟨n, m, G, w, cV, cE, κ, δ⟩
  dsimp only [nativeMCut, nativeU]
  have hw : sSup (Set.range w) = (List.ofFn w).foldr max 0 := by
    have h1 := sSup_range_eq_foldr_max w (List.finRange n) (fun a => List.mem_finRange a)
    have h2 : (List.finRange n).map w = List.ofFn w := by
      apply List.ext_getElem (by simp); intro i hi _; simp
    rw [h1, h2]
  have hcv : sSup (Set.range fun v => (cV v).getD 0) = (List.ofFn fun v : Fin n => (cV v).getD 0).foldr max 0 := by
    have h1 := sSup_range_eq_foldr_max (fun v => (cV v).getD 0) (List.finRange n) (fun a => List.mem_finRange a)
    have h2 : (List.finRange n).map (fun v => (cV v).getD 0) = List.ofFn (fun v : Fin n => (cV v).getD 0) := by
      apply List.ext_getElem (by simp); intro i hi _; simp
    rw [h1, h2]
  have hce : sSup (Set.range fun e => (cE e).getD 0) =
      ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (cE e).getD 0).foldr max 0 :=
    sSup_range_eq_foldr_max (fun e => (cE e).getD 0) (Set.finite_univ.toFinset : Finset G.edgeSet).sort
      (fun a => (Finset.mem_sort _).mpr (by simp))
  rw [hw, hcv, hce]
  have hk : κ.elim 0 (fun q => max q.num.natAbs q.den) ≤ max (optRatNum κ) (optRatDen κ) := by
    cases κ <;> simp [optRatNum, optRatDen]
  omega

theorem nativeU_le_M_cut (x : NativeCutInput) :
    nativeU 1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 ≤
      2 * nativeMCut x + 2 := by
  classical
  rcases x with ⟨n, m, G, w, cV, cE, κ, δ⟩
  dsimp only [nativeMCut, nativeU]
  have hw : sSup (Set.range w) = (List.ofFn w).foldr max 0 := by
    have h1 := sSup_range_eq_foldr_max w (List.finRange n) (fun a => List.mem_finRange a)
    have h2 : (List.finRange n).map w = List.ofFn w := by
      apply List.ext_getElem (by simp); intro i hi _; simp
    rw [h1, h2]
  have hcv : sSup (Set.range fun v => (cV v).getD 0) = (List.ofFn fun v : Fin n => (cV v).getD 0).foldr max 0 := by
    have h1 := sSup_range_eq_foldr_max (fun v => (cV v).getD 0) (List.finRange n) (fun a => List.mem_finRange a)
    have h2 : (List.finRange n).map (fun v => (cV v).getD 0) = List.ofFn (fun v : Fin n => (cV v).getD 0) := by
      apply List.ext_getElem (by simp); intro i hi _; simp
    rw [h1, h2]
  have hce : sSup (Set.range fun e => (cE e).getD 0) =
      ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (cE e).getD 0).foldr max 0 :=
    sSup_range_eq_foldr_max (fun e => (cE e).getD 0) (Set.finite_univ.toFinset : Finset G.edgeSet).sort
      (fun a => (Finset.mem_sort _).mpr (by simp))
  rw [hw, hcv, hce]
  have hk : max (optRatNum κ) (optRatDen κ) ≤ κ.elim 0 (fun q => max q.num.natAbs q.den) + 1 := by
    cases κ <;> simp [optRatNum, optRatDen]
  omega

theorem nativeU_ge_M_opt (x : NativeOptInput) :
    nativeMOpt x ≤ nativeU x.2.den x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2.1
      x.1.2.2.2.2.2.2.1 x.1.2.2.2.2.2.2.2 := by
  classical
  rcases x with ⟨⟨n, m, G, w, cV, cE, κ, δ⟩, ε⟩
  dsimp only [nativeMOpt, nativeU]
  have hw : sSup (Set.range w) = (List.ofFn w).foldr max 0 := by
    have h1 := sSup_range_eq_foldr_max w (List.finRange n) (fun a => List.mem_finRange a)
    have h2 : (List.finRange n).map w = List.ofFn w := by
      apply List.ext_getElem (by simp); intro i hi _; simp
    rw [h1, h2]
  have hcv : sSup (Set.range fun v => (cV v).getD 0) = (List.ofFn fun v : Fin n => (cV v).getD 0).foldr max 0 := by
    have h1 := sSup_range_eq_foldr_max (fun v => (cV v).getD 0) (List.finRange n) (fun a => List.mem_finRange a)
    have h2 : (List.finRange n).map (fun v => (cV v).getD 0) = List.ofFn (fun v : Fin n => (cV v).getD 0) := by
      apply List.ext_getElem (by simp); intro i hi _; simp
    rw [h1, h2]
  have hce : sSup (Set.range fun e => (cE e).getD 0) =
      ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (cE e).getD 0).foldr max 0 :=
    sSup_range_eq_foldr_max (fun e => (cE e).getD 0) (Set.finite_univ.toFinset : Finset G.edgeSet).sort
      (fun a => (Finset.mem_sort _).mpr (by simp))
  rw [hw, hcv, hce]
  have hk : κ.elim 0 (fun q => max q.num.natAbs q.den) ≤ max (optRatNum κ) (optRatDen κ) := by
    cases κ <;> simp [optRatNum, optRatDen]
  omega

theorem nativeU_le_M_opt (x : NativeOptInput) :
    nativeU x.2.den x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2.1
      x.1.2.2.2.2.2.2.1 x.1.2.2.2.2.2.2.2 ≤ 2 * nativeMOpt x + 2 := by
  classical
  rcases x with ⟨⟨n, m, G, w, cV, cE, κ, δ⟩, ε⟩
  dsimp only [nativeMOpt, nativeU]
  have hw : sSup (Set.range w) = (List.ofFn w).foldr max 0 := by
    have h1 := sSup_range_eq_foldr_max w (List.finRange n) (fun a => List.mem_finRange a)
    have h2 : (List.finRange n).map w = List.ofFn w := by
      apply List.ext_getElem (by simp); intro i hi _; simp
    rw [h1, h2]
  have hcv : sSup (Set.range fun v => (cV v).getD 0) = (List.ofFn fun v : Fin n => (cV v).getD 0).foldr max 0 := by
    have h1 := sSup_range_eq_foldr_max (fun v => (cV v).getD 0) (List.finRange n) (fun a => List.mem_finRange a)
    have h2 : (List.finRange n).map (fun v => (cV v).getD 0) = List.ofFn (fun v : Fin n => (cV v).getD 0) := by
      apply List.ext_getElem (by simp); intro i hi _; simp
    rw [h1, h2]
  have hce : sSup (Set.range fun e => (cE e).getD 0) =
      ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (cE e).getD 0).foldr max 0 :=
    sSup_range_eq_foldr_max (fun e => (cE e).getD 0) (Set.finite_univ.toFinset : Finset G.edgeSet).sort
      (fun a => (Finset.mem_sort _).mpr (by simp))
  rw [hw, hcv, hce]
  have hk : max (optRatNum κ) (optRatDen κ) ≤ κ.elim 0 (fun q => max q.num.natAbs q.den) + 1 := by
    cases κ <;> simp [optRatNum, optRatDen]
  omega

theorem rat_unit_iff (q : ℚ) :
    (0 < q ∧ q ≤ 1) ↔ (if q.num < 0 then 1 else 0) = 0 ∧ 1 ≤ q.num.natAbs ∧ q.num.natAbs ≤ q.den := by
  have hden : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.den_pos
  have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  constructor
  · rintro ⟨hpos, hle1⟩
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hpos
    have hnum_le : q.num ≤ (q.den : ℤ) := by
      have : (q.num : ℚ) ≤ (q.den : ℚ) := by
        rw [hq_eq, div_le_one hden] at hle1; exact hle1
      exact_mod_cast this
    have hns : ¬ q.num < 0 := by omega
    simp only [hns, ↓reduceIte]
    have habs : (q.num.natAbs : ℤ) = q.num := by rw [Int.natCast_natAbs, abs_of_pos hnum_pos]
    exact ⟨trivial, by omega, by omega⟩
  · rintro ⟨hsgn, h1, hle⟩
    have hns : ¬ q.num < 0 := by by_contra h; simp [h] at hsgn
    have hnum_pos : 0 < q.num := by omega
    have hnum_le : q.num ≤ (q.den : ℤ) := by omega
    refine ⟨Rat.num_pos.mp hnum_pos, ?_⟩
    rw [hq_eq, div_le_one hden]
    exact_mod_cast hnum_le

theorem rat_ge_one_iff (q : ℚ) :
    1 ≤ q ↔ (if q.num < 0 then 1 else 0) = 0 ∧ 1 ≤ q.num.natAbs ∧ q.den ≤ q.num.natAbs := by
  have hden : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.den_pos
  have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  have hd1 : 1 ≤ q.den := q.den_pos
  constructor
  · intro hge
    have hpos : 0 < q := lt_of_lt_of_le (by norm_num) hge
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hpos
    have hnum_ge : (q.den : ℤ) ≤ q.num := by
      have : (q.den : ℚ) ≤ (q.num : ℚ) := by
        rw [hq_eq, one_le_div hden] at hge; exact hge
      exact_mod_cast this
    have hns : ¬ q.num < 0 := by omega
    have habs : (q.num.natAbs : ℤ) = q.num := by rw [Int.natCast_natAbs, abs_of_pos hnum_pos]
    simp only [hns, ↓reduceIte]
    exact ⟨trivial, by omega, by omega⟩
  · rintro ⟨hsgn, h1, hge⟩
    have hns : ¬ q.num < 0 := by by_contra h; simp [h] at hsgn
    have hnum_ge : (q.den : ℤ) ≤ q.num := by omega
    rw [hq_eq, one_le_div hden]
    exact_mod_cast hnum_ge

theorem rat_cast_eq_natAbs_div {q : ℚ} (hq : 0 < q) :
    (q : ℝ) = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
  have hqR : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
  rw [hqR]
  have habs : (q.num : ℝ) = (q.num.natAbs : ℝ) := by
    have h1 : (q.num.natAbs : ℤ) = q.num := by rw [Int.natCast_natAbs, abs_of_pos hnum_pos]
    conv_lhs => rw [← h1]
    rw [Int.cast_natCast]
  rw [habs]

theorem one_div_den_le_rat {q : ℚ} (hq : 0 < q) : (1 : ℝ) / (q.den : ℝ) ≤ (q : ℝ) := by
  rw [rat_cast_eq_natAbs_div hq]
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
  have h1 : (1 : ℝ) ≤ (q.num.natAbs : ℝ) := by exact_mod_cast (show 1 ≤ q.num.natAbs by omega)
  exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)

theorem nativeValidCut_to_validCutProp {n m eden : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (w : Fin n → ℕ) (cV : Fin n → Option ℕ) (cE : G.edgeSet → Option ℕ)
    (κ : Option ℚ) (δ : ℚ) (hV : NativeValidCut G w cV cE κ δ) :
    ValidCutProp G w (scaledCV δ.den cV) (scaledCE δ.den cE) (kappaToNatPair κ)
      (nativeU eden G w cV cE κ δ) 1 := by
  classical
  obtain ⟨hVu, hEu, hn2, hw, hcV, hcE, harc, hkap, hδ0, _⟩ := hV
  set U := nativeU eden G w cV cE κ δ
  have hS1 : 1 ≤ δ.den := δ.den_pos
  have hSU : δ.den ≤ U := by dsimp only [U, nativeU]; omega
  have hU1 : 1 ≤ U := le_trans hS1 hSU
  have hU_sq : U ≤ U ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right U hU1
  have hwU : ∀ v, w v ≤ U := fun v => by
    have h1 : w v ≤ (List.ofFn w).foldr max 0 := foldr_max_ge_mem (List.mem_ofFn.mpr ⟨v, rfl⟩)
    dsimp only [U, nativeU]; omega
  have hcvU : ∀ v k, cV v = some k → k ≤ U := fun v k hcv => by
    have h1 : k ≤ (List.ofFn fun u : Fin n => (cV u).getD 0).foldr max 0 :=
      foldr_max_ge_mem (List.mem_ofFn.mpr ⟨v, by simp [hcv]⟩)
    dsimp only [U, nativeU]; omega
  have hceU : ∀ e k, cE e = some k → k ≤ U := fun e k hce => by
    have h1 : k ≤ ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun u => (cE u).getD 0).foldr max 0 :=
      foldr_max_ge_mem (List.mem_map.mpr ⟨e, (Finset.mem_sort _).mpr (by simp), by simp [hce]⟩)
    dsimp only [U, nativeU]; omega
  refine ⟨hVu, hEu, hn2, hU1, le_rfl, hU1,
    fun v => ⟨hw v, (hwU v).trans hU_sq⟩, ?_, ?_, ?_, ?_⟩
  · intro v k' hk'
    unfold scaledCV at hk'
    cases hcv : cV v with
    | none => simp [hcv] at hk'
    | some k =>
      simp [hcv] at hk'; subst hk'
      exact ⟨Nat.mul_pos (hcV v k hcv) hS1, by rw [sq]; exact Nat.mul_le_mul (hcvU v k hcv) hSU⟩
  · intro e k' hk'
    unfold scaledCE at hk'
    cases hce : cE e with
    | none => simp [hce] at hk'
    | some k =>
      simp [hce] at hk'; subst hk'
      exact ⟨Nat.mul_pos (hcE e k hce) hS1, by rw [sq]; exact Nat.mul_le_mul (hceU e k hce) hSU⟩
  · intro e
    rcases harc e with h1 | h2
    · left; unfold scaledCE; simp [h1]
    · right; unfold scaledCV; simp [h2]
  · intro a b hab
    unfold kappaToNatPair at hab
    cases hκ : κ with
    | none => simp [hκ] at hab
    | some q =>
      simp [hκ] at hab; rcases hab with ⟨rfl, rfl⟩
      obtain ⟨hq1, hfeas⟩ := hkap q hκ
      obtain ⟨_, hna1, hge⟩ := (rat_ge_one_iff q).mp hq1
      have hqpos : 0 < q := lt_of_lt_of_le (by norm_num) hq1
      have hqdU : q.den ≤ U := by dsimp only [U, nativeU]; simp [optRatDen, hκ]
      have hqnU : q.num.natAbs ≤ U := by dsimp only [U, nativeU]; simp [optRatNum, hκ]
      refine ⟨q.den_pos, hqdU, hge, hqnU.trans hU_sq, fun v => ?_⟩
      have hqR := rat_cast_eq_natAbs_div hqpos
      have hna_pos : (0 : ℝ) < (q.num.natAbs : ℝ) := by exact_mod_cast hna1
      have hqd_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.den_pos
      have hrhs : (q : ℝ) / (1 + (q : ℝ)) = 1 / (1 + (q.den : ℝ) / (q.num.natAbs : ℝ)) := by
        rw [hqR]; field_simp [ne_of_gt hna_pos, ne_of_gt hqd_pos]; ring
      rw [← hrhs]; exact hfeas v

theorem nativeEps_bounds {U : ℕ} {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hU : 2 * ε.den ≤ U) :
    1 ≤ nativeEps U ε ∧ nativeEps U ε ≤ U ∧
    (nativeEps U ε : ℝ) / (U : ℝ) ≤ (ε : ℝ) ∧
    (ε : ℝ) / 2 ≤ (nativeEps U ε : ℝ) / (U : ℝ) ∧
    U / nativeEps U ε + 1 ≤ 2 * (⌊ε⁻¹⌋₊ + 1) := by
  obtain ⟨_, hna1, hnale⟩ := (rat_unit_iff ε).mp ⟨hε0, hε1⟩
  have hd_pos : 0 < ε.den := ε.den_pos
  have hU_pos : 0 < U := by omega
  set e := nativeEps U ε
  have he_ge2 : 2 ≤ e := by
    dsimp only [e, nativeEps]
    have hmul : 2 * ε.den ≤ ε.num.natAbs * U := by
      calc 2 * ε.den ≤ U := hU
        _ = 1 * U := (Nat.one_mul U).symm
        _ ≤ ε.num.natAbs * U := Nat.mul_le_mul_right U hna1
    exact (Nat.le_div_iff_mul_le hd_pos).mpr hmul
  have he_le : e ≤ U := by
    dsimp only [e, nativeEps]
    exact (Nat.div_le_iff_le_mul_add_pred hd_pos).mpr (by
      have := Nat.mul_le_mul_right U hnale
      have : U * ε.den = ε.den * U := mul_comm _ _
      omega)
  have hdiv_le : e * ε.den ≤ ε.num.natAbs * U := Nat.div_mul_le_self _ _
  have hdiv_gt : ε.num.natAbs * U < (e + 1) * ε.den := by
    have hmod := Nat.div_add_mod (ε.num.natAbs * U) ε.den
    have hlt := Nat.mod_lt (ε.num.natAbs * U) hd_pos
    have hcomm : ε.den * e = e * ε.den := mul_comm _ _
    have hsucc : (e + 1) * ε.den = e * ε.den + ε.den := by ring
    change ε.den * e + ε.num.natAbs * U % ε.den = ε.num.natAbs * U at hmod
    omega
  have hU_posR : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU_pos
  have hd_posR : (0 : ℝ) < (ε.den : ℝ) := by exact_mod_cast hd_pos
  have hεR : (ε : ℝ) = (ε.num.natAbs : ℝ) / (ε.den : ℝ) := rat_cast_eq_natAbs_div hε0
  have hle_eps : (e : ℝ) / (U : ℝ) ≤ (ε : ℝ) := by
    rw [hεR, div_le_div_iff₀ hU_posR hd_posR]
    exact_mod_cast hdiv_le
  have hge_half : (ε : ℝ) / 2 ≤ (e : ℝ) / (U : ℝ) := by
    rw [hεR, div_div, div_le_div_iff₀ (by positivity) hU_posR]
    have h2e : e + 1 ≤ 2 * e := by omega
    have hlt2 : ε.num.natAbs * U < 2 * e * ε.den := lt_of_lt_of_le hdiv_gt (Nat.mul_le_mul_right ε.den h2e)
    have hltR : (ε.num.natAbs : ℝ) * (U : ℝ) ≤ (e : ℝ) * ((ε.den : ℝ) * 2) := by
      have : ε.num.natAbs * U ≤ e * (ε.den * 2) := by linarith
      exact_mod_cast this
    exact hltR
  have hquot : U / e + 1 ≤ 2 * (⌊ε⁻¹⌋₊ + 1) := by
    set q := ⌊ε⁻¹⌋₊
    have hq_gt : ε⁻¹ < ((q + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.lt_floor_add_one ε⁻¹
    have hε_eq : ε = (ε.num.natAbs : ℚ) / (ε.den : ℚ) := by
      have hnum_pos : 0 < ε.num := Rat.num_pos.mpr hε0
      have h1 : (ε.num.natAbs : ℤ) = ε.num := by rw [Int.natCast_natAbs, abs_of_pos hnum_pos]
      have habs : (ε.num : ℚ) = (ε.num.natAbs : ℚ) := by
        conv_lhs => rw [← h1]
        rw [Int.cast_natCast]
      rw [← habs]; exact (Rat.num_div_den ε).symm
    have hεinv : ε⁻¹ = (ε.den : ℚ) / (ε.num.natAbs : ℚ) := by
      conv_lhs => rw [hε_eq]
      exact inv_div _ _
    rw [hεinv] at hq_gt
    have hna_posQ : (0 : ℚ) < (ε.num.natAbs : ℚ) := by exact_mod_cast hna1
    have hd_lt : ε.den < (q + 1) * ε.num.natAbs := by
      have : (ε.den : ℚ) < ((q + 1 : ℕ) : ℚ) * (ε.num.natAbs : ℚ) := (div_lt_iff₀ hna_posQ).mp hq_gt
      exact_mod_cast this
    have h2e : e + 1 ≤ 2 * e := by omega
    have hmul_lt : ε.num.natAbs * U < ε.num.natAbs * (2 * (q + 1) * e) := by
      calc ε.num.natAbs * U < (e + 1) * ε.den := hdiv_gt
        _ ≤ (2 * e) * ε.den := Nat.mul_le_mul_right ε.den h2e
        _ < (2 * e) * ((q + 1) * ε.num.natAbs) := Nat.mul_lt_mul_of_pos_left hd_lt (by omega)
        _ = ε.num.natAbs * (2 * (q + 1) * e) := by ring
    have hU_lt : U < (2 * (q + 1)) * e := by
      have := Nat.lt_of_mul_lt_mul_left hmul_lt
      linarith
    have hdiv_lt : U / e < 2 * (q + 1) := (Nat.div_lt_iff_lt_mul (by omega)).mpr hU_lt
    omega
  exact ⟨by omega, he_le, hle_eps, hge_half, hquot⟩

noncomputable def nativeCutInputOf (x : NativeCutInput) : DirectedCutInput :=
  open Classical in
  if h : isValidNativeCut x = true then
    have hv : NativeValidCut x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
        x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 := by simpa [isValidNativeCut] using h
    have hvp := nativeValidCut_to_validCutProp (eden := 1) _ _ _ _ _ _ hv
    ⟨mkCutData x.2.2.1 hvp.2.1 x.2.2.2.1 (scaledCV x.2.2.2.2.2.2.2.den x.2.2.2.2.1)
      (scaledCE x.2.2.2.2.2.2.2.den x.2.2.2.2.2.1) (kappaToNatPair x.2.2.2.2.2.2.1)
      (nativeU 1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2) 1,
      mkCutData_valid _ _ _ _ _ _ _ hvp⟩
  else ⟨DirectedCutData.emptyData, DirectedCutData.emptyData_valid⟩

noncomputable def nativeOptInputOf (x : NativeOptInput) : SpectralSolveInput :=
  open Classical in
  if h : isValidNativeOpt x = true then
    have hv : NativeValidOpt x := by simpa [isValidNativeOpt] using h
    let c := x.1
    let ε := x.2
    let U := nativeU ε.den c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2
    have hvp := nativeValidCut_to_validCutProp (eden := ε.den) _ _ _ _ _ _ hv.1
    have hU2 : 2 * ε.den ≤ U := by dsimp only [U, nativeU]; omega
    have he := nativeEps_bounds hv.2.1 hv.2.2 hU2
    let d := mkCutData c.2.2.1 hvp.2.1 c.2.2.2.1 (scaledCV c.2.2.2.2.2.2.2.den c.2.2.2.2.1)
      (scaledCE c.2.2.2.2.2.2.2.den c.2.2.2.2.2.1) (kappaToNatPair c.2.2.2.2.2.2.1) U 1
    ⟨d.toSpectralData (nativeEps U ε), (mkCutData_valid _ _ _ _ _ _ _ hvp).toSpectralData_valid he.1 he.2.1⟩
  else ⟨DirectedSpectralData.emptyData, DirectedSpectralData.emptyData_valid⟩

noncomputable def nativeCutMetaOf (x : NativeCutInput) : List ℕ :=
  if isValidNativeCut x then [1, x.1] else [0, 0]

noncomputable def nativeOptMetaOf (x : NativeOptInput) : List ℕ :=
  if isValidNativeOpt x then
    let c := x.1
    let U := nativeU x.2.den c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2;
    [1, c.1, c.2.2.2.2.2.2.2.den, U]
  else [0, 0]

noncomputable def nativeCutInnerInOf (x : NativeCutInput) : List ℕ :=
  Code.encode (Value := ℕ) (nativeCutInputOf x).1.sections

noncomputable def nativeOptInnerInOf (x : NativeOptInput) : List ℕ :=
  Code.encode (Value := ℕ) (nativeOptInputOf x).1.sections

noncomputable def nativeCutBitsOf (bits : Budget) (x : NativeCutInput) : ℕ :=
  if isValidNativeCut x then bits.eval (nativeCutInputOf x) else 0

noncomputable def nativeOptBitsOf (bits : Budget) (x : NativeOptInput) : ℕ :=
  if isValidNativeOpt x then bits.eval (nativeOptInputOf x) else 0

theorem code_option_rat (κ : Option ℚ) :
    Code.encode (Value := ℕ) κ =
      match κ with
      | none => [0]
      | some q => [1, if q.num < 0 then 1 else 0, q.num.natAbs, q.den] := by
  cases κ with
  | none => simp [code_option_eq]
  | some q => simp [code_option_eq, code_rat]

private theorem flatMap_eq_flatten_map {α β : Type*} (f : α → List β) (l : List α) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

theorem edgeSet_sort_length {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m)) :
    (Set.finite_univ.toFinset : Finset G.edgeSet).sort.length = G.edgeSet.toFinite.toFinset.card := by
  classical
  letI : Fintype G.edgeSet := Set.Finite.fintype (Set.toFinite _)
  rw [Finset.length_sort]
  have h1 : (Set.finite_univ.toFinset : Finset G.edgeSet) = Finset.univ := by ext; simp
  rw [h1, Finset.card_univ]
  have h2 := Fintype.card_coe G.edgeSet.toFinite.toFinset
  have h3 : Fintype.card G.edgeSet = Fintype.card G.edgeSet.toFinite.toFinset :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp)
  omega

theorem code_nativeCutInput (x : NativeCutInput) :
    let ⟨n, m, G, w, cV, cE, κ, δ⟩ := x
    let vList := G.vertexSet.toFinite.toFinset.sort.map Fin.val
    let eList := G.edgeSet.toFinite.toFinset.sort.map Fin.val
    let eCard := G.edgeSet.toFinite.toFinset.card
    let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      let p := G.endpoints e; [p.1.val, p.2.val]).flatten
    let cVFlat := ((List.ofFn cV).map fun o => match o with | none => [0] | some k => [1, k]).flatten
    let cEFlat := (((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cE).map
      fun o => match o with | none => [0] | some k => [1, k]).flatten
    Code.encode (Value := ℕ) x =
      [n, m] ++ (vList.length :: vList) ++ (eList.length :: eList) ++ (eCard :: epFlat) ++
      (n :: List.ofFn w) ++ (n :: cVFlat) ++ (eCard :: cEFlat) ++
      (match κ with | none => [0] | some q => [1, if q.num < 0 then 1 else 0, q.num.natAbs, q.den]) ++
      [if δ.num < 0 then 1 else 0, δ.num.natAbs, δ.den] := by
  rcases x with ⟨n, m, G, w, cV, cE, κ, δ⟩
  change [n] ++ ([m] ++ (Code.encode (Value := ℕ) G ++
    (Code.encode (Value := ℕ) w ++ (Code.encode (Value := ℕ) cV ++
      (Code.encode (Value := ℕ) cE ++ (Code.encode (Value := ℕ) κ ++ Code.encode (Value := ℕ) δ)))))) = _
  have hcardV : G.vertexSet.toFinite.toFinset.card =
      (G.vertexSet.toFinite.toFinset.sort.map Fin.val).length := by simp [Finset.length_sort]
  have hcardE : G.edgeSet.toFinite.toFinset.card =
      (G.edgeSet.toFinite.toFinset.sort.map Fin.val).length := by simp [Finset.length_sort]
  have hcardSub := edgeSet_sort_length G
  have hG : Code.encode (Value := ℕ) G =
      ((G.vertexSet.toFinite.toFinset.sort.map Fin.val).length ::
        G.vertexSet.toFinite.toFinset.sort.map Fin.val) ++
      ((G.edgeSet.toFinite.toFinset.sort.map Fin.val).length ::
        G.edgeSet.toFinite.toFinset.sort.map Fin.val) ++
      (G.edgeSet.toFinite.toFinset.card ::
        ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
          let p := G.endpoints e; [p.1.val, p.2.val]).flatten) := by
    rw [code_multiDigraph_eq, code_set_fin, code_set_fin, hcardV, hcardE]
    have hep : Code.encode (Value := ℕ)
        (fun e : G.edgeSet => Prod.map Code.position Code.position (G.endpoints e)) =
        G.edgeSet.toFinite.toFinset.card ::
          ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
            let p := G.endpoints e; [p.1.val, p.2.val]).flatten := by
      change [((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map _).length] ++
        ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map _).flatMap _ = _
      rw [List.length_map, hcardSub, List.singleton_append, List.flatMap_map, flatMap_eq_flatten_map]
      congr 1; congr 1; apply List.map_congr_left; intro e _; simp [Code.encode, code_position_fin]
    rw [hep]; simp [List.append_assoc]
  rw [hG, code_fun_fin_nat, code_option_rat, code_rat]
  have hcV : Code.encode (Value := ℕ) cV =
      n :: ((List.ofFn cV).map fun o => match o with | none => [0] | some k => [1, k]).flatten := by
    rw [code_fun_fin, flatMap_eq_flatten_map]; congr 1; congr 1
    exact List.map_congr_left fun o _ => code_option_nat o
  have hcE : Code.encode (Value := ℕ) cE =
      G.edgeSet.toFinite.toFinset.card ::
        (((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cE).map
          fun o => match o with | none => [0] | some k => [1, k]).flatten := by
    change [(Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cE |>.length] ++
      ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cE).flatMap (Code.encode (Value := ℕ)) = _
    rw [List.length_map, hcardSub, flatMap_eq_flatten_map]
    simp only [List.singleton_append]; congr 1; congr 1
    exact List.map_congr_left fun o _ => code_option_nat o
  rw [hcV, hcE]; simp [List.append_assoc]

theorem code_nativeOptInput (x : NativeOptInput) :
    Code.encode (Value := ℕ) x =
      Code.encode (Value := ℕ) x.1 ++ [if x.2.num < 0 then 1 else 0, x.2.num.natAbs, x.2.den] := by
  rcases x with ⟨c, ε⟩
  change Code.encode (Value := ℕ) c ++ Code.encode (Value := ℕ) ε = _
  rw [code_rat]

theorem code_nativeCutInput_length_le (x : NativeCutInput) :
    (Code.encode (Value := ℕ) x).length ≤ 16 * (x.1 + x.2.1 + 1) := by
  rcases x with ⟨n, m, G, w, cV, cE, κ, δ⟩
  have hc := code_nativeCutInput ⟨n, m, G, w, cV, cE, κ, δ⟩
  dsimp only at hc; rw [hc]
  have hvC : G.vertexSet.toFinite.toFinset.card ≤ n :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have heC : G.edgeSet.toFinite.toFinset.card ≤ m :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  have heSort : (Set.finite_univ.toFinset : Finset G.edgeSet).sort.length =
      G.edgeSet.toFinite.toFinset.card := edgeSet_sort_length G
  have hepLen : (((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      let p := G.endpoints e; [p.1.val, p.2.val]).flatten).length =
      2 * G.edgeSet.toFinite.toFinset.card := by
    rw [List.length_flatten, List.map_map]
    have h2 : (List.length ∘ fun e : G.edgeSet => let p := G.endpoints e; [p.1.val, p.2.val]) = fun _ => 2 := by
      funext _; rfl
    rw [h2, List.map_const', List.sum_replicate, smul_eq_mul, heSort]; ring
  have hcVLen : (((List.ofFn cV).map fun o => match o with | none => [0] | some k => [1, k]).flatten).length ≤ 2 * n := by
    have h := optFlat_length (List.ofFn cV)
    rw [List.length_ofFn] at h; exact h
  have hcELen : ((((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cE).map
      fun o => match o with | none => [0] | some k => [1, k]).flatten).length ≤ 2 * m := by
    have h := optFlat_length ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cE)
    rw [List.length_map, heSort] at h
    exact h.trans (Nat.mul_le_mul_left 2 heC)
  have hκLen : (match κ with | none => [0] | some q => [1, if q.num < 0 then 1 else 0, q.num.natAbs, q.den]).length ≤ 4 := by
    cases κ <;> simp
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
    Finset.length_sort, List.length_ofFn, hepLen]
  omega

theorem code_nativeOptInput_length_le (x : NativeOptInput) :
    (Code.encode (Value := ℕ) x).length ≤ 16 * (x.1.1 + x.1.2.1 + 1) + 3 := by
  rw [code_nativeOptInput, List.length_append]
  have := code_nativeCutInput_length_le x.1
  simp only [List.length_cons, List.length_nil]; omega

theorem validNativeCut_inputMetric_le (x : NativeCutInput) (hval : isValidNativeCut x = true) :
    inputMetric x ≤ 20 * (x.1 + x.2.1 + nativeMCut x + 2) := by
  classical
  rcases x with ⟨n, m, G, w, cV, cE, κ, δ⟩
  have hvp : NativeValidCut G w cV cE κ δ := by simpa [isValidNativeCut] using hval
  obtain ⟨_, _, _, _, _, _, _, _, hδ0, hδ1⟩ := hvp
  obtain ⟨_, _, hδna⟩ := (rat_unit_iff δ).mp ⟨hδ0, hδ1⟩
  set M := nativeMCut ⟨n, m, G, w, cV, cE, κ, δ⟩
  have hlen : (Code.encode (Value := ℕ) (⟨n, m, G, w, cV, cE, κ, δ⟩ : NativeCutInput)).length ≤ 16 * (n + m + 1) :=
    code_nativeCutInput_length_le ⟨n, m, G, w, cV, cE, κ, δ⟩
  refine inputMetric_le_of_bounds _ (by change _ ≤ 20 * (n + m + M + 2); omega) ?_
  intro v hv
  change v ≤ 20 * (n + m + M + 2)
  have hc := code_nativeCutInput ⟨n, m, G, w, cV, cE, κ, δ⟩
  dsimp only at hc; rw [hc] at hv
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatten, List.mem_ofFn] at hv
  have hvC : G.vertexSet.toFinite.toFinset.card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have heC : G.edgeSet.toFinite.toFinset.card ≤ m := (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  have hwM : ∀ u, w u ≤ M := fun u => by
    have h1 : w u ≤ sSup (Set.range w) := le_csSup (Set.toFinite _).bddAbove ⟨u, rfl⟩
    dsimp only [M, nativeMCut]; omega
  have hcvM : ∀ u, (cV u).getD 0 ≤ M := fun u => by
    have h1 : (cV u).getD 0 ≤ sSup (Set.range fun z => (cV z).getD 0) :=
      le_csSup (Set.toFinite _).bddAbove ⟨u, rfl⟩
    dsimp only [M, nativeMCut]; omega
  have hceM : ∀ e, (cE e).getD 0 ≤ M := fun e => by
    have h1 : (cE e).getD 0 ≤ sSup (Set.range fun z => (cE z).getD 0) :=
      le_csSup (Set.toFinite _).bddAbove ⟨e, rfl⟩
    dsimp only [M, nativeMCut]; omega
  have hδM : δ.den ≤ M := by dsimp only [M, nativeMCut]; omega
  rcases hv with (((((((((rfl | rfl) | (rfl | ⟨u, _, rfl⟩)) | (rfl | ⟨e, _, rfl⟩)) |
      (rfl | ⟨l, ⟨e, _, rfl⟩, hl⟩)) | (rfl | ⟨u, rfl⟩)) | (rfl | ⟨l, ⟨o, ⟨u, rfl⟩, rfl⟩, hl⟩)) |
      (rfl | ⟨l, ⟨o, ⟨e, _, rfl⟩, rfl⟩, hl⟩)) | hκv) | hδv)
  · omega
  · omega
  · simp only [List.length_map, Finset.length_sort]; omega
  · have := u.isLt; omega
  · simp only [List.length_map, Finset.length_sort]; omega
  · have := e.isLt; omega
  · omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · have := (G.endpoints e).1.isLt; omega
    · have := (G.endpoints e).2.isLt; omega
  · omega
  · have := hwM u; omega
  · omega
  · cases hcv : cV u with
    | none => simp [hcv] at hl; omega
    | some k =>
      simp [hcv] at hl
      rcases hl with rfl | rfl
      · omega
      · have := hcvM u; simp [hcv] at this; omega
  · omega
  · cases hce : cE e with
    | none => simp [hce] at hl; omega
    | some k =>
      simp [hce] at hl
      rcases hl with rfl | rfl
      · omega
      · have := hceM e; simp [hce] at this; omega
  · cases hκ : κ with
    | none => simp [hκ] at hκv; omega
    | some q =>
      simp [hκ] at hκv
      have hqM : max q.num.natAbs q.den ≤ M := by dsimp only [M, nativeMCut]; simp [hκ]; omega
      rcases hκv with rfl | rfl | rfl | rfl
      · omega
      · split_ifs <;> omega
      · omega
      · omega
  · rcases hδv with rfl | rfl | rfl
    · split_ifs <;> omega
    · omega
    · omega

theorem validNativeOpt_inputMetric_le (x : NativeOptInput) (hval : isValidNativeOpt x = true) :
    inputMetric x ≤ 20 * (x.1.1 + x.1.2.1 + nativeMOpt x + 2) := by
  classical
  rcases x with ⟨c, ε⟩
  have hvo : NativeValidOpt (c, ε) := by simpa [isValidNativeOpt] using hval
  have hvc : isValidNativeCut c = true := by
    rcases c with ⟨_, _, _, _, _, _, _, _⟩; simpa [isValidNativeCut] using hvo.1
  obtain ⟨_, _, hεna⟩ := (rat_unit_iff ε).mp hvo.2
  have hcut := validNativeCut_inputMetric_le c hvc
  have hMC_le : nativeMCut c ≤ nativeMOpt (c, ε) := by
    rcases c with ⟨_, _, _, _, _, _, _, _⟩; dsimp only [nativeMCut, nativeMOpt]; omega
  have hεM : ε.den ≤ nativeMOpt (c, ε) := by
    rcases c with ⟨_, _, _, _, _, _, _, _⟩; dsimp only [nativeMOpt]; omega
  have hlen := code_nativeOptInput_length_le (c, ε)
  refine inputMetric_le_of_bounds (c, ε) (by change _ ≤ 20 * (c.1 + c.2.1 + nativeMOpt (c, ε) + 2); dsimp only at hlen; omega) ?_
  intro v hv
  change v ≤ 20 * (c.1 + c.2.1 + nativeMOpt (c, ε) + 2)
  rw [code_nativeOptInput, List.mem_append] at hv
  rcases hv with h1 | h2
  · have := le_inputMetric c h1; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl | rfl
    · split_ifs <;> omega
    · omega
    · omega

/-! ## 2. Small `AlgoIR` helpers: `maxSet`, `computeLog2`, `writeZeros` -/

/-- Set `aV := max aV bV`. -/
def maxSet (aV bV : Var) : Stmt :=
  .ifThenElse (.bin .less (.var aV) (.var bV)) (.setVar aV (.var bV)) .skip

theorem maxSet_wf (procs : List Proc) (aV bV : Var) : (maxSet aV bV).wfCalls procs := by
  simp [maxSet, Stmt.wfCalls]

theorem maxSet_exec {W a b : ℕ} {aV bV : Var} {st : State}
    (h1W : 1 < W) (ha : st.env aV = a) (hb : st.env bV = b) (haW : a < W) (hbW : b < W) :
    Exec [] W (maxSet aV bV) st ⟨st.env.set aV (max a b), st.heap, st.inStream, st.outStream⟩ 2 := by
  by_cases hlt : a < b
  · have hc : evalExpr W st.env (.bin .less (.var aV) (.var bV)) = some 1 := by
      simp [evalExpr, evalBinOp, ha, hb, haW, hbW, h1W, hlt]
    have hs : Exec [] W (.setVar aV (.var bV)) st
        ⟨st.env.set aV (max a b), st.heap, st.inStream, st.outStream⟩ 1 := by
      have h := Exec.setVar (procs := []) (W := W) (x := aV) (e := .var bV) (v := b) st
        (by simp [evalExpr, hb, hbW])
      simpa [Nat.max_eq_right (le_of_lt hlt)] using h
    exact .ifTrue (v := 1) hc (by decide) hs
  · have hc : evalExpr W st.env (.bin .less (.var aV) (.var bV)) = some 0 := by
      simp [evalExpr, evalBinOp, ha, hb, haW, hbW, h1W, hlt]
    have hset : st.env.set aV (max a b) = st.env := by
      funext z; by_cases hz : z = aV
      · subst hz; simp [ha, Nat.max_eq_left (Nat.le_of_not_lt hlt)]
      · simp [Env.set_ne _ _ hz]
    rw [hset]
    exact .ifFalse hc (.skip st)

/-- Compute `Nat.log 2 x` into `resV` using `curV`. -/
def computeLog2 (xV resV curV : Var) : Stmt :=
  .seq (.setVar resV (.lit 0))
    (.seq (.setVar curV (.var xV))
      (.whileLoop (.bin .less (.lit 1) (.var curV))
        (.seq (.setVar curV (.bin .div (.var curV) (.lit 2)))
          (.setVar resV (.bin .add (.var resV) (.lit 1))))))

theorem computeLog2_wf (procs : List Proc) (xV resV curV : Var) :
    (computeLog2 xV resV curV).wfCalls procs := by
  simp [computeLog2, Stmt.wfCalls]

theorem computeLog2_exec {W x : ℕ} {xV resV curV : Var} {st : State}
    (h1 : xV ≠ resV) (h2 : xV ≠ curV) (h3 : resV ≠ curV)
    (h2W : 2 < W) (hxW : x < W) (hxE : st.env xV = x) :
    ∃ env' steps,
      Exec [] W (computeLog2 xV resV curV) st ⟨env', st.heap, st.inStream, st.outStream⟩ steps ∧
      steps = 3 * Nat.log 2 x + 3 ∧
      env' resV = Nat.log 2 x ∧
      (∀ z, z ≠ resV → z ≠ curV → env' z = st.env z) := by
  have h1W : 1 < W := by omega
  let e1 := st.env.set resV 0
  let e2 := e1.set curV x
  have s1 : Exec [] W (.setVar resV (.lit 0)) st ⟨e1, st.heap, st.inStream, st.outStream⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  have s2 : Exec [] W (.setVar curV (.var xV)) ⟨e1, st.heap, st.inStream, st.outStream⟩
      ⟨e2, st.heap, st.inStream, st.outStream⟩ 1 :=
    .setVar _ (by simp [evalExpr, e1, Env.set_ne _ _ h1, hxE, hxW])
  have hloop : ∀ (c r : ℕ) (ev : Env),
      c < W → r + Nat.log 2 c < W → ev curV = c → ev resV = r →
      ∃ ev' steps,
        Exec [] W (.whileLoop (.bin .less (.lit 1) (.var curV))
          (.seq (.setVar curV (.bin .div (.var curV) (.lit 2)))
            (.setVar resV (.bin .add (.var resV) (.lit 1)))))
          ⟨ev, st.heap, st.inStream, st.outStream⟩ ⟨ev', st.heap, st.inStream, st.outStream⟩ steps ∧
        steps = 3 * Nat.log 2 c + 1 ∧ ev' resV = r + Nat.log 2 c ∧
        (∀ z, z ≠ resV → z ≠ curV → ev' z = ev z) := by
    intro c
    induction c using Nat.strong_induction_on with
    | h c ih =>
      intro r ev hcW hrW hce hre
      by_cases h1c : 1 < c
      · have hc2 : c / 2 < c := Nat.div_lt_self (by omega) (by decide)
        have hlog : Nat.log 2 c = Nat.log 2 (c / 2) + 1 := Nat.log_of_one_lt_of_le (by decide) (by omega)
        have hcond : evalExpr W ev (.bin .less (.lit 1) (.var curV)) = some 1 := by
          simp [evalExpr, evalBinOp, hce, hcW, h1W, h1c]
        let ev1 := ev.set curV (c / 2)
        let ev2 := ev1.set resV (r + 1)
        have t1 : Exec [] W (.setVar curV (.bin .div (.var curV) (.lit 2)))
            ⟨ev, st.heap, st.inStream, st.outStream⟩ ⟨ev1, st.heap, st.inStream, st.outStream⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, hce, hcW, h2W, show c / 2 < W by omega])
        have t2 : Exec [] W (.setVar resV (.bin .add (.var resV) (.lit 1)))
            ⟨ev1, st.heap, st.inStream, st.outStream⟩ ⟨ev2, st.heap, st.inStream, st.outStream⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, ev1, Env.set_ne _ _ h3, hre,
            show r < W by omega, h1W, show r + 1 < W by omega])
        obtain ⟨ev', k', hrec, hk', hres', hpres'⟩ := ih (c / 2) hc2 (r + 1) ev2
          (by omega) (by omega) (by simp [ev2, ev1, Env.set_ne _ _ h3.symm]) (by simp [ev2])
        refine ⟨ev', _, .whileTrue (v := 1) hcond (by decide) (.seq t1 t2) hrec,
          by omega, by omega, fun z hz1 hz2 => ?_⟩
        rw [hpres' z hz1 hz2]; simp [ev2, ev1, Env.set_ne _ _ hz1, Env.set_ne _ _ hz2]
      · have hlog0 : Nat.log 2 c = 0 := by
          have : c = 0 ∨ c = 1 := by omega
          rcases this with rfl | rfl <;> simp
        refine ⟨ev, 1, .whileFalse (by simp [evalExpr, evalBinOp, hce, hcW, h1W, h1c]),
          by simp [hlog0], by simp [hre, hlog0], fun _ _ _ => rfl⟩
  have hlog_le : Nat.log 2 x ≤ x := Nat.log_le_self 2 x
  obtain ⟨env', kL, hL, hkL, hres, hpres⟩ := hloop x 0 e2 hxW (by omega)
    (by simp [e2]) (by simp [e2, e1, Env.set_ne _ _ h3])
  refine ⟨env', _, .seq s1 (.seq s2 hL), by omega, by simpa using hres, fun z hz1 hz2 => ?_⟩
  rw [hpres z hz1 hz2]; simp [e2, e1, Env.set_ne _ _ hz2, Env.set_ne _ _ hz1]

/-- Write `cntV` zeros to `outStream`. -/
def writeZeros (cntV idxV : Var) : Stmt :=
  .seq (.setVar idxV (.lit 0))
    (.whileLoop (.bin .less (.var idxV) (.var cntV))
      (.seq (.writeOut (.lit 0))
        (.setVar idxV (.bin .add (.var idxV) (.lit 1)))))

theorem writeZeros_wf (procs : List Proc) (cntV idxV : Var) : (writeZeros cntV idxV).wfCalls procs := by
  simp [writeZeros, Stmt.wfCalls]

theorem writeZeros_exec {W c : ℕ} {cntV idxV : Var} {st : State}
    (hne : cntV ≠ idxV) (hW : c + 1 < W) (hc : st.env cntV = c) :
    ∃ env' steps,
      Exec [] W (writeZeros cntV idxV) st
        ⟨env', st.heap, st.inStream, st.outStream ++ List.replicate c 0⟩ steps ∧
      steps = 3 * c + 2 ∧
      (∀ z, z ≠ idxV → env' z = st.env z) := by
  have h1W : 1 < W := by omega
  have s0 : Exec [] W (.setVar idxV (.lit 0)) st
      ⟨st.env.set idxV 0, st.heap, st.inStream, st.outStream⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  have hloop : ∀ (i : ℕ) (ev : Env) (out : List ℕ),
      i ≤ c → ev cntV = c → ev idxV = i →
      ∃ ev' steps,
        Exec [] W (.whileLoop (.bin .less (.var idxV) (.var cntV))
          (.seq (.writeOut (.lit 0))
            (.setVar idxV (.bin .add (.var idxV) (.lit 1)))))
          ⟨ev, st.heap, st.inStream, out⟩
          ⟨ev', st.heap, st.inStream, out ++ List.replicate (c - i) 0⟩ steps ∧
        steps = 3 * (c - i) + 1 ∧ (∀ z, z ≠ idxV → ev' z = ev z) := by
    intro i
    induction hrem : c - i generalizing i with
    | zero =>
      intro ev out hi hce hie
      have hi' : i = c := by omega
      simp only [List.replicate_zero, List.append_nil]
      exact ⟨ev, 1, .whileFalse (by simp [evalExpr, evalBinOp, hce, hie, hi', show c < W by omega, h1W]),
        by omega, fun _ _ => rfl⟩
    | succ d ih =>
      intro ev out hi hce hie
      have hi_lt : i < c := by omega
      have hcond : evalExpr W ev (.bin .less (.var idxV) (.var cntV)) = some 1 := by
        simp [evalExpr, evalBinOp, hce, hie, show i < W by omega, show c < W by omega, h1W, hi_lt]
      have hw : Exec [] W (.writeOut (.lit 0)) ⟨ev, st.heap, st.inStream, out⟩
          ⟨ev, st.heap, st.inStream, out ++ [0]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, show 0 < W by omega])
      let ev1 := ev.set idxV (i + 1)
      have hi1 : Exec [] W (.setVar idxV (.bin .add (.var idxV) (.lit 1)))
          ⟨ev, st.heap, st.inStream, out ++ [0]⟩ ⟨ev1, st.heap, st.inStream, out ++ [0]⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, hie, show i < W by omega, h1W, show i + 1 < W by omega])
      obtain ⟨ev', k', hrec, hk', hpres'⟩ := ih (i + 1) (by omega) ev1 (out ++ [0]) (by omega)
        (by simp [ev1, Env.set_ne _ _ hne, hce]) (by simp [ev1])
      have hout : out ++ [0] ++ List.replicate d 0 = out ++ List.replicate (d + 1) 0 := by
        rw [List.replicate_succ]; simp [List.append_assoc]
      rw [hout] at hrec
      refine ⟨ev', _, .whileTrue (v := 1) hcond (by decide) (.seq hw hi1) hrec,
        by omega, fun z hz => by rw [hpres' z hz]; simp [ev1, Env.set_ne _ _ hz]⟩
  obtain ⟨env', kL, hL, hkL, hpres⟩ := hloop 0 (st.env.set idxV 0) st.outStream (Nat.zero_le _)
    (by simp [Env.set_ne _ _ hne, hc]) (by simp)
  simp only [Nat.sub_zero] at hL hkL
  refine ⟨env', _, .seq s0 hL, by omega, fun z hz => by rw [hpres z hz]; simp [Env.set_ne _ _ hz]⟩

/-! ## 3. Variable layout & `parseNativeCutStmt` -/

private abbrev nN       : Var := 0
private abbrev nM       : Var := 1
private abbrev nVCnt    : Var := 2
private abbrev nECnt    : Var := 3
private abbrev nECard1  : Var := 4
private abbrev nECard2  : Var := 5
private abbrev nNPi     : Var := 6
private abbrev nNCV     : Var := 7
private abbrev nEpA     : Var := 8
private abbrev nPiA     : Var := 9
private abbrev nCVA     : Var := 10
private abbrev nCEA     : Var := 11
private abbrev nKN      : Var := 12
private abbrev nKD      : Var := 13
private abbrev nZeroOpt : Var := 14
private abbrev nDSign   : Var := 15
private abbrev nDNum    : Var := 16
private abbrev nDDen    : Var := 17
private abbrev nESign   : Var := 18
private abbrev nENum    : Var := 19
private abbrev nEDen    : Var := 20
private abbrev nU       : Var := 21
private abbrev nEps     : Var := 22
private abbrev nValid   : Var := 23
private abbrev nPiTot   : Var := 24
private abbrev nIdx     : Var := 25
private abbrev nPos     : Var := 26
private abbrev nTmp     : Var := 27
private abbrev nVal     : Var := 28
private abbrev nHead    : Var := 29
private abbrev nTail    : Var := 30
private abbrev nR       : Var := 31
private abbrev nLog     : Var := 32
private abbrev nPow     : Var := 33
private abbrev nBits    : Var := 34
private abbrev nSize    : Var := 35
private abbrev nQ       : Var := 36
private abbrev nLogU    : Var := 37
private abbrev nCnt     : Var := 38
private abbrev nCur     : Var := 39

/-- Parse `NativeCutInput` (`(n, m, G, w, cV, cE, κ, δ)`) into locals and 4 heap arrays (`0..3`). -/
def parseNativeCutStmt : Stmt :=
  .seq (.setVar nZeroOpt (.lit 0))
    (.seq (.readIn nN)
      (.seq (.readIn nM)
        (.seq (.readIn nVCnt)
          (.seq (skipN nVCnt nIdx nTmp)
            (.seq (.readIn nECnt)
              (.seq (skipN nECnt nIdx nTmp)
                (.seq (.readIn nECard1)
                  (.seq (.setVar nPos (.bin .add (.var nECard1) (.var nECard1)))
                    (.seq (readArray nEpA nPos nIdx nTmp)
                      (.seq (.readIn nNPi)
                        (.seq (readArray nPiA nNPi nIdx nTmp)
                          (.seq (.readIn nNCV)
                            (.seq (readOptArray nCVA nNCV nIdx nTmp nVal nZeroOpt)
                              (.seq (.readIn nECard2)
                                (.seq (readOptArray nCEA nECard2 nIdx nTmp nVal nZeroOpt)
                                  (.seq
                                    (.seq (.readIn nTmp)
                                      (.ifThenElse (.bin .eq (.var nTmp) (.lit 0))
                                        (.seq (.setVar nKN (.lit 0)) (.setVar nKD (.lit 1)))
                                        (.seq (.readIn nTmp)
                                          (.seq (.readIn nKN)
                                            (.seq (.readIn nKD)
                                              (.ifThenElse (.bin .or (.bin .ne (.var nTmp) (.lit 0))
                                                  (.bin .eq (.var nKN) (.lit 0)))
                                                (.setVar nZeroOpt (.lit 1)) .skip))))))
                                    (.seq (.readIn nDSign)
                                      (.seq (.readIn nDNum)
                                        (.readIn nDDen)))))))))))))))))))

theorem parseNativeCutStmt_wf : parseNativeCutStmt.wfCalls [] := by
  simp [parseNativeCutStmt, skipN_wf, readArray_wf, readOptArray_wf, Stmt.wfCalls]

set_option maxHeartbeats 1200000 in
open Classical in
theorem parseNativeCutStmt_exec {W : ℕ} (x : NativeCutInput) (rest : List ℕ)
    (hW : 2 * (Code.encode (Value := ℕ) x).length + 20 < W)
    (hvals : ∀ w ∈ Code.encode (Value := ℕ) x, w + 4 < W) :
    let ⟨n, m, G, w, cV, cE, κ, δ⟩ := x
    let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      let p := G.endpoints e; [p.1.val, p.2.val]).flatten
    let piList := List.ofFn w
    let cVList := List.ofFn fun v : Fin n => (cV v).getD 0
    let cEList := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (cE e).getD 0
    let zf : ℕ := if (∃ v, cV v = some 0) ∨ (∃ e, cE e = some 0) ∨ (∃ q, κ = some q ∧ q ≤ 0) then 1 else 0
    ∃ env' steps,
      Exec [] W parseNativeCutStmt
        ⟨Env.empty, [], Code.encode (Value := ℕ) x ++ rest, []⟩
        ⟨env', [epFlat.toArray, piList.toArray, cVList.toArray, cEList.toArray], rest, []⟩ steps ∧
      steps ≤ 12 * (Code.encode (Value := ℕ) x).length + 40 ∧
      env' nN = n ∧ env' nM = m ∧
      env' nVCnt = G.vertexSet.toFinite.toFinset.card ∧
      env' nECnt = G.edgeSet.toFinite.toFinset.card ∧
      env' nEpA = 0 ∧ env' nPiA = 1 ∧ env' nCVA = 2 ∧ env' nCEA = 3 ∧
      env' nKN = optRatNum κ ∧ env' nKD = optRatDen κ ∧ env' nZeroOpt = zf ∧
      env' nDSign = (if δ.num < 0 then 1 else 0) ∧ env' nDNum = δ.num.natAbs ∧ env' nDDen = δ.den := by
  rcases x with ⟨n, m, G, w, cV, cE, κ, δ⟩
  dsimp only
  have h1W : 1 < W := by omega
  let vList := G.vertexSet.toFinite.toFinset.sort.map Fin.val
  let eList := G.edgeSet.toFinite.toFinset.sort.map Fin.val
  let eCard := G.edgeSet.toFinite.toFinset.card
  let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
    let p := G.endpoints e; [p.1.val, p.2.val]).flatten
  let piList := List.ofFn w
  let cVOpts := List.ofFn cV
  let cEOpts := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cE
  let cVFlat := (cVOpts.map fun o => match o with | none => [0] | some k => [1, k]).flatten
  let cEFlat := (cEOpts.map fun o => match o with | none => [0] | some k => [1, k]).flatten
  let kEnc : List ℕ := optRatEnc κ
  let dEnc : List ℕ := [if δ.num < 0 then 1 else 0, δ.num.natAbs, δ.den]
  have hcode : Code.encode (Value := ℕ) (⟨n, m, G, w, cV, cE, κ, δ⟩ : NativeCutInput) =
      [n, m] ++ (vList.length :: vList) ++ (eList.length :: eList) ++ (eCard :: epFlat) ++
      (n :: piList) ++ (n :: cVFlat) ++ (eCard :: cEFlat) ++ kEnc ++ dEnc := by
    have h0 := code_nativeCutInput ⟨n, m, G, w, cV, cE, κ, δ⟩
    dsimp only at h0
    cases κ <;> exact h0
  have hmem : ∀ a ∈ [n, m] ++ (vList.length :: vList) ++ (eList.length :: eList) ++ (eCard :: epFlat) ++
      (n :: piList) ++ (n :: cVFlat) ++ (eCard :: cEFlat) ++ kEnc ++ dEnc, a + 4 < W :=
    fun a ha => hvals a (hcode ▸ ha)
  have hlen_full : (Code.encode (Value := ℕ) (⟨n, m, G, w, cV, cE, κ, δ⟩ : NativeCutInput)).length =
      2 + (vList.length + 1) + (eList.length + 1) + (epFlat.length + 1) +
      (piList.length + 1) + (cVFlat.length + 1) + (cEFlat.length + 1) + kEnc.length + dEnc.length := by
    rw [hcode]; simp only [List.length_append, List.length_cons, List.length_nil]
  have heSort : (Set.finite_univ.toFinset : Finset G.edgeSet).sort.length = eCard :=
    edgeSet_sort_length G
  have hepLen : epFlat.length = 2 * eCard := by
    dsimp only [epFlat]; rw [List.length_flatten, List.map_map]
    have h2 : (List.length ∘ fun e : G.edgeSet => let p := G.endpoints e; [p.1.val, p.2.val]) = fun _ => 2 := by
      funext _; rfl
    rw [h2, List.map_const', List.sum_replicate, smul_eq_mul, heSort]; ring
  have hvLen : vList.length = G.vertexSet.toFinite.toFinset.card := by simp [vList]
  have heLen : eList.length = eCard := by simp [eList, eCard]
  have hcVLen : cVOpts.length = n := by simp [cVOpts]
  have hcELen : cEOpts.length = eCard := by dsimp only [cEOpts]; rw [List.length_map, heSort]
  have hpiLen : piList.length = n := by simp [piList]
  let tD := dEnc ++ rest
  let tK := kEnc ++ tD
  let tCE := (eCard :: cEFlat) ++ tK
  let tCV := (n :: cVFlat) ++ tCE
  let tPi := (n :: piList) ++ tCV
  let tEp := (eCard :: epFlat) ++ tPi
  let tE := (eList.length :: eList) ++ tEp
  let tV := (vList.length :: vList) ++ tE
  have hin0 : Code.encode (Value := ℕ) (⟨n, m, G, w, cV, cE, κ, δ⟩ : NativeCutInput) ++ rest =
      n :: m :: tV := by
    rw [hcode]; simp [tV, tE, tEp, tPi, tCV, tCE, tK, tD, List.append_assoc]
  let e0 := Env.empty.set nZeroOpt 0
  let e1 := e0.set nN n
  let e2 := e1.set nM m
  let e3 := e2.set nVCnt vList.length
  have s0 : Exec [] W (.setVar nZeroOpt (.lit 0)) ⟨Env.empty, [], n :: m :: tV, []⟩ ⟨e0, [], n :: m :: tV, []⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  have s1 : Exec [] W (.readIn nN) ⟨e0, [], n :: m :: tV, []⟩ ⟨e1, [], m :: tV, []⟩ 1 :=
    .readIn _ rfl (by have := hmem n (by simp); omega)
  have s2 : Exec [] W (.readIn nM) ⟨e1, [], m :: tV, []⟩ ⟨e2, [], tV, []⟩ 1 :=
    .readIn _ rfl (by have := hmem m (by simp); omega)
  have s3 : Exec [] W (.readIn nVCnt) ⟨e2, [], tV, []⟩ ⟨e3, [], vList ++ tE, []⟩ 1 :=
    .readIn _ rfl (by have := hmem vList.length (by simp); omega)
  obtain ⟨e4, k4, s4, hk4, hp4⟩ := skipN_exec (procs := []) (W := W)
    (cntV := nVCnt) (idxV := nIdx) (tmpV := nTmp) (by decide) (by decide) (by decide)
    (xs := vList) (rest := tE) (st := ⟨e3, [], vList ++ tE, []⟩) h1W (by simp [e3]) (by omega) rfl
    (fun a ha => by have := hmem a (by simp [ha]); omega)
  let e5 := e4.set nECnt eList.length
  have s5 : Exec [] W (.readIn nECnt) ⟨e4, [], tE, []⟩ ⟨e5, [], eList ++ tEp, []⟩ 1 :=
    .readIn _ rfl (by have := hmem eList.length (by simp); omega)
  obtain ⟨e6, k6, s6, hk6, hp6⟩ := skipN_exec (procs := []) (W := W)
    (cntV := nECnt) (idxV := nIdx) (tmpV := nTmp) (by decide) (by decide) (by decide)
    (xs := eList) (rest := tEp) (st := ⟨e5, [], eList ++ tEp, []⟩) h1W (by simp [e5]) (by omega) rfl
    (fun a ha => by have := hmem a (by simp [ha]); omega)
  let e7 := e6.set nECard1 eCard
  let e8 := e7.set nPos (eCard + eCard)
  have s7 : Exec [] W (.readIn nECard1) ⟨e6, [], tEp, []⟩ ⟨e7, [], epFlat ++ tPi, []⟩ 1 :=
    .readIn _ rfl (by have := hmem eCard (by simp); omega)
  have s8 : Exec [] W (.setVar nPos (.bin .add (.var nECard1) (.var nECard1)))
      ⟨e7, [], epFlat ++ tPi, []⟩ ⟨e8, [], epFlat ++ tPi, []⟩ 1 :=
    .setVar _ (by simp [evalExpr, evalBinOp, e7, show eCard < W by omega, show eCard + eCard < W by omega])
  obtain ⟨e9, k9, s9, hk9, hEp9, hp9⟩ := readArray_exec (procs := []) (W := W)
    (arrV := nEpA) (lenV := nPos) (idxV := nIdx) (tmpV := nTmp)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (xs := epFlat) (rest := tPi) (st := ⟨e8, [], epFlat ++ tPi, []⟩) h1W
    (by simp [e8, hepLen]; omega) (by omega) (by change 0 < W; omega) rfl
    (fun a ha => by have := hmem a (by simp [ha]); omega)
  let e10 := e9.set nNPi n
  have s10 : Exec [] W (.readIn nNPi) ⟨e9, [epFlat.toArray], tPi, []⟩ ⟨e10, [epFlat.toArray], piList ++ tCV, []⟩ 1 :=
    .readIn _ rfl (by have := hmem n (by simp); omega)
  obtain ⟨e11, k11, s11, hk11, hPi11, hp11⟩ := readArray_exec (procs := []) (W := W)
    (arrV := nPiA) (lenV := nNPi) (idxV := nIdx) (tmpV := nTmp)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (xs := piList) (rest := tCV) (st := ⟨e10, [epFlat.toArray], piList ++ tCV, []⟩) h1W
    (by simp [e10, hpiLen]) (by omega) (by change 1 < W; omega) rfl
    (fun a ha => by have := hmem a (by simp [ha]); omega)
  let e12 := e11.set nNCV n
  have s12 : Exec [] W (.readIn nNCV) ⟨e11, [epFlat.toArray, piList.toArray], tCV, []⟩
      ⟨e12, [epFlat.toArray, piList.toArray], cVFlat ++ tCE, []⟩ 1 :=
    .readIn _ rfl (by have := hmem n (by simp); omega)
  have he12_zf : e12 nZeroOpt = 0 := by
    simp only [e12, Env.set_ne _ _ (by decide : nZeroOpt ≠ nNCV)]
    rw [hp11 _ (by decide) (by decide) (by decide)]; dsimp only
    simp only [e10, Env.set_ne _ _ (by decide : nZeroOpt ≠ nNPi)]
    rw [hp9 _ (by decide) (by decide) (by decide)]; dsimp only
    simp only [e8, e7, Env.set_ne _ _ (by decide : nZeroOpt ≠ nPos), Env.set_ne _ _ (by decide : nZeroOpt ≠ nECard1)]
    rw [hp6 _ (by decide) (by decide)]; dsimp only
    simp only [e5, Env.set_ne _ _ (by decide : nZeroOpt ≠ nECnt)]
    rw [hp4 _ (by decide) (by decide)]
    simp [e3, e2, e1, e0]
  obtain ⟨e13, k13, s13, hk13, hCV13, hzf13, hp13⟩ := readOptArray_exec (W := W)
    (arrV := nCVA) (lenV := nNCV) (idxV := nIdx) (tagV := nTmp) (valV := nVal) (zflagV := nZeroOpt)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (opts := cVOpts) (rest := tCE) (st := ⟨e12, [epFlat.toArray, piList.toArray], cVFlat ++ tCE, []⟩)
    (zf0 := 0) h1W (by simp [e12, hcVLen]) he12_zf (Or.inl rfl) (by change 2 < W; omega)
    (by omega) rfl (fun o ho k hk => by
      have hm : k ∈ cVFlat := by
        dsimp only [cVFlat]; rw [List.mem_flatten]
        exact ⟨[1, k], List.mem_map.mpr ⟨o, ho, by simp [hk]⟩, by simp⟩
      have := hmem k (by simp [hm]); omega)
  have hcVArr : (cVOpts.map fun o => o.getD 0) = List.ofFn fun v : Fin n => (cV v).getD 0 := by
    simp [cVOpts, List.map_ofFn, Function.comp_def]
  rw [hcVArr] at s13
  let zf1 := if (0 : ℕ) = 1 ∨ some 0 ∈ cVOpts then 1 else 0
  have hzf1_01 : zf1 = 0 ∨ zf1 = 1 := by dsimp only [zf1]; split_ifs <;> simp
  let e14 := e13.set nECard2 eCard
  have s14 : Exec [] W (.readIn nECard2)
      ⟨e13, [epFlat.toArray, piList.toArray, (List.ofFn fun v : Fin n => (cV v).getD 0).toArray], tCE, []⟩
      ⟨e14, [epFlat.toArray, piList.toArray, (List.ofFn fun v : Fin n => (cV v).getD 0).toArray], cEFlat ++ tK, []⟩ 1 :=
    .readIn _ rfl (by have := hmem eCard (by simp); omega)
  obtain ⟨e15, k15, s15, hk15, hCE15, hzf15, hp15⟩ := readOptArray_exec (W := W)
    (arrV := nCEA) (lenV := nECard2) (idxV := nIdx) (tagV := nTmp) (valV := nVal) (zflagV := nZeroOpt)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (opts := cEOpts) (rest := tK)
    (st := ⟨e14, [epFlat.toArray, piList.toArray, (List.ofFn fun v : Fin n => (cV v).getD 0).toArray], cEFlat ++ tK, []⟩)
    (zf0 := zf1) h1W (by simp [e14, hcELen]) (by simp [e14, hzf13, zf1]) hzf1_01
    (by change 3 < W; omega) (by omega) rfl (fun o ho k hk => by
      have hm : k ∈ cEFlat := by
        dsimp only [cEFlat]; rw [List.mem_flatten]
        exact ⟨[1, k], List.mem_map.mpr ⟨o, ho, by simp [hk]⟩, by simp⟩
      have := hmem k (by simp [hm]); omega)
  have hcEArr : (cEOpts.map fun o => o.getD 0) =
      (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (cE e).getD 0 := by
    simp [cEOpts, List.map_map, Function.comp_def]
  rw [hcEArr] at s15
  let hp := [epFlat.toArray, piList.toArray, (List.ofFn fun v : Fin n => (cV v).getD 0).toArray,
    ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (cE e).getD 0).toArray]
  have hzf15_iff : e15 nZeroOpt = (if (∃ v, cV v = some 0) ∨ (∃ e, cE e = some 0) then 1 else 0) := by
    rw [hzf15]
    have h1 : some 0 ∈ cVOpts ↔ ∃ v, cV v = some 0 := by simp [cVOpts, List.mem_ofFn, eq_comm]
    have h2 : some 0 ∈ cEOpts ↔ ∃ e, cE e = some 0 := by
      simp [cEOpts, List.mem_map, Finset.mem_sort, eq_comm]
    by_cases hv : ∃ v, cV v = some 0 <;> by_cases he : ∃ e, cE e = some 0 <;>
      simp [zf1, h1, h2, hv, he]
  -- Parse `κ : Option ℚ`
  have hKap : ∃ e16 k16,
      Exec [] W
        (.seq (.readIn nTmp)
          (.ifThenElse (.bin .eq (.var nTmp) (.lit 0))
            (.seq (.setVar nKN (.lit 0)) (.setVar nKD (.lit 1)))
            (.seq (.readIn nTmp)
              (.seq (.readIn nKN)
                (.seq (.readIn nKD)
                  (.ifThenElse (.bin .or (.bin .ne (.var nTmp) (.lit 0)) (.bin .eq (.var nKN) (.lit 0)))
                    (.setVar nZeroOpt (.lit 1)) .skip))))))
        ⟨e15, hp, tK, []⟩ ⟨e16, hp, tD, []⟩ k16 ∧
      k16 ≤ 12 ∧
      e16 nKN = optRatNum κ ∧ e16 nKD = optRatDen κ ∧
      e16 nZeroOpt = (if (∃ v, cV v = some 0) ∨ (∃ e, cE e = some 0) ∨ (∃ q, κ = some q ∧ q ≤ 0) then 1 else 0) ∧
      (∀ z, z ≠ nTmp → z ≠ nKN → z ≠ nKD → z ≠ nZeroOpt → e16 z = e15 z) := by
    have hkEnc_mem : ∀ a ∈ kEnc, a + 4 < W := fun a ha => hmem a (by simp [ha])
    cases κ with
    | none =>
      have htK : tK = 0 :: tD := rfl
      let ea := e15.set nTmp 0; let eb := ea.set nKN 0; let ec := eb.set nKD 1
      have r0 : Exec [] W (.readIn nTmp) ⟨e15, hp, tK, []⟩ ⟨ea, hp, tD, []⟩ 1 :=
        .readIn _ htK (by omega)
      have hc : evalExpr W ea (.bin .eq (.var nTmp) (.lit 0)) = some 1 := by
        simp [evalExpr, evalBinOp, ea, show 0 < W by omega, h1W]
      have sa : Exec [] W (.setVar nKN (.lit 0)) ⟨ea, hp, tD, []⟩ ⟨eb, hp, tD, []⟩ 1 :=
        .setVar _ (by simp [evalExpr, show 0 < W by omega])
      have sb : Exec [] W (.setVar nKD (.lit 1)) ⟨eb, hp, tD, []⟩ ⟨ec, hp, tD, []⟩ 1 :=
        .setVar _ (by simp [evalExpr, h1W])
      refine ⟨ec, _, .seq r0 (.ifTrue (v := 1) hc (by decide) (.seq sa sb)), by omega,
        by simp [ec, eb, optRatNum], by simp [ec, optRatDen], ?_, fun z h1 h2 h3 _ => by
          simp [ec, eb, ea, Env.set_ne _ _ h1, Env.set_ne _ _ h2, Env.set_ne _ _ h3]⟩
      simp [ec, eb, ea, hzf15_iff]
    | some q =>
      let qSgn := if q.num < 0 then 1 else 0
      have htK : tK = 1 :: qSgn :: q.num.natAbs :: q.den :: tD := rfl
      have hqSgnW : qSgn < W := by dsimp only [qSgn]; split_ifs <;> omega
      have hqNumW : q.num.natAbs < W := by have := hkEnc_mem q.num.natAbs (by simp [kEnc, optRatEnc]); omega
      have hqDenW : q.den < W := by have := hkEnc_mem q.den (by simp [kEnc, optRatEnc]); omega
      let ea := e15.set nTmp 1; let eb := ea.set nTmp qSgn
      let ec := eb.set nKN q.num.natAbs; let ed := ec.set nKD q.den
      have r0 : Exec [] W (.readIn nTmp) ⟨e15, hp, tK, []⟩ ⟨ea, hp, qSgn :: q.num.natAbs :: q.den :: tD, []⟩ 1 :=
        .readIn _ htK h1W
      have hc0 : evalExpr W ea (.bin .eq (.var nTmp) (.lit 0)) = some 0 := by
        simp [evalExpr, evalBinOp, ea, h1W, show 0 < W by omega]
      have r1 : Exec [] W (.readIn nTmp) ⟨ea, hp, qSgn :: q.num.natAbs :: q.den :: tD, []⟩
          ⟨eb, hp, q.num.natAbs :: q.den :: tD, []⟩ 1 := .readIn _ rfl hqSgnW
      have r2 : Exec [] W (.readIn nKN) ⟨eb, hp, q.num.natAbs :: q.den :: tD, []⟩
          ⟨ec, hp, q.den :: tD, []⟩ 1 := .readIn _ rfl hqNumW
      have r3 : Exec [] W (.readIn nKD) ⟨ec, hp, q.den :: tD, []⟩ ⟨ed, hp, tD, []⟩ 1 :=
        .readIn _ rfl hqDenW
      have hqle_iff : q ≤ 0 ↔ qSgn ≠ 0 ∨ q.num.natAbs = 0 := by
        have hq0 : q ≤ 0 ↔ q.num ≤ 0 := Rat.num_nonpos.symm
        rw [hq0]; dsimp only [qSgn]; split_ifs <;> omega
      by_cases hqle : q ≤ 0
      · have hor : qSgn ≠ 0 ∨ q.num.natAbs = 0 := hqle_iff.mp hqle
        have hc1 : evalExpr W ed (.bin .or (.bin .ne (.var nTmp) (.lit 0)) (.bin .eq (.var nKN) (.lit 0))) = some 1 := by
          simp only [evalExpr, evalBinOp, ed, ec, eb, hqSgnW, hqNumW, show 0 < W by omega, h1W,
            Env.set_ne _ _ (by decide : nTmp ≠ nKD), Env.set_ne _ _ (by decide : nTmp ≠ nKN),
            Env.set_ne _ _ (by decide : nKN ≠ nKD), Env.set_self, ↓reduceIte, Option.bind_some]
          rcases hor with h1 | h2
          · simp [h1, h1W, show 0 < W by omega]
          · simp [h2, h1W, show 0 < W by omega]
        let ee := ed.set nZeroOpt 1
        have sz : Exec [] W (.setVar nZeroOpt (.lit 1)) ⟨ed, hp, tD, []⟩ ⟨ee, hp, tD, []⟩ 1 :=
          .setVar _ (by simp [evalExpr, h1W])
        refine ⟨ee, _, .seq r0 (.ifFalse hc0 (.seq r1 (.seq r2 (.seq r3 (.ifTrue (v := 1) hc1 (by decide) sz))))),
          by omega, by simp [ee, ed, ec, optRatNum], by simp [ee, ed, optRatDen],
          by simp [ee, hqle], fun z h1 h2 h3 h4 => by
            simp [ee, ed, ec, eb, ea, Env.set_ne _ _ h1, Env.set_ne _ _ h2, Env.set_ne _ _ h3, Env.set_ne _ _ h4]⟩
      · have hnor : qSgn = 0 ∧ q.num.natAbs ≠ 0 := by
          have := mt hqle_iff.mpr hqle; push Not at this; exact this
        have hc1 : evalExpr W ed (.bin .or (.bin .ne (.var nTmp) (.lit 0)) (.bin .eq (.var nKN) (.lit 0))) = some 0 := by
          simp [evalExpr, evalBinOp, ed, ec, eb, hnor.1, hnor.2, hqNumW, show 0 < W by omega, h1W]
        refine ⟨ed, _, .seq r0 (.ifFalse hc0 (.seq r1 (.seq r2 (.seq r3 (.ifFalse hc1 (.skip _)))))),
          by omega, by simp [ed, ec, optRatNum], by simp [ed, optRatDen], ?_,
          fun z h1 h2 h3 _ => by simp [ed, ec, eb, ea, Env.set_ne _ _ h1, Env.set_ne _ _ h2, Env.set_ne _ _ h3]⟩
        simp [ed, ec, eb, ea, hzf15_iff, hqle]
  obtain ⟨e16, k16, s16, hk16, h16_KN, h16_KD, h16_ZF, hp16⟩ := hKap
  let dSgn := if δ.num < 0 then 1 else 0
  have hdSgnW : dSgn < W := by dsimp only [dSgn]; split_ifs <;> omega
  have hdNumW : δ.num.natAbs < W := by have := hmem δ.num.natAbs (by simp [dEnc]); omega
  have hdDenW : δ.den < W := by have := hmem δ.den (by simp [dEnc]); omega
  let e17 := e16.set nDSign dSgn
  let e18 := e17.set nDNum δ.num.natAbs
  let e19 := e18.set nDDen δ.den
  have s17 : Exec [] W (.readIn nDSign) ⟨e16, hp, tD, []⟩ ⟨e17, hp, δ.num.natAbs :: δ.den :: rest, []⟩ 1 :=
    .readIn _ rfl hdSgnW
  have s18 : Exec [] W (.readIn nDNum) ⟨e17, hp, δ.num.natAbs :: δ.den :: rest, []⟩ ⟨e18, hp, δ.den :: rest, []⟩ 1 :=
    .readIn _ rfl hdNumW
  have s19 : Exec [] W (.readIn nDDen) ⟨e18, hp, δ.den :: rest, []⟩ ⟨e19, hp, rest, []⟩ 1 :=
    .readIn _ rfl hdDenW
  have hpres_e15 : ∀ z, z ≠ nTmp → z ≠ nKN → z ≠ nKD → z ≠ nZeroOpt → z ≠ nDSign → z ≠ nDNum → z ≠ nDDen →
      e19 z = e15 z := by
    intro z h1 h2 h3 h4 h5 h6 h7
    simp only [e19, e18, e17, Env.set_ne _ _ h5, Env.set_ne _ _ h6, Env.set_ne _ _ h7]
    exact hp16 z h1 h2 h3 h4
  have h15_N : e15 nN = n := by
    rw [hp15 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only
    simp only [e14, Env.set_ne _ _ (by decide : nN ≠ nECard2)]
    rw [hp13 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only
    simp only [e12, Env.set_ne _ _ (by decide : nN ≠ nNCV)]
    rw [hp11 _ (by decide) (by decide) (by decide)]; dsimp only
    simp only [e10, Env.set_ne _ _ (by decide : nN ≠ nNPi)]
    rw [hp9 _ (by decide) (by decide) (by decide)]; dsimp only
    simp only [e8, e7, Env.set_ne _ _ (by decide : nN ≠ nPos), Env.set_ne _ _ (by decide : nN ≠ nECard1)]
    rw [hp6 _ (by decide) (by decide)]; dsimp only
    simp only [e5, Env.set_ne _ _ (by decide : nN ≠ nECnt)]
    rw [hp4 _ (by decide) (by decide)]; simp [e3, e2, e1]
  have h15_M : e15 nM = m := by
    rw [hp15 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only
    simp only [e14, Env.set_ne _ _ (by decide : nM ≠ nECard2)]
    rw [hp13 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only
    simp only [e12, Env.set_ne _ _ (by decide : nM ≠ nNCV)]
    rw [hp11 _ (by decide) (by decide) (by decide)]; dsimp only
    simp only [e10, Env.set_ne _ _ (by decide : nM ≠ nNPi)]
    rw [hp9 _ (by decide) (by decide) (by decide)]; dsimp only
    simp only [e8, e7, Env.set_ne _ _ (by decide : nM ≠ nPos), Env.set_ne _ _ (by decide : nM ≠ nECard1)]
    rw [hp6 _ (by decide) (by decide)]; dsimp only
    simp only [e5, Env.set_ne _ _ (by decide : nM ≠ nECnt)]
    rw [hp4 _ (by decide) (by decide)]; simp [e3, e2]
  have h15_VC : e15 nVCnt = G.vertexSet.toFinite.toFinset.card := by
    rw [hp15 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only
    simp only [e14, Env.set_ne _ _ (by decide : nVCnt ≠ nECard2)]
    rw [hp13 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only
    simp only [e12, Env.set_ne _ _ (by decide : nVCnt ≠ nNCV)]
    rw [hp11 _ (by decide) (by decide) (by decide)]; dsimp only
    simp only [e10, Env.set_ne _ _ (by decide : nVCnt ≠ nNPi)]
    rw [hp9 _ (by decide) (by decide) (by decide)]; dsimp only
    simp only [e8, e7, Env.set_ne _ _ (by decide : nVCnt ≠ nPos), Env.set_ne _ _ (by decide : nVCnt ≠ nECard1)]
    rw [hp6 _ (by decide) (by decide)]; dsimp only
    simp only [e5, Env.set_ne _ _ (by decide : nVCnt ≠ nECnt)]
    rw [hp4 _ (by decide) (by decide)]; simp [e3, hvLen]
  have h15_EC : e15 nECnt = eCard := by
    rw [hp15 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only
    simp only [e14, Env.set_ne _ _ (by decide : nECnt ≠ nECard2)]
    rw [hp13 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only
    simp only [e12, Env.set_ne _ _ (by decide : nECnt ≠ nNCV)]
    rw [hp11 _ (by decide) (by decide) (by decide)]; dsimp only
    simp only [e10, Env.set_ne _ _ (by decide : nECnt ≠ nNPi)]
    rw [hp9 _ (by decide) (by decide) (by decide)]; dsimp only
    simp only [e8, e7, Env.set_ne _ _ (by decide : nECnt ≠ nPos), Env.set_ne _ _ (by decide : nECnt ≠ nECard1)]
    rw [hp6 _ (by decide) (by decide)]; simp [e5, heLen]
  have h15_Ep : e15 nEpA = 0 := by
    rw [hp15 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only
    simp only [e14, Env.set_ne _ _ (by decide : nEpA ≠ nECard2)]
    rw [hp13 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only
    simp only [e12, Env.set_ne _ _ (by decide : nEpA ≠ nNCV)]
    rw [hp11 _ (by decide) (by decide) (by decide)]; dsimp only
    simp only [e10, Env.set_ne _ _ (by decide : nEpA ≠ nNPi)]; exact hEp9
  have h15_Pi : e15 nPiA = 1 := by
    rw [hp15 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only
    simp only [e14, Env.set_ne _ _ (by decide : nPiA ≠ nECard2)]
    rw [hp13 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only
    simp only [e12, Env.set_ne _ _ (by decide : nPiA ≠ nNCV)]; exact hPi11
  have h15_CV : e15 nCVA = 2 := by
    rw [hp15 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only
    simp only [e14, Env.set_ne _ _ (by decide : nCVA ≠ nECard2)]; exact hCV13
  have hcV_ge : cVOpts.length ≤ cVFlat.length := by
    clear s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19
    dsimp only [cVFlat]; induction cVOpts with
    | nil => simp
    | cons o t ih => cases o <;> simp at ih ⊢ <;> omega
  have hcE_ge : cEOpts.length ≤ cEFlat.length := by
    clear s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19
    dsimp only [cEFlat]; induction cEOpts with
    | nil => simp
    | cons o t ih => cases o <;> simp at ih ⊢ <;> omega
  rw [hin0]
  refine ⟨e19, _, .seq s0 (.seq s1 (.seq s2 (.seq s3 (.seq s4 (.seq s5 (.seq s6 (.seq s7
    (.seq s8 (.seq s9 (.seq s10 (.seq s11 (.seq s12 (.seq s13 (.seq s14 (.seq s15
      (.seq s16 (.seq s17 (.seq s18 s19)))))))))))))))))),
    by omega,
    (hpres_e15 nN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h15_N,
    (hpres_e15 nM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h15_M,
    (hpres_e15 nVCnt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h15_VC,
    (hpres_e15 nECnt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h15_EC,
    (hpres_e15 nEpA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h15_Ep,
    (hpres_e15 nPiA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h15_Pi,
    (hpres_e15 nCVA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h15_CV,
    (hpres_e15 nCEA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hCE15,
    by simp [e19, e18, e17, h16_KN], by simp [e19, e18, e17, h16_KD], by simp [e19, e18, e17, h16_ZF],
    by simp [e19, e18, e17, dSgn], by simp [e19, e18], by simp [e19]⟩

/-! ## 4. Unified validator & scale computer (`validateScaleStmt`) -/

private theorem foldl_max_eq (acc : ℕ) (l : List ℕ) :
    l.foldl max acc = max acc (l.foldr max 0) := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.foldr_cons, ih]
    exact Nat.max_assoc acc a (t.foldr max 0)

/-- Validate `NativeValidCut ∧ 0 < ε ∧ ε ≤ 1` and compute `nU = nativeU ε.den ...` in `O(n + m)`. -/
def validateScaleStmt : Stmt :=
  .seq (.setVar nValid
      (.bin .and (.bin .eq (.var nVCnt) (.var nN))
        (.bin .and (.bin .eq (.var nECnt) (.var nM))
          (.bin .and (.bin .eq (.var nZeroOpt) (.lit 0))
            (.bin .and (.bin .le (.lit 2) (.var nN))
              (.bin .and (.bin .eq (.var nDSign) (.lit 0))
                (.bin .and (.bin .le (.lit 1) (.var nDNum))
                  (.bin .and (.bin .le (.var nDNum) (.var nDDen))
                    (.bin .and (.bin .eq (.var nESign) (.lit 0))
                      (.bin .and (.bin .le (.lit 1) (.var nENum))
                        (.bin .le (.var nENum) (.var nEDen))))))))))))
    (.ifThenElse (.var nValid)
      (.seq (.setVar nU (.var nKN))
        (.seq (maxSet nU nKD)
          (.seq (maxSet nU nDDen)
            (.seq (.setVar nTmp (.bin .add (.var nEDen) (.var nEDen)))
              (.seq (maxSet nU nTmp)
                (.seq (.setVar nPiTot (.lit 0))
                  (.seq (.setVar nIdx (.lit 0))
                    (.seq (.whileLoop (.bin .less (.var nIdx) (.var nN))
                      (.seq (.load nVal (.var nPiA) (.var nIdx))
                        (.seq (.load nTmp (.var nCVA) (.var nIdx))
                          (.seq (.ifThenElse (.bin .eq (.var nVal) (.lit 0)) (.setVar nValid (.lit 0)) .skip)
                            (.seq (.setVar nPiTot (.bin .add (.var nPiTot) (.var nVal)))
                              (.seq (maxSet nU nVal)
                                (.seq (maxSet nU nTmp)
                                  (.setVar nIdx (.bin .add (.var nIdx) (.lit 1))))))))))
                      (.seq (.setVar nIdx (.lit 0))
                        (.seq (.whileLoop (.bin .less (.var nIdx) (.var nM))
                          (.seq (.load nVal (.var nCEA) (.var nIdx))
                            (.seq (.setVar nPos (.bin .add (.bin .add (.var nIdx) (.var nIdx)) (.lit 1)))
                              (.seq (.load nHead (.var nEpA) (.var nPos))
                                (.seq (.load nTmp (.var nCVA) (.var nHead))
                                  (.seq (.ifThenElse (.bin .and (.bin .eq (.var nVal) (.lit 0))
                                          (.bin .eq (.var nTmp) (.lit 0)))
                                        (.setVar nValid (.lit 0)) .skip)
                                    (.seq (maxSet nU nVal)
                                      (.setVar nIdx (.bin .add (.var nIdx) (.lit 1))))))))))
                          (.ifThenElse (.bin .and (.var nValid) (.bin .less (.lit 0) (.var nKN)))
                            (.seq (.ifThenElse (.bin .less (.var nKN) (.var nKD))
                                (.setVar nValid (.lit 0)) .skip)
                              (.seq (.setVar nIdx (.lit 0))
                                (.whileLoop (.bin .less (.var nIdx) (.var nN))
                                  (.seq (.load nVal (.var nPiA) (.var nIdx))
                                    (.seq (.ifThenElse (.bin .less (.bin .mul (.var nPiTot) (.var nKN))
                                            (.bin .mul (.var nVal) (.bin .add (.var nKN) (.var nKD))))
                                          (.setVar nValid (.lit 0)) .skip)
                                      (.setVar nIdx (.bin .add (.var nIdx) (.lit 1))))))))
                            .skip)))))))))))
      .skip)

theorem validateScaleStmt_wf (procs : List Proc) : validateScaleStmt.wfCalls procs := by
  simp [validateScaleStmt, maxSet_wf, Stmt.wfCalls]

set_option maxHeartbeats 1600000 in
open Classical in
theorem validateScaleStmt_exec {W n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (w : Fin n → ℕ) (cV : Fin n → Option ℕ) (cE : G.edgeSet → Option ℕ)
    (κ : Option ℚ) (δ ε : ℚ) (ev0 : Env) (rest out : List ℕ)
    (hW : (max (max (max n m) (max (max δ.num.natAbs δ.den) (max ε.num.natAbs ε.den)))
      (max ((List.ofFn w).foldr max 0)
        (max ((List.ofFn fun v => (cV v).getD 0).foldr max 0)
          (max (((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (cE e).getD 0).foldr max 0)
            (optRatMax κ)))) + 4) ^ 4 + 100 < W)
    (hN : ev0 nN = n) (hM : ev0 nM = m)
    (hVC : ev0 nVCnt = G.vertexSet.toFinite.toFinset.card)
    (hEC : ev0 nECnt = G.edgeSet.toFinite.toFinset.card)
    (hEp : ev0 nEpA = 0) (hPi : ev0 nPiA = 1) (hCV : ev0 nCVA = 2) (hCE : ev0 nCEA = 3)
    (hKN : ev0 nKN = optRatNum κ) (hKD : ev0 nKD = optRatDen κ)
    (hZF : ev0 nZeroOpt = if (∃ v, cV v = some 0) ∨ (∃ e, cE e = some 0) ∨ (∃ q, κ = some q ∧ q ≤ 0) then 1 else 0)
    (hDS : ev0 nDSign = if δ.num < 0 then 1 else 0) (hDN : ev0 nDNum = δ.num.natAbs) (hDD : ev0 nDDen = δ.den)
    (hES : ev0 nESign = if ε.num < 0 then 1 else 0) (hEN : ev0 nENum = ε.num.natAbs) (hED : ev0 nEDen = ε.den) :
    let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      let p := G.endpoints e; [p.1.val, p.2.val]).flatten
    let piList := List.ofFn w
    let cVList := List.ofFn fun v : Fin n => (cV v).getD 0
    let cEList := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (cE e).getD 0
    let hp := [epFlat.toArray, piList.toArray, cVList.toArray, cEList.toArray]
    ∃ env' steps,
      Exec [] W validateScaleStmt ⟨ev0, hp, rest, out⟩ ⟨env', hp, rest, out⟩ steps ∧
      steps ≤ (if G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ then 36 * (n + m + 2) else 4) ∧
      env' nValid = (if NativeValidCut G w cV cE κ δ ∧ 0 < ε ∧ ε ≤ 1 then 1 else 0) ∧
      (env' nValid = 1 → env' nU = nativeU ε.den G w cV cE κ δ) ∧
      (∀ z, z ≠ nValid → z ≠ nU → z ≠ nPiTot → z ≠ nIdx → z ≠ nPos → z ≠ nTmp → z ≠ nVal → z ≠ nHead →
        env' z = ev0 z) := by
  dsimp only
  set M := max (max (max n m) (max (max δ.num.natAbs δ.den) (max ε.num.natAbs ε.den)))
      (max ((List.ofFn w).foldr max 0)
        (max ((List.ofFn fun v => (cV v).getD 0).foldr max 0)
          (max (((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (cE e).getD 0).foldr max 0)
            (optRatMax κ))))
  have hn_le_M : n ≤ M := by dsimp only [M]; omega
  have hm_le_M : m ≤ M := by dsimp only [M]; omega
  have hdnum_le_M : δ.num.natAbs ≤ M := by dsimp only [M]; omega
  have hdden_le_M : δ.den ≤ M := by dsimp only [M]; omega
  have henum_le_M : ε.num.natAbs ≤ M := by dsimp only [M]; omega
  have heden_le_M : ε.den ≤ M := by dsimp only [M]; omega
  have hwF_le_M : (List.ofFn w).foldr max 0 ≤ M := by dsimp only [M]; omega
  have hcvF_le_M : (List.ofFn fun v => (cV v).getD 0).foldr max 0 ≤ M := by dsimp only [M]; omega
  have hceF_le_M : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (cE e).getD 0).foldr max 0 ≤ M := by dsimp only [M]; omega
  have hkn_le : optRatNum κ ≤ M := by cases κ <;> simp [optRatNum, optRatMax, M] <;> omega
  have hkd_le : optRatDen κ ≤ M := by cases κ <;> simp [optRatDen, optRatMax, M] <;> omega
  clear_value M
  have hM_pow : ∀ p, p ≤ 4 → (M + 4) ^ p + 100 < W := fun p hp => by
    have h1 : (M + 4) ^ p ≤ (M + 4) ^ 4 := Nat.pow_le_pow_right (by omega) hp
    omega
  have h1W : 1 < W := by have := hM_pow 1 (by decide); rw [pow_one] at this; omega
  have h2W : 2 < W := by have := hM_pow 1 (by decide); rw [pow_one] at this; omega
  have hM1 : M + 4 < W := by have := hM_pow 1 (by decide); rw [pow_one] at this; omega
  have hM2 : (M + 4) ^ 2 < W := by have := hM_pow 2 (by decide); omega
  have hM2_lin : 2 * M + 8 < W := by
    have hsq : (M + 4) ^ 2 = M * M + 8 * M + 16 := by ring
    omega
  have hM3 : (M + 4) ^ 3 < W := by have := hM_pow 3 (by decide); omega
  have hvC_le : G.vertexSet.toFinite.toFinset.card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have heC_le : G.edgeSet.toFinite.toFinset.card ≤ m := (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  have hw_le : ∀ v : Fin n, w v ≤ M := fun v =>
    (foldr_max_ge_mem (List.mem_ofFn.mpr ⟨v, rfl⟩)).trans hwF_le_M
  have hcv_le : ∀ v : Fin n, (cV v).getD 0 ≤ M := fun v =>
    (foldr_max_ge_mem (List.mem_ofFn.mpr ⟨v, rfl⟩)).trans hcvF_le_M
  have hce_le : ∀ e : G.edgeSet, (cE e).getD 0 ≤ M := fun e =>
    (foldr_max_ge_mem (List.mem_map.mpr ⟨e, (Finset.mem_sort _).mpr (by simp), rfl⟩)).trans hceF_le_M
  let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
    let p := G.endpoints e; [p.1.val, p.2.val]).flatten
  let piList := List.ofFn w
  let cVList := List.ofFn fun v : Fin n => (cV v).getD 0
  let cEList := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (cE e).getD 0
  let hp := [epFlat.toArray, piList.toArray, cVList.toArray, cEList.toArray]
  set hdr : Prop :=
    G.vertexSet.toFinite.toFinset.card = n ∧ G.edgeSet.toFinite.toFinset.card = m ∧
    ev0 nZeroOpt = 0 ∧ 2 ≤ n ∧
    (if δ.num < 0 then 1 else 0) = 0 ∧ 1 ≤ δ.num.natAbs ∧ δ.num.natAbs ≤ δ.den ∧
    (if ε.num < 0 then 1 else 0) = 0 ∧ 1 ≤ ε.num.natAbs ∧ ε.num.natAbs ≤ ε.den
  have hhdr_eval : evalExpr W ev0
      (.bin .and (.bin .eq (.var nVCnt) (.var nN))
        (.bin .and (.bin .eq (.var nECnt) (.var nM))
          (.bin .and (.bin .eq (.var nZeroOpt) (.lit 0))
            (.bin .and (.bin .le (.lit 2) (.var nN))
              (.bin .and (.bin .eq (.var nDSign) (.lit 0))
                (.bin .and (.bin .le (.lit 1) (.var nDNum))
                  (.bin .and (.bin .le (.var nDNum) (.var nDDen))
                    (.bin .and (.bin .eq (.var nESign) (.lit 0))
                      (.bin .and (.bin .le (.lit 1) (.var nENum))
                        (.bin .le (.var nENum) (.var nEDen))))))))))) =
      some (if hdr then 1 else 0) := by
    have hzfW : ev0 nZeroOpt < W := by rw [hZF]; split_ifs <;> omega
    have hdsW : (if δ.num < 0 then 1 else 0) < W := by split_ifs <;> omega
    have hesW : (if ε.num < 0 then 1 else 0) < W := by split_ifs <;> omega
    have hb : ∀ (p q : Prop) [Decidable p] [Decidable q],
        evalBinOp W .and (if p then 1 else 0) (if q then 1 else 0) = some (if p ∧ q then 1 else 0) := by
      intro p q _ _; by_cases hp' : p <;> by_cases hq' : q <;> simp [evalBinOp, hp', hq', h1W, show 0 < W by omega]
    simp only [evalExpr, hVC, hN, hEC, hM, hDS, hDN, hDD, hES, hEN, hED,
      hzfW, hdsW, hesW, h1W, h2W, show 0 < W by omega,
      show n < W by omega, show m < W by omega,
      show G.vertexSet.toFinite.toFinset.card < W by omega,
      show G.edgeSet.toFinite.toFinset.card < W by omega,
      show δ.num.natAbs < W by omega, show δ.den < W by omega,
      show ε.num.natAbs < W by omega, show ε.den < W by omega,
      ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
    have heqB : ∀ a b : ℕ, evalBinOp W .eq a b = some (if a = b then 1 else 0) := fun a b => by
      simp [evalBinOp, h1W, show 0 < W by omega]
    have hleB : ∀ a b : ℕ, evalBinOp W .le a b = some (if a ≤ b then 1 else 0) := fun a b => by
      simp [evalBinOp, h1W, show 0 < W by omega]
    simp only [heqB, hleB, Option.bind_eq_bind, Option.bind_some, hb]
    rfl
  let eH := ev0.set nValid (if hdr then 1 else 0)
  have sH : Exec [] W (.setVar nValid _) ⟨ev0, hp, rest, out⟩ ⟨eH, hp, rest, out⟩ 1 :=
    .setVar _ hhdr_eval
  by_cases hhdr : hdr
  · have hE1_V : eH nValid = 1 := by simp only [eH, Env.set_self, if_pos hhdr]
    obtain ⟨hVc, hEc, hzf0, hn2, hds0, hdn1, hdnle, hes0, hen1, henle⟩ := hhdr
    have hVu : G.vertexSet = Set.univ := (set_eq_univ_iff_card_eq _).mpr hVc
    have hEu : G.edgeSet = Set.univ := (set_eq_univ_iff_card_eq _).mpr hEc
    have hδ_ok : 0 < δ ∧ δ ≤ 1 := (rat_unit_iff δ).mpr ⟨hds0, hdn1, hdnle⟩
    have hε_ok : 0 < ε ∧ ε ≤ 1 := (rat_unit_iff ε).mpr ⟨hes0, hen1, henle⟩
    have hno_z : ¬ ((∃ v, cV v = some 0) ∨ (∃ e, cE e = some 0) ∨ (∃ q, κ = some q ∧ q ≤ 0)) := by
      rw [hZF] at hzf0; intro h; rw [if_pos h] at hzf0; cases hzf0
    have hcV_pos : ∀ v k, cV v = some k → 0 < k := fun v k hcv => by
      by_contra h0; exact hno_z (Or.inl ⟨v, by rwa [show k = 0 by omega] at hcv⟩)
    have hcE_pos : ∀ e k, cE e = some k → 0 < k := fun e k hce => by
      by_contra h0; exact hno_z (Or.inr (Or.inl ⟨e, by rwa [show k = 0 by omega] at hce⟩))
    have hκ_pos : ∀ q, κ = some q → 0 < q := fun q hκ => by
      by_contra hle; exact hno_z (Or.inr (Or.inr ⟨q, hκ, not_lt.mp hle⟩))
    have hsortE := sort_edgeSet_univ G hEu
    have hcEList_eq : cEList = List.ofFn fun e : Fin m => (cE ⟨e, hEu ▸ Set.mem_univ e⟩).getD 0 := by
      dsimp only [cEList]; rw [hsortE, List.map_ofFn]; rfl
    have hepFlat_len : epFlat.length = 2 * m := by
      have h1 : epFlat = (List.ofFn fun e : Fin m =>
          let p := G.endpoints ⟨e, hEu ▸ Set.mem_univ e⟩; [p.1.val, p.2.val]).flatten := by
        dsimp only [epFlat]; rw [hsortE, List.map_ofFn]; rfl
      rw [h1, List.length_flatten, List.map_ofFn]
      have h2 : (List.length ∘ fun e : Fin m => let p := G.endpoints ⟨e, hEu ▸ Set.mem_univ e⟩; [p.1.val, p.2.val]) =
          fun _ => 2 := by funext _; rfl
      rw [h2]
      have h3 : (List.ofFn fun _ : Fin m => 2) = List.replicate m 2 := by
        apply List.ext_getElem (by simp); intro _ _ _; simp
      rw [h3, List.sum_replicate, smul_eq_mul]; ring
    have hepFlat_get : ∀ i (hi : i < m),
        epFlat[2 * i + 1]'(by omega) = (G.endpoints ⟨⟨i, hi⟩, hEu ▸ Set.mem_univ _⟩).2.val := by
      intro i hi
      let pairs := List.ofFn fun e : Fin m =>
        ((G.endpoints ⟨e, hEu ▸ Set.mem_univ e⟩).1.val, (G.endpoints ⟨e, hEu ▸ Set.mem_univ e⟩).2.val)
      have hp_eq : epFlat = (pairs.map fun p => [p.1, p.2]).flatten := by
        dsimp only [epFlat, pairs]; rw [hsortE, List.map_ofFn, List.map_ofFn]; rfl
      have hgp := flat_pairs_getElem pairs i (by simp [pairs, hi])
      have h2 : epFlat[2 * i + 1]'(by omega) = (pairs[i]'(by simp [pairs, hi])).2 := by
        simpa [hp_eq] using hgp.2
      rw [h2]; simp [pairs]
    -- Initialize `nU := max (max (max Knum Kden) δ.den) (2 * ε.den)`
    let u0a := optRatNum κ
    let u0b := max u0a (optRatDen κ)
    let u0c := max u0b δ.den
    let u0 := max u0c (2 * ε.den)
    have hu0_le : u0 ≤ 2 * M := by dsimp only [u0, u0c, u0b, u0a]; omega
    let eu1 := eH.set nU u0a
    let eu2 := eu1.set nU u0b
    let eu3 := eu2.set nU u0c
    let eu4 := eu3.set nTmp (ε.den + ε.den)
    let eu5 := eu4.set nU u0
    let eu6 := eu5.set nPiTot 0
    let eu7 := eu6.set nIdx 0
    have su1 : Exec [] W (.setVar nU (.var nKN)) ⟨eH, hp, rest, out⟩ ⟨eu1, hp, rest, out⟩ 1 :=
      .setVar _ (by simp [evalExpr, eH, hKN, u0a, show optRatNum κ < W by omega])
    have su2 : Exec [] W (maxSet nU nKD) ⟨eu1, hp, rest, out⟩ ⟨eu2, hp, rest, out⟩ 2 := by
      simpa [eu2, u0b] using maxSet_exec (W := W) (a := u0a) (b := optRatDen κ)
        (aV := nU) (bV := nKD) (st := ⟨eu1, hp, rest, out⟩) h1W (by simp [eu1])
        (by simp [eu1, eH, hKD]) (by omega) (by omega)
    have su3 : Exec [] W (maxSet nU nDDen) ⟨eu2, hp, rest, out⟩ ⟨eu3, hp, rest, out⟩ 2 := by
      simpa [eu3, u0c] using maxSet_exec (W := W) (a := u0b) (b := δ.den)
        (aV := nU) (bV := nDDen) (st := ⟨eu2, hp, rest, out⟩) h1W (by simp [eu2])
        (by simp [eu2, eu1, eH, hDD]) (by omega) (by omega)
    have su4 : Exec [] W (.setVar nTmp (.bin .add (.var nEDen) (.var nEDen)))
        ⟨eu3, hp, rest, out⟩ ⟨eu4, hp, rest, out⟩ 1 :=
      .setVar _ (by simp [evalExpr, evalBinOp, eu3, eu2, eu1, eH, hED, show ε.den < W by omega,
        show ε.den + ε.den < W by omega])
    have su5 : Exec [] W (maxSet nU nTmp) ⟨eu4, hp, rest, out⟩ ⟨eu5, hp, rest, out⟩ 2 := by
      have h := maxSet_exec (W := W) (a := u0c) (b := ε.den + ε.den)
        (aV := nU) (bV := nTmp) (st := ⟨eu4, hp, rest, out⟩) h1W (by simp [eu4, eu3])
        (by simp [eu4]) (by dsimp only [u0c, u0b, u0a]; omega) (by omega)
      have heq : max u0c (ε.den + ε.den) = u0 := by dsimp only [u0]; omega
      simpa [eu5, heq] using h
    have su6 : Exec [] W (.setVar nPiTot (.lit 0)) ⟨eu5, hp, rest, out⟩ ⟨eu6, hp, rest, out⟩ 1 :=
      .setVar _ (by simp [evalExpr, show 0 < W by omega])
    have su7 : Exec [] W (.setVar nIdx (.lit 0)) ⟨eu6, hp, rest, out⟩ ⟨eu7, hp, rest, out⟩ 1 :=
      .setVar _ (by simp [evalExpr, show 0 < W by omega])
    -- Vertex loop: computes `nPiTot = ∑ w`, `nU = max u0 (max W CV)`, `nValid = 1 ↔ ∀ v, 0 < w v`
    have hVLoop : ∀ (i : ℕ) (ev : Env) (accU accSum accV : ℕ),
        i ≤ n → accV = 0 ∨ accV = 1 → accU ≤ 2 * M → accSum ≤ i * M →
        ev nN = n → ev nPiA = 1 → ev nCVA = 2 →
        ev nIdx = i → ev nU = accU → ev nPiTot = accSum → ev nValid = accV →
        ∃ ev' steps,
          Exec [] W (.whileLoop (.bin .less (.var nIdx) (.var nN))
            (.seq (.load nVal (.var nPiA) (.var nIdx))
              (.seq (.load nTmp (.var nCVA) (.var nIdx))
                (.seq (.ifThenElse (.bin .eq (.var nVal) (.lit 0)) (.setVar nValid (.lit 0)) .skip)
                  (.seq (.setVar nPiTot (.bin .add (.var nPiTot) (.var nVal)))
                    (.seq (maxSet nU nVal)
                      (.seq (maxSet nU nTmp)
                        (.setVar nIdx (.bin .add (.var nIdx) (.lit 1))))))))))
            ⟨ev, hp, rest, out⟩ ⟨ev', hp, rest, out⟩ steps ∧
          steps ≤ 11 * (n - i) + 1 ∧
          ev' nU = max accU (max ((piList.drop i).foldr max 0) ((cVList.drop i).foldr max 0)) ∧
          ev' nPiTot = accSum + (piList.drop i).sum ∧
          ev' nValid = (if accV = 1 ∧ ∀ j : Fin n, i ≤ j.val → 0 < w j then 1 else 0) ∧
          (∀ z, z ≠ nValid → z ≠ nU → z ≠ nPiTot → z ≠ nIdx → z ≠ nTmp → z ≠ nVal → ev' z = ev z) := by
      intro i
      induction hrem : n - i generalizing i with
      | zero =>
        intro ev accU accSum accV hi hV01 hUle hSle hNe _ _ hie hUe hSe hVe
        have hi' : i = n := by omega
        have hd1 : piList.drop i = [] := List.drop_eq_nil_iff.mpr (by simp [piList, hi'])
        have hd2 : cVList.drop i = [] := List.drop_eq_nil_iff.mpr (by simp [cVList, hi'])
        refine ⟨ev, 1, .whileFalse (by simp [evalExpr, evalBinOp, hie, hNe, hi', show n < W by omega, h1W]),
          by omega, by simp [hUe, hd1, hd2], by simp [hSe, hd1], ?_, fun _ _ _ _ _ _ _ => rfl⟩
        rcases hV01 with rfl | rfl
        · simp [hVe]
        · have hall : ∀ j : Fin n, i ≤ j.val → 0 < w j := fun j hj => by omega
          rw [hVe, if_pos ⟨rfl, hall⟩]
      | succ d ih =>
        intro ev accU accSum accV hi hV01 hUle hSle hNe hPie hCVe hie hUe hSe hVe
        have hi_lt : i < n := by omega
        have hc : evalExpr W ev (.bin .less (.var nIdx) (.var nN)) = some 1 := by
          simp [evalExpr, evalBinOp, hie, hNe, show i < W by omega, show n < W by omega, h1W, hi_lt]
        let wi := w ⟨i, hi_lt⟩
        let cvi := (cV ⟨i, hi_lt⟩).getD 0
        have hwi_le : wi ≤ M := hw_le ⟨i, hi_lt⟩
        have hcvi_le : cvi ≤ M := hcv_le ⟨i, hi_lt⟩
        let b1 := ev.set nVal wi
        let b2 := b1.set nTmp cvi
        let accV' := if wi = 0 then 0 else accV
        let b3 := b2.set nValid accV'
        let b4 := b3.set nPiTot (accSum + wi)
        let b5 := b4.set nU (max accU wi)
        let b6 := b5.set nU (max (max accU wi) cvi)
        let b7 := b6.set nIdx (i + 1)
        have t1 : Exec [] W (.load nVal (.var nPiA) (.var nIdx)) ⟨ev, hp, rest, out⟩ ⟨b1, hp, rest, out⟩ 1 := by
          have h := Exec.load (procs := []) (W := W) (dst := nVal) (blkE := .var nPiA) (idxE := .var nIdx)
            (b := 1) (idx := i) (a := piList.toArray) ⟨ev, hp, rest, out⟩
            (by simp [evalExpr, hPie, h1W]) (by simp [evalExpr, hie, show i < W by omega])
            (by simp [hp]) (by simp [piList, hi_lt]) (by simp [piList, hi_lt]; exact lt_of_le_of_lt hwi_le (by omega))
          simpa [b1, piList, wi] using h
        have t2 : Exec [] W (.load nTmp (.var nCVA) (.var nIdx)) ⟨b1, hp, rest, out⟩ ⟨b2, hp, rest, out⟩ 1 := by
          have h := Exec.load (procs := []) (W := W) (dst := nTmp) (blkE := .var nCVA) (idxE := .var nIdx)
            (b := 2) (idx := i) (a := cVList.toArray) ⟨b1, hp, rest, out⟩
            (by simp [evalExpr, b1, hCVe, h2W]) (by simp [evalExpr, b1, hie, show i < W by omega])
            (by simp [hp]) (by simp [cVList, hi_lt]) (by simp [cVList, hi_lt]; exact lt_of_le_of_lt hcvi_le (by omega))
          simpa [b2, cVList, cvi] using h
        have t3 : Exec [] W (.ifThenElse (.bin .eq (.var nVal) (.lit 0)) (.setVar nValid (.lit 0)) .skip)
            ⟨b2, hp, rest, out⟩ ⟨b3, hp, rest, out⟩ 2 := by
          by_cases hwi0 : wi = 0
          · have hs : Exec [] W (.setVar nValid (.lit 0)) ⟨b2, hp, rest, out⟩ ⟨b3, hp, rest, out⟩ 1 := by
              have h := Exec.setVar (procs := []) (W := W) (x := nValid) (e := .lit 0) (v := 0)
                ⟨b2, hp, rest, out⟩ (by simp [evalExpr, show 0 < W by omega])
              simpa [b3, accV', hwi0] using h
            exact .ifTrue (v := 1) (by simp [evalExpr, evalBinOp, b2, b1, hwi0, show 0 < W by omega, h1W])
              (by decide) hs
          · have hb3_eq : b3 = b2 := by
              funext z; by_cases hz : z = nValid
              · subst hz; simp [b3, b2, b1, accV', hwi0, hVe]
              · simp [b3, Env.set_ne _ _ hz]
            rw [hb3_eq]
            exact .ifFalse (by simp [evalExpr, evalBinOp, b2, b1, hwi0, show wi < W by omega, show 0 < W by omega, h1W])
              (.skip _)
        have hsumW : accSum + wi < W := by
          have h1 : (i + 1) * M ≤ (M + 4) ^ 2 := by
            rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
          have : accSum + wi ≤ (i + 1) * M := by rw [Nat.add_mul, Nat.one_mul]; omega
          omega
        have t4 : Exec [] W (.setVar nPiTot (.bin .add (.var nPiTot) (.var nVal)))
            ⟨b3, hp, rest, out⟩ ⟨b4, hp, rest, out⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, b3, b2, b1, hSe, show accSum < W by omega,
            show wi < W by omega, hsumW])
        have t5 : Exec [] W (maxSet nU nVal) ⟨b4, hp, rest, out⟩ ⟨b5, hp, rest, out⟩ 2 := by
          simpa [b5] using maxSet_exec (W := W) (a := accU) (b := wi) (aV := nU) (bV := nVal)
            (st := ⟨b4, hp, rest, out⟩) h1W (by simp [b4, b3, b2, b1, hUe]) (by simp [b4, b3, b2, b1])
            (by omega) (by omega)
        have t6 : Exec [] W (maxSet nU nTmp) ⟨b5, hp, rest, out⟩ ⟨b6, hp, rest, out⟩ 2 := by
          simpa [b6] using maxSet_exec (W := W) (a := max accU wi) (b := cvi) (aV := nU) (bV := nTmp)
            (st := ⟨b5, hp, rest, out⟩) h1W (by simp [b5]) (by simp [b5, b4, b3, b2]) (by omega) (by omega)
        have t7 : Exec [] W (.setVar nIdx (.bin .add (.var nIdx) (.lit 1)))
            ⟨b6, hp, rest, out⟩ ⟨b7, hp, rest, out⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, b6, b5, b4, b3, b2, b1, hie,
            show i < W by omega, h1W, show i + 1 < W by omega])
        obtain ⟨ev', k', hrec, hk', hU', hS', hV', hpres'⟩ := ih (i + 1) (by omega) b7
          (max (max accU wi) cvi) (accSum + wi) accV' (by omega)
          (by dsimp only [accV']; split_ifs <;> [exact Or.inl rfl; exact hV01])
          (by omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)
          (by simp [b7, b6, b5, b4, b3, b2, b1, hNe])
          (by simp [b7, b6, b5, b4, b3, b2, b1, hPie])
          (by simp [b7, b6, b5, b4, b3, b2, b1, hCVe])
          (by simp [b7]) (by simp [b7, b6]) (by simp [b7, b6, b5, b4]) (by simp [b7, b6, b5, b4, b3])
        have hdrop1 : piList.drop i = wi :: piList.drop (i + 1) := by
          conv_lhs => rw [List.drop_eq_getElem_cons (by simp [piList, hi_lt])]
          simp [piList, wi]
        have hdrop2 : cVList.drop i = cvi :: cVList.drop (i + 1) := by
          conv_lhs => rw [List.drop_eq_getElem_cons (by simp [cVList, hi_lt])]
          simp [cVList, cvi]
        refine ⟨ev', _, .whileTrue (v := 1) hc (by decide)
          (.seq t1 (.seq t2 (.seq t3 (.seq t4 (.seq t5 (.seq t6 t7)))))) hrec,
          by omega, ?_, ?_, ?_, fun z h1 h2 h3 h4 h5 h6 => by
            rw [hpres' z h1 h2 h3 h4 h5 h6]
            simp [b7, b6, b5, b4, b3, b2, b1, Env.set_ne _ _ h1, Env.set_ne _ _ h2, Env.set_ne _ _ h3,
              Env.set_ne _ _ h4, Env.set_ne _ _ h5, Env.set_ne _ _ h6]⟩
        · rw [hU', hdrop1, hdrop2]; simp only [List.foldr_cons]; omega
        · rw [hS', hdrop1]; simp only [List.sum_cons]; omega
        · rw [hV']
          by_cases hcond : accV = 1 ∧ ∀ j : Fin n, i ≤ j.val → 0 < w j
          · have hwi_pos : 0 < wi := hcond.2 ⟨i, hi_lt⟩ le_rfl
            have h1 : accV' = 1 := by simp [accV', Nat.ne_of_gt hwi_pos, hcond.1]
            have h2 : ∀ j : Fin n, i + 1 ≤ j.val → 0 < w j := fun j hj => hcond.2 j (by omega)
            rw [if_pos ⟨h1, h2⟩, if_pos hcond]
          · rw [if_neg hcond, if_neg]
            rintro ⟨hacc', hall'⟩
            apply hcond
            have hwi_nz : wi ≠ 0 := by intro h0; simp [accV', h0] at hacc'
            have hacc1 : accV = 1 := by simpa [accV', hwi_nz] using hacc'
            refine ⟨hacc1, fun j hj => ?_⟩
            by_cases hji : j.val = i
            · have : j = ⟨i, hi_lt⟩ := Fin.ext hji; rw [this]; exact Nat.pos_of_ne_zero hwi_nz
            · exact hall' j (by omega)
    obtain ⟨evV, kV, sV, hkV, hVU, hVS, hVV, hpV⟩ := hVLoop 0 eu7 u0 0 1 (Nat.zero_le _)
      (Or.inr rfl) hu0_le (by simp)
      (by simp [eu7, eu6, eu5, eu4, eu3, eu2, eu1, eH, hN])
      (by simp [eu7, eu6, eu5, eu4, eu3, eu2, eu1, eH, hPi])
      (by simp [eu7, eu6, eu5, eu4, eu3, eu2, eu1, eH, hCV])
      (by simp [eu7]) (by simp [eu7, eu6, eu5]) (by simp [eu7, eu6]) (by simp [eu7, eu6, eu5, eu4, eu3, eu2, eu1, hE1_V])
    simp only [List.drop_zero, Nat.sub_zero, Nat.zero_add, true_and, Nat.zero_le, forall_const] at hkV hVU hVS hVV
    have hpiSum_eq : piList.sum = ∑ v : Fin n, w v := by
      simp [piList, List.sum_ofFn]
    rw [hpiSum_eq] at hVS
    let uV := max u0 (max (piList.foldr max 0) (cVList.foldr max 0))
    have huV_le : uV ≤ 2 * M := by dsimp only [uV, piList, cVList]; omega
    let evV0 := evV.set nIdx 0
    have sIdx0 : Exec [] W (.setVar nIdx (.lit 0)) ⟨evV, hp, rest, out⟩ ⟨evV0, hp, rest, out⟩ 1 :=
      .setVar _ (by simp [evalExpr, show 0 < W by omega])
    have hpV_from_eH : ∀ z, z ≠ nValid → z ≠ nU → z ≠ nPiTot → z ≠ nIdx → z ≠ nTmp → z ≠ nVal → evV z = ev0 z := by
      intro z h1 h2 h3 h4 h5 h6
      rw [hpV z h1 h2 h3 h4 h5 h6]
      simp [eu7, eu6, eu5, eu4, eu3, eu2, eu1, eH, Env.set_ne _ _ h1, Env.set_ne _ _ h2,
        Env.set_ne _ _ h3, Env.set_ne _ _ h4, Env.set_ne _ _ h5]
    -- Edge loop: computes `nU = nativeU ε.den ...` and checks arc capacities
    have hELoop : ∀ (i : ℕ) (ev : Env) (accU accV : ℕ),
        i ≤ m → accV = 0 ∨ accV = 1 → accU ≤ 2 * M →
        ev nM = m → ev nEpA = 0 → ev nCVA = 2 → ev nCEA = 3 →
        ev nIdx = i → ev nU = accU → ev nValid = accV →
        ∃ ev' steps,
          Exec [] W (.whileLoop (.bin .less (.var nIdx) (.var nM))
            (.seq (.load nVal (.var nCEA) (.var nIdx))
              (.seq (.setVar nPos (.bin .add (.bin .add (.var nIdx) (.var nIdx)) (.lit 1)))
                (.seq (.load nHead (.var nEpA) (.var nPos))
                  (.seq (.load nTmp (.var nCVA) (.var nHead))
                    (.seq (.ifThenElse (.bin .and (.bin .eq (.var nVal) (.lit 0)) (.bin .eq (.var nTmp) (.lit 0)))
                          (.setVar nValid (.lit 0)) .skip)
                      (.seq (maxSet nU nVal)
                        (.setVar nIdx (.bin .add (.var nIdx) (.lit 1))))))))))
            ⟨ev, hp, rest, out⟩ ⟨ev', hp, rest, out⟩ steps ∧
          steps ≤ 11 * (m - i) + 1 ∧
          ev' nU = max accU ((cEList.drop i).foldr max 0) ∧
          ev' nValid = (if accV = 1 ∧ ∀ j : Fin m, i ≤ j.val →
            (cE ⟨j, hEu ▸ Set.mem_univ j⟩).isSome ∨ (cV (G.endpoints ⟨j, hEu ▸ Set.mem_univ j⟩).2).isSome
            then 1 else 0) ∧
          (∀ z, z ≠ nValid → z ≠ nU → z ≠ nIdx → z ≠ nPos → z ≠ nTmp → z ≠ nVal → z ≠ nHead → ev' z = ev z) := by
      intro i
      induction hrem : m - i generalizing i with
      | zero =>
        intro ev accU accV hi hV01 hUle hMe _ _ _ hie hUe hVe
        have hi' : i = m := by omega
        have hd : cEList.drop i = [] := List.drop_eq_nil_iff.mpr (by rw [hcEList_eq]; simp [hi'])
        refine ⟨ev, 1, .whileFalse (by simp [evalExpr, evalBinOp, hie, hMe, hi', show m < W by omega, h1W]),
          by omega, by simp [hUe, hd], ?_, fun _ _ _ _ _ _ _ _ => rfl⟩
        rcases hV01 with rfl | rfl
        · simp [hVe]
        · have hall : ∀ j : Fin m, i ≤ j.val →
            (cE ⟨j, hEu ▸ Set.mem_univ j⟩).isSome ∨ (cV (G.endpoints ⟨j, hEu ▸ Set.mem_univ j⟩).2).isSome :=
            fun j hj => by omega
          rw [hVe, if_pos ⟨rfl, hall⟩]
      | succ d ih =>
        intro ev accU accV hi hV01 hUle hMe hEpe hCVe hCEe hie hUe hVe
        have hi_lt : i < m := by omega
        have hc : evalExpr W ev (.bin .less (.var nIdx) (.var nM)) = some 1 := by
          simp [evalExpr, evalBinOp, hie, hMe, show i < W by omega, show m < W by omega, h1W, hi_lt]
        let eFin : G.edgeSet := ⟨⟨i, hi_lt⟩, hEu ▸ Set.mem_univ _⟩
        let cei := (cE eFin).getD 0
        let hdV := (G.endpoints eFin).2
        let cvh := (cV hdV).getD 0
        have hcei_le : cei ≤ M := hce_le eFin
        have hcvh_le : cvh ≤ M := hcv_le hdV
        let b1 := ev.set nVal cei
        let b2 := b1.set nPos (i + i + 1)
        let b3 := b2.set nHead hdV.val
        let b4 := b3.set nTmp cvh
        let accV' := if cei = 0 ∧ cvh = 0 then 0 else accV
        let b5 := b4.set nValid accV'
        let b6 := b5.set nU (max accU cei)
        let b7 := b6.set nIdx (i + 1)
        have t1 : Exec [] W (.load nVal (.var nCEA) (.var nIdx)) ⟨ev, hp, rest, out⟩ ⟨b1, hp, rest, out⟩ 1 := by
          have hg : cEList.toArray[i]'(by simp [hcEList_eq, hi_lt]) = cei := by
            change cEList[i]'(by rw [hcEList_eq]; simp [hi_lt]) = cei
            simp [hcEList_eq, cei, eFin]
          have h := Exec.load (procs := []) (W := W) (dst := nVal) (blkE := .var nCEA) (idxE := .var nIdx)
            (b := 3) (idx := i) (a := cEList.toArray) ⟨ev, hp, rest, out⟩
            (by simp [evalExpr, hCEe, show 3 < W by omega]) (by simp [evalExpr, hie, show i < W by omega])
            (by simp [hp]) (by simp [hcEList_eq, hi_lt])
            (by rw [hg]; exact lt_of_le_of_lt hcei_le (by omega))
          simpa [b1, hg] using h
        have t2 : Exec [] W (.setVar nPos (.bin .add (.bin .add (.var nIdx) (.var nIdx)) (.lit 1)))
            ⟨b1, hp, rest, out⟩ ⟨b2, hp, rest, out⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, b1, hie, h1W, show i < W by omega,
            show i + i < W by omega, show i + i + 1 < W by omega])
        have t3 : Exec [] W (.load nHead (.var nEpA) (.var nPos)) ⟨b2, hp, rest, out⟩ ⟨b3, hp, rest, out⟩ 1 := by
          have hg : epFlat.toArray[i + i + 1]'(by simp [hepFlat_len]; omega) = hdV.val := by
            change epFlat[i + i + 1]'(by omega) = hdV.val
            have hidx : i + i + 1 = 2 * i + 1 := by omega
            convert hepFlat_get i hi_lt using 2
          have h := Exec.load (procs := []) (W := W) (dst := nHead) (blkE := .var nEpA) (idxE := .var nPos)
            (b := 0) (idx := i + i + 1) (a := epFlat.toArray) ⟨b2, hp, rest, out⟩
            (by simp [evalExpr, b2, b1, hEpe, show 0 < W by omega])
            (by simp [evalExpr, b2, show i + i + 1 < W by omega])
            (by simp [hp]) (by simp [hepFlat_len]; omega)
            (by rw [hg]; exact lt_of_lt_of_le hdV.isLt (by omega))
          simpa [b3, hg] using h
        have t4 : Exec [] W (.load nTmp (.var nCVA) (.var nHead)) ⟨b3, hp, rest, out⟩ ⟨b4, hp, rest, out⟩ 1 := by
          have h := Exec.load (procs := []) (W := W) (dst := nTmp) (blkE := .var nCVA) (idxE := .var nHead)
            (b := 2) (idx := hdV.val) (a := cVList.toArray) ⟨b3, hp, rest, out⟩
            (by simp [evalExpr, b3, b2, b1, hCVe, h2W])
            (by simp [evalExpr, b3, show hdV.val < W by have := hdV.isLt; omega])
            (by simp [hp]) (by simp [cVList, hdV.isLt])
            (by simp [cVList, hdV.isLt]; exact lt_of_le_of_lt hcvh_le (by omega))
          simpa [b4, cVList, cvh] using h
        have t5 : Exec [] W (.ifThenElse (.bin .and (.bin .eq (.var nVal) (.lit 0)) (.bin .eq (.var nTmp) (.lit 0)))
              (.setVar nValid (.lit 0)) .skip) ⟨b4, hp, rest, out⟩ ⟨b5, hp, rest, out⟩ 2 := by
          by_cases hboth : cei = 0 ∧ cvh = 0
          · have hc' : evalExpr W b4 (.bin .and (.bin .eq (.var nVal) (.lit 0)) (.bin .eq (.var nTmp) (.lit 0))) = some 1 := by
              simp [evalExpr, evalBinOp, b4, b3, b2, b1, hboth.1, hboth.2, show 0 < W by omega, h1W]
            have hs : Exec [] W (.setVar nValid (.lit 0)) ⟨b4, hp, rest, out⟩ ⟨b5, hp, rest, out⟩ 1 := by
              have h := Exec.setVar (procs := []) (W := W) (x := nValid) (e := .lit 0) (v := 0)
                ⟨b4, hp, rest, out⟩ (by simp [evalExpr, show 0 < W by omega])
              simpa [b5, accV', hboth] using h
            exact .ifTrue (v := 1) hc' (by decide) hs
          · have hc' : evalExpr W b4 (.bin .and (.bin .eq (.var nVal) (.lit 0)) (.bin .eq (.var nTmp) (.lit 0))) = some 0 := by
              simp only [evalExpr, evalBinOp, b4, b3, b2, b1, show cei < W by omega, show cvh < W by omega,
                show 0 < W by omega, h1W, Env.set_self, Env.set_ne _ _ (by decide : nVal ≠ nTmp),
                Env.set_ne _ _ (by decide : nVal ≠ nHead), Env.set_ne _ _ (by decide : nVal ≠ nPos),
                ↓reduceIte, Option.bind_some]
              by_cases h1 : cei = 0
              · have h2 : cvh ≠ 0 := fun h2 => hboth ⟨h1, h2⟩
                simp [h1, h2, h1W, show 0 < W by omega]
              · simp [h1, h1W, show 0 < W by omega]
            have hb5_eq : b5 = b4 := by
              funext z; by_cases hz : z = nValid
              · subst hz; simp [b5, b4, b3, b2, b1, accV', hboth, hVe]
              · simp [b5, Env.set_ne _ _ hz]
            rw [hb5_eq]
            exact .ifFalse hc' (.skip _)
        have t6 : Exec [] W (maxSet nU nVal) ⟨b5, hp, rest, out⟩ ⟨b6, hp, rest, out⟩ 2 := by
          simpa [b6] using maxSet_exec (W := W) (a := accU) (b := cei) (aV := nU) (bV := nVal)
            (st := ⟨b5, hp, rest, out⟩) h1W (by simp [b5, b4, b3, b2, b1, hUe]) (by simp [b5, b4, b3, b2, b1])
            (by omega) (by omega)
        have t7 : Exec [] W (.setVar nIdx (.bin .add (.var nIdx) (.lit 1)))
            ⟨b6, hp, rest, out⟩ ⟨b7, hp, rest, out⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, b6, b5, b4, b3, b2, b1, hie,
            show i < W by omega, h1W, show i + 1 < W by omega])
        obtain ⟨ev', k', hrec, hk', hU', hV', hpres'⟩ := ih (i + 1) (by omega) b7 (max accU cei) accV' (by omega)
          (by dsimp only [accV']; split_ifs <;> [exact Or.inl rfl; exact hV01]) (by omega)
          (by simp [b7, b6, b5, b4, b3, b2, b1, hMe])
          (by simp [b7, b6, b5, b4, b3, b2, b1, hEpe])
          (by simp [b7, b6, b5, b4, b3, b2, b1, hCVe])
          (by simp [b7, b6, b5, b4, b3, b2, b1, hCEe])
          (by simp [b7]) (by simp [b7, b6]) (by simp [b7, b6, b5])
        have hdrop : cEList.drop i = cei :: cEList.drop (i + 1) := by
          conv_lhs => rw [hcEList_eq, List.drop_eq_getElem_cons (by simp [hi_lt])]
          simp [hcEList_eq, cei, eFin]
        have hsome_iff : (¬ (cei = 0 ∧ cvh = 0)) ↔ ((cE eFin).isSome ∨ (cV hdV).isSome) := by
          cases hce : cE eFin with
          | none =>
            cases hcv : cV hdV with
            | none => simp [cei, cvh, hce, hcv]
            | some k => have hk := hcV_pos hdV k hcv; simp [cei, cvh, hce, hcv]; omega
          | some k =>
            have hk := hcE_pos eFin k hce; simp [cei, hce]; omega
        refine ⟨ev', _, .whileTrue (v := 1) hc (by decide)
          (.seq t1 (.seq t2 (.seq t3 (.seq t4 (.seq t5 (.seq t6 t7)))))) hrec,
          by omega, ?_, ?_, fun z h1 h2 h3 h4 h5 h6 h7 => by
            rw [hpres' z h1 h2 h3 h4 h5 h6 h7]
            simp [b7, b6, b5, b4, b3, b2, b1, Env.set_ne _ _ h1, Env.set_ne _ _ h2, Env.set_ne _ _ h3,
              Env.set_ne _ _ h4, Env.set_ne _ _ h5, Env.set_ne _ _ h6, Env.set_ne _ _ h7]⟩
        · rw [hU', hdrop]; simp only [List.foldr_cons]; omega
        · rw [hV']
          by_cases hcond : accV = 1 ∧ ∀ j : Fin m, i ≤ j.val →
              (cE ⟨j, hEu ▸ Set.mem_univ j⟩).isSome ∨ (cV (G.endpoints ⟨j, hEu ▸ Set.mem_univ j⟩).2).isSome
          · have hnb : ¬ (cei = 0 ∧ cvh = 0) := hsome_iff.mpr (hcond.2 ⟨i, hi_lt⟩ le_rfl)
            have h1 : accV' = 1 := by simp [accV', hnb, hcond.1]
            have h2 : ∀ j : Fin m, i + 1 ≤ j.val → _ := fun j hj => hcond.2 j (by omega)
            rw [if_pos ⟨h1, h2⟩, if_pos hcond]
          · rw [if_neg hcond, if_neg]
            rintro ⟨hacc', hall'⟩
            apply hcond
            have hnb : ¬ (cei = 0 ∧ cvh = 0) := by intro h0; simp [accV', h0] at hacc'
            have hacc1 : accV = 1 := by simpa [accV', hnb] using hacc'
            refine ⟨hacc1, fun j hj => ?_⟩
            by_cases hji : j.val = i
            · have : j = ⟨i, hi_lt⟩ := Fin.ext hji; rw [this]; exact hsome_iff.mp hnb
            · exact hall' j (by omega)
    obtain ⟨evE, kE, sE, hkE, hEU, hEV, hpE⟩ := hELoop 0 evV0 uV (evV nValid) (Nat.zero_le _)
      (by rw [hVV]; split_ifs <;> simp) huV_le
      (by simp [evV0, hpV_from_eH nM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hM])
      (by simp [evV0, hpV_from_eH nEpA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hEp])
      (by simp [evV0, hpV_from_eH nCVA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hCV])
      (by simp [evV0, hpV_from_eH nCEA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hCE])
      (by simp [evV0]) (by simp [evV0, hVU, uV]) (by simp [evV0])
    simp only [List.drop_zero, Nat.sub_zero, Nat.zero_le, forall_const] at hkE hEU hEV
    have hEU_native : evE nU = nativeU ε.den G w cV cE κ δ := by
      rw [hEU]; dsimp only [uV, u0, u0c, u0b, u0a, nativeU, piList, cVList, cEList]; omega
    have hEV_iff : evE nValid =
        (if (∀ v, 0 < w v) ∧ (∀ e : G.edgeSet, (cE e).isSome ∨ (cV (G.endpoints e).2).isSome) then 1 else 0) := by
      rw [hEV, hVV]
      have harc_eq : (∀ j : Fin m, (cE ⟨j, hEu ▸ Set.mem_univ j⟩).isSome ∨ (cV (G.endpoints ⟨j, hEu ▸ Set.mem_univ j⟩).2).isSome) ↔
          (∀ e : G.edgeSet, (cE e).isSome ∨ (cV (G.endpoints e).2).isSome) :=
        ⟨fun h e => h e.1, fun h j => h ⟨j, hEu ▸ Set.mem_univ j⟩⟩
      by_cases h1 : ∀ v, 0 < w v <;> by_cases h2 : ∀ e : G.edgeSet, (cE e).isSome ∨ (cV (G.endpoints e).2).isSome <;>
        simp [h1, h2, harc_eq]
    have hpE_from_ev0 : ∀ z, z ≠ nValid → z ≠ nU → z ≠ nPiTot → z ≠ nIdx → z ≠ nPos → z ≠ nTmp → z ≠ nVal → z ≠ nHead →
        evE z = ev0 z := by
      intro z h1 h2 h3 h4 h5 h6 h7 h8
      rw [hpE z h1 h2 h4 h5 h6 h7 h8]; simp only [evV0, Env.set_ne _ _ h4]
      exact hpV_from_eH z h1 h2 h3 h4 h6 h7
    have hE_PiTot : evE nPiTot = ∑ v : Fin n, w v := by
      rw [hpE nPiTot (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp [evV0, hVS]
    have hE_KN : evE nKN = optRatNum κ := (hpE_from_ev0 nKN (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans hKN
    have hE_KD : evE nKD = optRatDen κ := (hpE_from_ev0 nKD (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans hKD
    -- Kappa feasibility branch
    have hKStep : ∃ evK kK,
        Exec [] W (.ifThenElse (.bin .and (.var nValid) (.bin .less (.lit 0) (.var nKN)))
          (.seq (.ifThenElse (.bin .less (.var nKN) (.var nKD)) (.setVar nValid (.lit 0)) .skip)
            (.seq (.setVar nIdx (.lit 0))
              (.whileLoop (.bin .less (.var nIdx) (.var nN))
                (.seq (.load nVal (.var nPiA) (.var nIdx))
                  (.seq (.ifThenElse (.bin .less (.bin .mul (.var nPiTot) (.var nKN))
                          (.bin .mul (.var nVal) (.bin .add (.var nKN) (.var nKD))))
                        (.setVar nValid (.lit 0)) .skip)
                    (.setVar nIdx (.bin .add (.var nIdx) (.lit 1))))))))
          .skip)
          ⟨evE, hp, rest, out⟩ ⟨evK, hp, rest, out⟩ kK ∧
        kK ≤ 6 * n + 8 ∧
        evK nValid = (if NativeValidCut G w cV cE κ δ ∧ 0 < ε ∧ ε ≤ 1 then 1 else 0) ∧
        evK nU = nativeU ε.den G w cV cE κ δ ∧
        (∀ z, z ≠ nValid → z ≠ nIdx → z ≠ nVal → evK z = evE z) := by
      by_cases hkc : evE nValid = 1 ∧ 0 < optRatNum κ
      · rcases hkc with ⟨hEV1, hKNpos⟩
        have hEV_ok : (∀ v, 0 < w v) ∧ (∀ e : G.edgeSet, (cE e).isSome ∨ (cV (G.endpoints e).2).isSome) := by
          rw [hEV_iff] at hEV1; by_contra h; rw [if_neg h] at hEV1; cases hEV1
        cases hκ : κ with
        | none => simp [optRatNum, hκ] at hKNpos
        | some q =>
          have hqpos : 0 < q := hκ_pos q hκ
          have hqkn : optRatNum κ = q.num.natAbs := by simp [optRatNum, hκ]
          have hqkd : optRatDen κ = q.den := by simp [optRatDen, hκ]
          have hkc_eval : evalExpr W evE (.bin .and (.var nValid) (.bin .less (.lit 0) (.var nKN))) = some 1 := by
            simp [evalExpr, evalBinOp, hEV1, hE_KN, hKNpos, h1W, show 0 < W by omega, show optRatNum κ < W by omega]
          let vK0 := if q.num.natAbs < q.den then 0 else 1
          let evK1 := evE.set nValid vK0
          let evK2 := evK1.set nIdx 0
          have sK1 : Exec [] W (.ifThenElse (.bin .less (.var nKN) (.var nKD)) (.setVar nValid (.lit 0)) .skip)
              ⟨evE, hp, rest, out⟩ ⟨evK1, hp, rest, out⟩ 2 := by
            by_cases hlt : q.num.natAbs < q.den
            · have hs : Exec [] W (.setVar nValid (.lit 0)) ⟨evE, hp, rest, out⟩ ⟨evK1, hp, rest, out⟩ 1 := by
                have h := Exec.setVar (procs := []) (W := W) (x := nValid) (e := .lit 0) (v := 0)
                  ⟨evE, hp, rest, out⟩ (by simp [evalExpr, show 0 < W by omega])
                simpa [evK1, vK0, hlt] using h
              exact .ifTrue (v := 1) (by simp [evalExpr, evalBinOp, hE_KN, hE_KD, hqkn, hqkd, hlt, h1W,
                show q.num.natAbs < W by omega, show q.den < W by omega]) (by decide) hs
            · have heq : evK1 = evE := by
                funext z; by_cases hz : z = nValid
                · subst hz; simp [evK1, vK0, hlt, hEV1]
                · simp [evK1, Env.set_ne _ _ hz]
              rw [heq]
              exact .ifFalse (by simp [evalExpr, evalBinOp, hE_KN, hE_KD, hqkn, hqkd, hlt, h1W,
                show q.num.natAbs < W by omega, show q.den < W by omega]) (.skip _)
          have sK2 : Exec [] W (.setVar nIdx (.lit 0)) ⟨evK1, hp, rest, out⟩ ⟨evK2, hp, rest, out⟩ 1 :=
            .setVar _ (by simp [evalExpr, show 0 < W by omega])
          have htot_le : (∑ v : Fin n, w v) ≤ n * M := by
            calc ∑ v : Fin n, w v ≤ ∑ _v : Fin n, M := Finset.sum_le_sum fun v _ => hw_le v
              _ = n * M := by simp
          have htot_kn_W : (∑ v : Fin n, w v) * q.num.natAbs < W := by
            have h1 : (∑ v : Fin n, w v) * q.num.natAbs ≤ (M + 4) ^ 3 := by
              calc (∑ v : Fin n, w v) * q.num.natAbs ≤ (n * M) * q.num.natAbs := Nat.mul_le_mul_right _ htot_le
                _ ≤ (M + 4) * (M + 4) * (M + 4) := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by rw [← hqkn]; omega)
                _ = (M + 4) ^ 3 := by ring
            omega
          have hKLoop : ∀ (i : ℕ) (ev : Env) (accV : ℕ),
              i ≤ n → accV = 0 ∨ accV = 1 →
              ev nN = n → ev nPiA = 1 → ev nPiTot = ∑ v : Fin n, w v →
              ev nKN = q.num.natAbs → ev nKD = q.den → ev nIdx = i → ev nValid = accV →
              ∃ ev' steps,
                Exec [] W (.whileLoop (.bin .less (.var nIdx) (.var nN))
                  (.seq (.load nVal (.var nPiA) (.var nIdx))
                    (.seq (.ifThenElse (.bin .less (.bin .mul (.var nPiTot) (.var nKN))
                            (.bin .mul (.var nVal) (.bin .add (.var nKN) (.var nKD))))
                          (.setVar nValid (.lit 0)) .skip)
                      (.setVar nIdx (.bin .add (.var nIdx) (.lit 1))))))
                  ⟨ev, hp, rest, out⟩ ⟨ev', hp, rest, out⟩ steps ∧
                steps ≤ 5 * (n - i) + 1 ∧
                ev' nValid = (if accV = 1 ∧ ∀ j : Fin n, i ≤ j.val →
                  w j * (q.num.natAbs + q.den) ≤ (∑ u : Fin n, w u) * q.num.natAbs then 1 else 0) ∧
                (∀ z, z ≠ nValid → z ≠ nIdx → z ≠ nVal → ev' z = ev z) := by
            intro i
            induction hrem : n - i generalizing i with
            | zero =>
              intro ev accV hi hV01 hNe _ _ _ _ hie hVe
              have hi' : i = n := by omega
              refine ⟨ev, 1, .whileFalse (by simp [evalExpr, evalBinOp, hie, hNe, hi', show n < W by omega, h1W]),
                by omega, ?_, fun _ _ _ _ => rfl⟩
              rcases hV01 with rfl | rfl
              · simp [hVe]
              · have hall : ∀ j : Fin n, i ≤ j.val →
                  w j * (q.num.natAbs + q.den) ≤ (∑ u : Fin n, w u) * q.num.natAbs := fun j hj => by omega
                rw [hVe, if_pos ⟨rfl, hall⟩]
            | succ d ih =>
              intro ev accV hi hV01 hNe hPie hSe hKNe hKDe hie hVe
              have hi_lt : i < n := by omega
              have hc : evalExpr W ev (.bin .less (.var nIdx) (.var nN)) = some 1 := by
                simp [evalExpr, evalBinOp, hie, hNe, show i < W by omega, show n < W by omega, h1W, hi_lt]
              let wi := w ⟨i, hi_lt⟩
              have hwi_le : wi ≤ M := hw_le ⟨i, hi_lt⟩
              have hsumKD_W : q.num.natAbs + q.den < W := by rw [← hqkn, ← hqkd]; omega
              have hprodW : wi * (q.num.natAbs + q.den) < W := by
                have h1 : wi * (q.num.natAbs + q.den) ≤ (M + 4) * (2 * (M + 4)) :=
                  Nat.mul_le_mul (by omega) (by rw [← hqkn, ← hqkd]; omega)
                have h2 : (M + 4) * (2 * (M + 4)) ≤ (M + 4) ^ 3 := by
                  have : 2 ≤ M + 4 := by omega
                  calc (M + 4) * (2 * (M + 4)) = 2 * (M + 4) * (M + 4) := by ring
                    _ ≤ (M + 4) * (M + 4) * (M + 4) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
                    _ = (M + 4) ^ 3 := by ring
                omega
              let b1 := ev.set nVal wi
              let accV' := if (∑ u : Fin n, w u) * q.num.natAbs < wi * (q.num.natAbs + q.den) then 0 else accV
              let b2 := b1.set nValid accV'
              let b3 := b2.set nIdx (i + 1)
              have t1 : Exec [] W (.load nVal (.var nPiA) (.var nIdx)) ⟨ev, hp, rest, out⟩ ⟨b1, hp, rest, out⟩ 1 := by
                have h := Exec.load (procs := []) (W := W) (dst := nVal) (blkE := .var nPiA) (idxE := .var nIdx)
                  (b := 1) (idx := i) (a := piList.toArray) ⟨ev, hp, rest, out⟩
                  (by simp [evalExpr, hPie, h1W]) (by simp [evalExpr, hie, show i < W by omega])
                  (by simp [hp]) (by simp [piList, hi_lt]) (by simp [piList, hi_lt]; exact lt_of_le_of_lt hwi_le (by omega))
                simpa [b1, piList, wi] using h
              have t2 : Exec [] W (.ifThenElse (.bin .less (.bin .mul (.var nPiTot) (.var nKN))
                    (.bin .mul (.var nVal) (.bin .add (.var nKN) (.var nKD)))) (.setVar nValid (.lit 0)) .skip)
                  ⟨b1, hp, rest, out⟩ ⟨b2, hp, rest, out⟩ 2 := by
                have htotW : (∑ u : Fin n, w u) < W := by
                  have : n * M ≤ (M + 4) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
                  omega
                by_cases hlt : (∑ u : Fin n, w u) * q.num.natAbs < wi * (q.num.natAbs + q.den)
                · have hs : Exec [] W (.setVar nValid (.lit 0)) ⟨b1, hp, rest, out⟩ ⟨b2, hp, rest, out⟩ 1 := by
                    have h := Exec.setVar (procs := []) (W := W) (x := nValid) (e := .lit 0) (v := 0)
                      ⟨b1, hp, rest, out⟩ (by simp [evalExpr, show 0 < W by omega])
                    simpa [b2, accV', hlt] using h
                  exact .ifTrue (v := 1) (by simp [evalExpr, evalBinOp, b1, hSe, hKNe, hKDe, htotW,
                    show q.num.natAbs < W by omega, show q.den < W by omega, show wi < W by omega,
                    hsumKD_W, htot_kn_W, hprodW, h1W, hlt]) (by decide) hs
                · have hb2_eq : b2 = b1 := by
                    funext z; by_cases hz : z = nValid
                    · subst hz; simp [b2, b1, accV', hlt, hVe]
                    · simp [b2, Env.set_ne _ _ hz]
                  rw [hb2_eq]
                  exact .ifFalse (by simp [evalExpr, evalBinOp, b1, hSe, hKNe, hKDe, htotW,
                    show q.num.natAbs < W by omega, show q.den < W by omega, show wi < W by omega,
                    hsumKD_W, htot_kn_W, hprodW, h1W, hlt]) (.skip _)
              have t3 : Exec [] W (.setVar nIdx (.bin .add (.var nIdx) (.lit 1)))
                  ⟨b2, hp, rest, out⟩ ⟨b3, hp, rest, out⟩ 1 :=
                .setVar _ (by simp [evalExpr, evalBinOp, b2, b1, hie, show i < W by omega, h1W, show i + 1 < W by omega])
              obtain ⟨ev', k', hrec, hk', hV', hpres'⟩ := ih (i + 1) (by omega) b3 accV' (by omega)
                (by dsimp only [accV']; split_ifs <;> [exact Or.inl rfl; exact hV01])
                (by simp [b3, b2, b1, hNe]) (by simp [b3, b2, b1, hPie])
                (by simp [b3, b2, b1, hSe]) (by simp [b3, b2, b1, hKNe]) (by simp [b3, b2, b1, hKDe])
                (by simp [b3]) (by simp [b3, b2])
              refine ⟨ev', _, .whileTrue (v := 1) hc (by decide) (.seq t1 (.seq t2 t3)) hrec,
                by omega, ?_, fun z h1 h2 h3 => by
                  rw [hpres' z h1 h2 h3]; simp [b3, b2, b1, Env.set_ne _ _ h1, Env.set_ne _ _ h2, Env.set_ne _ _ h3]⟩
              rw [hV']
              by_cases hcond : accV = 1 ∧ ∀ j : Fin n, i ≤ j.val →
                  w j * (q.num.natAbs + q.den) ≤ (∑ u : Fin n, w u) * q.num.natAbs
              · have hle_i : wi * (q.num.natAbs + q.den) ≤ (∑ u : Fin n, w u) * q.num.natAbs :=
                  hcond.2 ⟨i, hi_lt⟩ le_rfl
                have h1 : accV' = 1 := by simp [accV', Nat.not_lt.mpr hle_i, hcond.1]
                have h2 : ∀ j : Fin n, i + 1 ≤ j.val → _ := fun j hj => hcond.2 j (by omega)
                rw [if_pos ⟨h1, h2⟩, if_pos hcond]
              · rw [if_neg hcond, if_neg]
                rintro ⟨hacc', hall'⟩
                apply hcond
                have hle_i : wi * (q.num.natAbs + q.den) ≤ (∑ u : Fin n, w u) * q.num.natAbs := by
                  by_contra hlt; simp [accV', not_le.mp hlt] at hacc'
                have hacc1 : accV = 1 := by simpa [accV', Nat.not_lt.mpr hle_i] using hacc'
                refine ⟨hacc1, fun j hj => ?_⟩
                by_cases hji : j.val = i
                · have : j = ⟨i, hi_lt⟩ := Fin.ext hji; rw [this]; exact hle_i
                · exact hall' j (by omega)
          obtain ⟨evK, kKL, sKL, hkKL, hKV, hpKL⟩ := hKLoop 0 evK2 vK0 (Nat.zero_le _)
            (by dsimp only [vK0]; split_ifs <;> simp)
            (by simp [evK2, evK1, hpE_from_ev0 nN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hN])
            (by simp [evK2, evK1, hpE_from_ev0 nPiA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hPi])
            (by simp [evK2, evK1, hE_PiTot]) (by simp [evK2, evK1, hE_KN, hqkn]) (by simp [evK2, evK1, hE_KD, hqkd])
            (by simp [evK2]) (by simp [evK2, evK1])
          simp only [Nat.sub_zero, Nat.zero_le, forall_const] at hkKL hKV
          have htot_pos : 0 < ∑ u : Fin n, w u := by
            have h0 : 0 < n := by omega
            have hle := Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, h0⟩ : Fin n))
            have := hEV_ok.1 ⟨0, h0⟩; omega
          have hfeas_iff : ∀ v : Fin n,
              (w v : ℝ) / (∑ u : Fin n, (w u : ℝ)) ≤ (q : ℝ) / (1 + (q : ℝ)) ↔
              w v * (q.num.natAbs + q.den) ≤ (∑ u : Fin n, w u) * q.num.natAbs := fun v => by
            have hqR := rat_cast_eq_natAbs_div hqpos
            have hna1 : 1 ≤ q.num.natAbs := by omega
            have hna_pos : (0 : ℝ) < (q.num.natAbs : ℝ) := by exact_mod_cast hna1
            have hqd_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.den_pos
            have hrhs : (q : ℝ) / (1 + (q : ℝ)) = 1 / (1 + (q.den : ℝ) / (q.num.natAbs : ℝ)) := by
              rw [hqR]; field_simp [ne_of_gt hna_pos, ne_of_gt hqd_pos]; ring
            rw [hrhs]
            exact kappa_feasible_iff_nat q.den_pos hna1 htot_pos v
          have hq1_iff : 1 ≤ q ↔ q.den ≤ q.num.natAbs := by
            rw [rat_ge_one_iff]
            have hnum_pos : 0 < q.num := Rat.num_pos.mpr hqpos
            have hns : ¬ q.num < 0 := by omega
            have hna1 : 1 ≤ q.num.natAbs := by omega
            simp [hns, hna1]
          have hNV_iff : (NativeValidCut G w cV cE κ δ ∧ 0 < ε ∧ ε ≤ 1) ↔
              (vK0 = 1 ∧ ∀ j : Fin n, w j * (q.num.natAbs + q.den) ≤ (∑ u : Fin n, w u) * q.num.natAbs) := by
            constructor
            · rintro ⟨⟨_, _, _, _, _, _, _, hkap, _, _⟩, _, _⟩
              obtain ⟨hq1, hf⟩ := hkap q hκ
              have hge : q.den ≤ q.num.natAbs := hq1_iff.mp hq1
              exact ⟨by simp [vK0, Nat.not_lt.mpr hge], fun j => (hfeas_iff j).mp (hf j)⟩
            · rintro ⟨hv1, hall⟩
              have hge : q.den ≤ q.num.natAbs := by
                by_contra hlt; simp [vK0, not_le.mp hlt] at hv1
              refine ⟨⟨hVu, hEu, hn2, hEV_ok.1, hcV_pos, hcE_pos, hEV_ok.2, ?_, hδ_ok.1, hδ_ok.2⟩, hε_ok.1, hε_ok.2⟩
              intro q' hq'; rw [hκ] at hq'; injection hq' with hqq; subst hqq
              exact ⟨hq1_iff.mpr hge, fun v => (hfeas_iff v).mpr (hall v)⟩
          refine ⟨evK, _, .ifTrue (v := 1) hkc_eval (by decide) (.seq sK1 (.seq sK2 sKL)), by omega, ?_, ?_,
            fun z h1 h2 h3 => by rw [hpKL z h1 h2 h3]; simp [evK2, evK1, Env.set_ne _ _ h1, Env.set_ne _ _ h2]⟩
          · rw [hKV]; rw [← hκ]
            by_cases hP : NativeValidCut G w cV cE κ δ ∧ 0 < ε ∧ ε ≤ 1
            · rw [if_pos hP, if_pos (hNV_iff.mp hP)]
            · rw [if_neg hP, if_neg (mt hNV_iff.mpr hP)]
          · rw [hpKL nU (by decide) (by decide) (by decide)]; simp [evK2, evK1, hEU_native, hκ]
      · have hkc_eval : evalExpr W evE (.bin .and (.var nValid) (.bin .less (.lit 0) (.var nKN))) = some 0 := by
          have hEV01 : evE nValid = 0 ∨ evE nValid = 1 := by rw [hEV_iff]; split_ifs <;> simp
          simp only [evalExpr, evalBinOp, hE_KN, show optRatNum κ < W by omega, show 0 < W by omega, h1W,
            show evE nValid < W by rcases hEV01 with h | h <;> omega, ↓reduceIte, Option.bind_some]
          rcases hEV01 with h0 | h1
          · simp [h0, h1W, show 0 < W by omega]
          · have hkn0 : ¬ 0 < optRatNum κ := fun h => hkc ⟨h1, h⟩
            simp [h1, hkn0, h1W, show 0 < W by omega]
        refine ⟨evE, 2, .ifFalse hkc_eval (.skip _), by omega, ?_, hEU_native, fun _ _ _ _ => rfl⟩
        rw [hEV_iff]
        by_cases hEV_ok : (∀ v, 0 < w v) ∧ (∀ e : G.edgeSet, (cE e).isSome ∨ (cV (G.endpoints e).2).isSome)
        · have hkn0 : optRatNum κ = 0 := by
            have h1 : evE nValid = 1 := by rw [hEV_iff, if_pos hEV_ok]
            by_contra hne; exact hkc ⟨h1, Nat.pos_of_ne_zero hne⟩
          have hκ_none : κ = none := by
            cases hκ : κ with
            | none => rfl
            | some q =>
              have hqpos := hκ_pos q hκ
              simp [optRatNum, hκ] at hkn0
              rw [hkn0] at hqpos
              exact (lt_irrefl 0 hqpos).elim
          have hNV : NativeValidCut G w cV cE κ δ ∧ 0 < ε ∧ ε ≤ 1 :=
            ⟨⟨hVu, hEu, hn2, hEV_ok.1, hcV_pos, hcE_pos, hEV_ok.2,
              (fun (q : ℚ) (hq : κ = some q) => by rw [hκ_none] at hq; cases hq), hδ_ok.1, hδ_ok.2⟩,
              hε_ok.1, hε_ok.2⟩
          rw [if_pos hEV_ok, if_pos hNV]
        · have hNNV : ¬ (NativeValidCut G w cV cE κ δ ∧ 0 < ε ∧ ε ≤ 1) := by
            rintro ⟨⟨_, _, _, hw', _, _, harc', _, _, _⟩, _, _⟩; exact hEV_ok ⟨hw', harc'⟩
          rw [if_neg hEV_ok, if_neg hNNV]
    obtain ⟨evK, kK, sK, hkK, hKV, hKU, hpK⟩ := hKStep
    refine ⟨evK, _, .seq sH (.ifTrue (v := 1) (by simp [evalExpr, hE1_V, h1W]) (by decide)
      (.seq su1 (.seq su2 (.seq su3 (.seq su4 (.seq su5 (.seq su6 (.seq su7 (.seq sV (.seq sIdx0 (.seq sE sK))))))))))),
      by rw [if_pos ⟨hVu, hEu⟩]; omega, hKV, fun _ => hKU, fun z h1 h2 h3 h4 h5 h6 h7 h8 => by
        rw [hpK z h1 h4 h7]; exact hpE_from_ev0 z h1 h2 h3 h4 h5 h6 h7 h8⟩
  · have hNValid : ¬ (NativeValidCut G w cV cE κ δ ∧ 0 < ε ∧ ε ≤ 1) := by
      rintro ⟨⟨hVu, hEu, hn2, _, hcV, hcE, _, hkap, hδ0, hδ1⟩, hε0, hε1⟩
      apply hhdr
      obtain ⟨hds0, hdn1, hdnle⟩ := (rat_unit_iff δ).mp ⟨hδ0, hδ1⟩
      obtain ⟨hes0, hen1, henle⟩ := (rat_unit_iff ε).mp ⟨hε0, hε1⟩
      refine ⟨(set_eq_univ_iff_card_eq _).mp hVu, (set_eq_univ_iff_card_eq _).mp hEu, ?_,
        hn2, hds0, hdn1, hdnle, hes0, hen1, henle⟩
      rw [hZF]; rw [if_neg]
      rintro (⟨v, hv⟩ | ⟨e, he⟩ | ⟨q, hq, hqle⟩)
      · exact absurd (hcV v 0 hv) (by omega)
      · exact absurd (hcE e 0 he) (by omega)
      · have hq1 := (hkap q hq).1; linarith
    have hE0 : eH nValid = 0 := by simp [eH, hhdr]
    refine ⟨eH, _, .seq sH (.ifFalse (by simp [evalExpr, hE0, show 0 < W by omega]) (.skip _)),
      by by_cases hVE : G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ <;> simp [hVE] <;> omega,
      by simp [hE0, hNValid], (fun h => by rw [hE0] at h; cases h),
      fun z h1 _ _ _ _ _ _ _ => Env.set_ne _ _ h1⟩

/-! ## 5. Scaled table emitter (`emitScaledTablesStmt`) -/

/-- Emit `[m] ++ arcTable(cE * S) ++ [n] ++ vertTable(cV * S)` matching `code_cutSections` / `code_optSections`. -/
def emitScaledTablesStmt : Stmt :=
  .seq (.writeOut (.var nM))
    (.seq (.setVar nIdx (.lit 0))
      (.seq (.whileLoop (.bin .less (.var nIdx) (.var nM))
        (.seq (.writeOut (.lit 3))
          (.seq (.setVar nPos (.bin .add (.var nIdx) (.var nIdx)))
            (.seq (.load nTail (.var nEpA) (.var nPos))
              (.seq (.setVar nPos (.bin .add (.var nPos) (.lit 1)))
                (.seq (.load nHead (.var nEpA) (.var nPos))
                  (.seq (.load nVal (.var nCEA) (.var nIdx))
                    (.seq (.writeOut (.var nTail))
                      (.seq (.writeOut (.var nHead))
                        (.seq (.writeOut (.bin .mul (.var nVal) (.var nDDen)))
                          (.setVar nIdx (.bin .add (.var nIdx) (.lit 1)))))))))))))
        (.seq (.writeOut (.var nN))
          (.seq (.setVar nIdx (.lit 0))
            (.whileLoop (.bin .less (.var nIdx) (.var nN))
              (.seq (.writeOut (.lit 2))
                (.seq (.load nVal (.var nPiA) (.var nIdx))
                  (.seq (.load nTmp (.var nCVA) (.var nIdx))
                    (.seq (.writeOut (.var nVal))
                      (.seq (.writeOut (.bin .mul (.var nTmp) (.var nDDen)))
                        (.setVar nIdx (.bin .add (.var nIdx) (.lit 1)))))))))))))

theorem emitScaledTablesStmt_wf (procs : List Proc) : emitScaledTablesStmt.wfCalls procs := by
  simp [emitScaledTablesStmt, Stmt.wfCalls]

set_option maxHeartbeats 1200000 in
open Classical in
theorem emitScaledTablesStmt_exec {W n m S : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (hE : G.edgeSet = Set.univ) (w : Fin n → ℕ) (cV : Fin n → Option ℕ)
    (cE : G.edgeSet → Option ℕ) (ev0 : Env) (out0 : List ℕ)
    (hW : 2 * m + n + 10 < W) (hSW : S < W)
    (hwW : ∀ v, w v < W) (hcvW : ∀ v, (cV v).getD 0 < W) (hceW : ∀ e, (cE e).getD 0 < W)
    (hcvSW : ∀ v, (cV v).getD 0 * S < W) (hceSW : ∀ e, (cE e).getD 0 * S < W)
    (hN : ev0 nN = n) (hM : ev0 nM = m) (hS : ev0 nDDen = S)
    (hEp : ev0 nEpA = 0) (hPi : ev0 nPiA = 1) (hCV : ev0 nCVA = 2) (hCE : ev0 nCEA = 3) :
    let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      let p := G.endpoints e; [p.1.val, p.2.val]).flatten
    let piList := List.ofFn w
    let cVList := List.ofFn fun v : Fin n => (cV v).getD 0
    let cEList := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (cE e).getD 0
    let hp := [epFlat.toArray, piList.toArray, cVList.toArray, cEList.toArray]
    ∃ env' steps,
      Exec [] W emitScaledTablesStmt ⟨ev0, hp, [], out0⟩
        ⟨env', hp, [], out0 ++ [m] ++
          (List.ofFn fun e : Fin m =>
            let p := G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩;
            [3, p.1.val, p.2.val, (cE ⟨e, hE ▸ Set.mem_univ e⟩).getD 0 * S]).flatten ++
          [n] ++ (List.ofFn fun v : Fin n => [2, w v, (cV v).getD 0 * S]).flatten⟩ steps ∧
      steps ≤ 12 * (n + m + 1) := by
  dsimp only
  have h1W : 1 < W := by omega
  have h2W : 2 < W := by omega
  have h3W : 3 < W := by omega
  let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
    let p := G.endpoints e; [p.1.val, p.2.val]).flatten
  let piList := List.ofFn w
  let cVList := List.ofFn fun v : Fin n => (cV v).getD 0
  let cEList := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (cE e).getD 0
  let hp := [epFlat.toArray, piList.toArray, cVList.toArray, cEList.toArray]
  have hsortE := sort_edgeSet_univ G hE
  have hcEList_eq : cEList = List.ofFn fun e : Fin m => (cE ⟨e, hE ▸ Set.mem_univ e⟩).getD 0 := by
    dsimp only [cEList]; rw [hsortE, List.map_ofFn]; rfl
  let pairs := List.ofFn fun e : Fin m =>
    ((G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩).1.val, (G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩).2.val)
  have hep_eq : epFlat = (pairs.map fun p => [p.1, p.2]).flatten := by
    dsimp only [epFlat, pairs]; rw [hsortE, List.map_ofFn, List.map_ofFn]; rfl
  have hep_len : epFlat.length = 2 * m := by rw [hep_eq, flat_pairs_length]; simp [pairs]
  have wM : Exec [] W (.writeOut (.var nM)) ⟨ev0, hp, [], out0⟩ ⟨ev0, hp, [], out0 ++ [m]⟩ 1 :=
    .writeOut _ (by simp [evalExpr, hM, show m < W by omega])
  have sI0 : Exec [] W (.setVar nIdx (.lit 0)) ⟨ev0, hp, [], out0 ++ [m]⟩
      ⟨ev0.set nIdx 0, hp, [], out0 ++ [m]⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  let arcRows := List.ofFn fun e : Fin m =>
    let p := G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩;
    [3, p.1.val, p.2.val, (cE ⟨e, hE ▸ Set.mem_univ e⟩).getD 0 * S]
  have hALoop : ∀ (i : ℕ) (ev : Env) (out : List ℕ),
      i ≤ m → ev nM = m → ev nDDen = S → ev nEpA = 0 → ev nCEA = 3 → ev nIdx = i →
      ∃ ev' steps,
        Exec [] W (.whileLoop (.bin .less (.var nIdx) (.var nM))
          (.seq (.writeOut (.lit 3))
            (.seq (.setVar nPos (.bin .add (.var nIdx) (.var nIdx)))
              (.seq (.load nTail (.var nEpA) (.var nPos))
                (.seq (.setVar nPos (.bin .add (.var nPos) (.lit 1)))
                  (.seq (.load nHead (.var nEpA) (.var nPos))
                    (.seq (.load nVal (.var nCEA) (.var nIdx))
                      (.seq (.writeOut (.var nTail))
                        (.seq (.writeOut (.var nHead))
                          (.seq (.writeOut (.bin .mul (.var nVal) (.var nDDen)))
                            (.setVar nIdx (.bin .add (.var nIdx) (.lit 1)))))))))))))
          ⟨ev, hp, [], out⟩ ⟨ev', hp, [], out ++ (arcRows.drop i).flatten⟩ steps ∧
        steps ≤ 11 * (m - i) + 1 ∧
        (∀ z, z ≠ nIdx → z ≠ nPos → z ≠ nTail → z ≠ nHead → z ≠ nVal → ev' z = ev z) := by
    intro i
    induction hrem : m - i generalizing i with
    | zero =>
      intro ev out hi hMe _ _ _ hie; have hi' : i = m := by omega
      have hd : arcRows.drop i = [] := List.drop_eq_nil_iff.mpr (by simp [arcRows, hi'])
      rw [hd, List.flatten_nil, List.append_nil]
      exact ⟨ev, 1, .whileFalse (by simp [evalExpr, evalBinOp, hie, hMe, hi', show m < W by omega, h1W]),
        by omega, fun _ _ _ _ _ _ => rfl⟩
    | succ d ih =>
      intro ev out hi hMe hSe hEpe hCEe hie; have hi_lt : i < m := by omega
      have hc : evalExpr W ev (.bin .less (.var nIdx) (.var nM)) = some 1 := by
        simp [evalExpr, evalBinOp, hie, hMe, show i < W by omega, show m < W by omega, h1W, hi_lt]
      let eF : G.edgeSet := ⟨⟨i, hi_lt⟩, hE ▸ Set.mem_univ _⟩
      let p := G.endpoints eF
      let ce := (cE eF).getD 0
      have hgp := flat_pairs_getElem pairs i (by simp [pairs, hi_lt])
      have hp1 : epFlat[2 * i]'(by omega) = p.1.val := by
        have : epFlat[2 * i]'(by omega) = (pairs[i]'(by simp [pairs, hi_lt])).1 := by simpa [hep_eq] using hgp.1
        rw [this]; simp [pairs, p, eF]
      have hp2 : epFlat[2 * i + 1]'(by omega) = p.2.val := by
        have : epFlat[2 * i + 1]'(by omega) = (pairs[i]'(by simp [pairs, hi_lt])).2 := by simpa [hep_eq] using hgp.2
        rw [this]; simp [pairs, p, eF]
      have hp1W : p.1.val < W := lt_of_lt_of_le p.1.isLt (by omega)
      have hp2W : p.2.val < W := lt_of_lt_of_le p.2.isLt (by omega)
      let b1 := ev.set nPos (i + i)
      let b2 := b1.set nTail p.1.val
      let b3 := b2.set nPos (i + i + 1)
      let b4 := b3.set nHead p.2.val
      let b5 := b4.set nVal ce
      let b6 := b5.set nIdx (i + 1)
      have t0 : Exec [] W (.writeOut (.lit 3)) ⟨ev, hp, [], out⟩ ⟨ev, hp, [], out ++ [3]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, h3W])
      have t1 : Exec [] W (.setVar nPos (.bin .add (.var nIdx) (.var nIdx)))
          ⟨ev, hp, [], out ++ [3]⟩ ⟨b1, hp, [], out ++ [3]⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, hie, show i < W by omega, show i + i < W by omega])
      have t2 : Exec [] W (.load nTail (.var nEpA) (.var nPos))
          ⟨b1, hp, [], out ++ [3]⟩ ⟨b2, hp, [], out ++ [3]⟩ 1 := by
        have hg : epFlat.toArray[i + i]'(by simp [hep_len]; omega) = p.1.val := by
          change epFlat[i + i]'(by omega) = p.1.val
          have hidx : i + i = 2 * i := by omega
          convert hp1 using 2
        have h := Exec.load (procs := []) (W := W) (dst := nTail) (blkE := .var nEpA) (idxE := .var nPos)
          (b := 0) (idx := i + i) (a := epFlat.toArray) ⟨b1, hp, [], out ++ [3]⟩
          (by simp [evalExpr, b1, hEpe, show 0 < W by omega]) (by simp [evalExpr, b1, show i + i < W by omega])
          (by simp [hp]) (by simp [hep_len]; omega) (by rw [hg]; exact hp1W)
        simpa [b2, hg] using h
      have t3 : Exec [] W (.setVar nPos (.bin .add (.var nPos) (.lit 1)))
          ⟨b2, hp, [], out ++ [3]⟩ ⟨b3, hp, [], out ++ [3]⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, b2, b1, show i + i < W by omega, h1W, show i + i + 1 < W by omega])
      have t4 : Exec [] W (.load nHead (.var nEpA) (.var nPos))
          ⟨b3, hp, [], out ++ [3]⟩ ⟨b4, hp, [], out ++ [3]⟩ 1 := by
        have hg : epFlat.toArray[i + i + 1]'(by simp [hep_len]; omega) = p.2.val := by
          change epFlat[i + i + 1]'(by omega) = p.2.val
          have hidx : i + i + 1 = 2 * i + 1 := by omega
          convert hp2 using 2
        have h := Exec.load (procs := []) (W := W) (dst := nHead) (blkE := .var nEpA) (idxE := .var nPos)
          (b := 0) (idx := i + i + 1) (a := epFlat.toArray) ⟨b3, hp, [], out ++ [3]⟩
          (by simp [evalExpr, b3, b2, b1, hEpe, show 0 < W by omega]) (by simp [evalExpr, b3, show i + i + 1 < W by omega])
          (by simp [hp]) (by simp [hep_len]; omega) (by rw [hg]; exact hp2W)
        simpa [b4, hg] using h
      have t5 : Exec [] W (.load nVal (.var nCEA) (.var nIdx))
          ⟨b4, hp, [], out ++ [3]⟩ ⟨b5, hp, [], out ++ [3]⟩ 1 := by
        have hg : cEList.toArray[i]'(by simp [hcEList_eq, hi_lt]) = ce := by
          change cEList[i]'(by rw [hcEList_eq]; simp [hi_lt]) = ce
          simp [hcEList_eq, ce, eF]
        have h := Exec.load (procs := []) (W := W) (dst := nVal) (blkE := .var nCEA) (idxE := .var nIdx)
          (b := 3) (idx := i) (a := cEList.toArray) ⟨b4, hp, [], out ++ [3]⟩
          (by simp [evalExpr, b4, b3, b2, b1, hCEe, h3W]) (by simp [evalExpr, b4, b3, b2, b1, hie, show i < W by omega])
          (by simp [hp]) (by simp [hcEList_eq, hi_lt]) (by rw [hg]; exact hceW eF)
        simpa [b5, hg] using h
      have t6 : Exec [] W (.writeOut (.var nTail)) ⟨b5, hp, [], out ++ [3]⟩ ⟨b5, hp, [], out ++ [3] ++ [p.1.val]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, b5, b4, b3, b2, hp1W])
      have t7 : Exec [] W (.writeOut (.var nHead)) ⟨b5, hp, [], out ++ [3] ++ [p.1.val]⟩
          ⟨b5, hp, [], out ++ [3] ++ [p.1.val] ++ [p.2.val]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, b5, b4, hp2W])
      have t8 : Exec [] W (.writeOut (.bin .mul (.var nVal) (.var nDDen)))
          ⟨b5, hp, [], out ++ [3] ++ [p.1.val] ++ [p.2.val]⟩
          ⟨b5, hp, [], out ++ [3] ++ [p.1.val] ++ [p.2.val] ++ [ce * S]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, evalBinOp, b5, b4, b3, b2, b1, hSe, hSW, show ce < W from hceW eF, show ce * S < W from hceSW eF])
      have t9 : Exec [] W (.setVar nIdx (.bin .add (.var nIdx) (.lit 1)))
          ⟨b5, hp, [], out ++ [3] ++ [p.1.val] ++ [p.2.val] ++ [ce * S]⟩
          ⟨b6, hp, [], out ++ [3] ++ [p.1.val] ++ [p.2.val] ++ [ce * S]⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, b5, b4, b3, b2, b1, hie, show i < W by omega, h1W, show i + 1 < W by omega])
      obtain ⟨ev', k', hrec, hk', hpres'⟩ := ih (i + 1) (by omega) b6
        (out ++ [3] ++ [p.1.val] ++ [p.2.val] ++ [ce * S]) (by omega)
        (by simp [b6, b5, b4, b3, b2, b1, hMe]) (by simp [b6, b5, b4, b3, b2, b1, hSe])
        (by simp [b6, b5, b4, b3, b2, b1, hEpe]) (by simp [b6, b5, b4, b3, b2, b1, hCEe]) (by simp [b6])
      have hout : out ++ [3] ++ [p.1.val] ++ [p.2.val] ++ [ce * S] ++ (arcRows.drop (i + 1)).flatten =
          out ++ (arcRows.drop i).flatten := by
        conv_rhs => rw [List.drop_eq_getElem_cons (by simp [arcRows, hi_lt]), List.flatten_cons]
        simp [arcRows, p, ce, eF, List.append_assoc]
      rw [hout] at hrec
      refine ⟨ev', _, .whileTrue (v := 1) hc (by decide)
        (.seq t0 (.seq t1 (.seq t2 (.seq t3 (.seq t4 (.seq t5 (.seq t6 (.seq t7 (.seq t8 t9))))))))) hrec,
        by omega, fun z h1 h2 h3 h4 h5 => by
          rw [hpres' z h1 h2 h3 h4 h5]
          simp [b6, b5, b4, b3, b2, b1, Env.set_ne _ _ h1, Env.set_ne _ _ h2, Env.set_ne _ _ h3,
            Env.set_ne _ _ h4, Env.set_ne _ _ h5]⟩
  obtain ⟨evA, kA, sA, hkA, hpA⟩ := hALoop 0 (ev0.set nIdx 0) (out0 ++ [m]) (Nat.zero_le _)
    (by simp [hM]) (by simp [hS]) (by simp [hEp]) (by simp [hCE]) (by simp)
  simp only [List.drop_zero, Nat.sub_zero] at sA hkA
  have hA_N : evA nN = n := by rw [hpA _ (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [hN]
  have hA_S : evA nDDen = S := by rw [hpA _ (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [hS]
  have hA_Pi : evA nPiA = 1 := by rw [hpA _ (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [hPi]
  have hA_CV : evA nCVA = 2 := by rw [hpA _ (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [hCV]
  let outA := out0 ++ [m] ++ arcRows.flatten
  have wN : Exec [] W (.writeOut (.var nN)) ⟨evA, hp, [], outA⟩ ⟨evA, hp, [], outA ++ [n]⟩ 1 :=
    .writeOut _ (by simp [evalExpr, hA_N, show n < W by omega])
  have sI1 : Exec [] W (.setVar nIdx (.lit 0)) ⟨evA, hp, [], outA ++ [n]⟩
      ⟨evA.set nIdx 0, hp, [], outA ++ [n]⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  let vertRows := List.ofFn fun v : Fin n => [2, w v, (cV v).getD 0 * S]
  have hVLoop : ∀ (i : ℕ) (ev : Env) (out : List ℕ),
      i ≤ n → ev nN = n → ev nDDen = S → ev nPiA = 1 → ev nCVA = 2 → ev nIdx = i →
      ∃ ev' steps,
        Exec [] W (.whileLoop (.bin .less (.var nIdx) (.var nN))
          (.seq (.writeOut (.lit 2))
            (.seq (.load nVal (.var nPiA) (.var nIdx))
              (.seq (.load nTmp (.var nCVA) (.var nIdx))
                (.seq (.writeOut (.var nVal))
                  (.seq (.writeOut (.bin .mul (.var nTmp) (.var nDDen)))
                    (.setVar nIdx (.bin .add (.var nIdx) (.lit 1)))))))))
          ⟨ev, hp, [], out⟩ ⟨ev', hp, [], out ++ (vertRows.drop i).flatten⟩ steps ∧
        steps ≤ 7 * (n - i) + 1 := by
    intro i
    induction hrem : n - i generalizing i with
    | zero =>
      intro ev out hi hNe _ _ _ hie; have hi' : i = n := by omega
      have hd : vertRows.drop i = [] := List.drop_eq_nil_iff.mpr (by simp [vertRows, hi'])
      rw [hd, List.flatten_nil, List.append_nil]
      exact ⟨ev, 1, .whileFalse (by simp [evalExpr, evalBinOp, hie, hNe, hi', show n < W by omega, h1W]), by omega⟩
    | succ d ih =>
      intro ev out hi hNe hSe hPie hCVe hie; have hi_lt : i < n := by omega
      have hc : evalExpr W ev (.bin .less (.var nIdx) (.var nN)) = some 1 := by
        simp [evalExpr, evalBinOp, hie, hNe, show i < W by omega, show n < W by omega, h1W, hi_lt]
      let vF : Fin n := ⟨i, hi_lt⟩
      let wi := w vF
      let cvi := (cV vF).getD 0
      let b1 := ev.set nVal wi
      let b2 := b1.set nTmp cvi
      let b3 := b2.set nIdx (i + 1)
      have t0 : Exec [] W (.writeOut (.lit 2)) ⟨ev, hp, [], out⟩ ⟨ev, hp, [], out ++ [2]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, h2W])
      have t1 : Exec [] W (.load nVal (.var nPiA) (.var nIdx)) ⟨ev, hp, [], out ++ [2]⟩ ⟨b1, hp, [], out ++ [2]⟩ 1 := by
        have h := Exec.load (procs := []) (W := W) (dst := nVal) (blkE := .var nPiA) (idxE := .var nIdx)
          (b := 1) (idx := i) (a := piList.toArray) ⟨ev, hp, [], out ++ [2]⟩
          (by simp [evalExpr, hPie, h1W]) (by simp [evalExpr, hie, show i < W by omega])
          (by simp [hp]) (by simp [piList, hi_lt]) (by simp [piList, hi_lt]; exact hwW vF)
        simpa [b1, piList, wi, vF] using h
      have t2 : Exec [] W (.load nTmp (.var nCVA) (.var nIdx)) ⟨b1, hp, [], out ++ [2]⟩ ⟨b2, hp, [], out ++ [2]⟩ 1 := by
        have h := Exec.load (procs := []) (W := W) (dst := nTmp) (blkE := .var nCVA) (idxE := .var nIdx)
          (b := 2) (idx := i) (a := cVList.toArray) ⟨b1, hp, [], out ++ [2]⟩
          (by simp [evalExpr, b1, hCVe, h2W]) (by simp [evalExpr, b1, hie, show i < W by omega])
          (by simp [hp]) (by simp [cVList, hi_lt]) (by simp [cVList, hi_lt]; exact hcvW vF)
        simpa [b2, cVList, cvi, vF] using h
      have t3 : Exec [] W (.writeOut (.var nVal)) ⟨b2, hp, [], out ++ [2]⟩ ⟨b2, hp, [], out ++ [2] ++ [wi]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, b2, b1, show wi < W from hwW vF])
      have t4 : Exec [] W (.writeOut (.bin .mul (.var nTmp) (.var nDDen)))
          ⟨b2, hp, [], out ++ [2] ++ [wi]⟩ ⟨b2, hp, [], out ++ [2] ++ [wi] ++ [cvi * S]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, evalBinOp, b2, b1, hSe, hSW, show cvi < W from hcvW vF, show cvi * S < W from hcvSW vF])
      have t5 : Exec [] W (.setVar nIdx (.bin .add (.var nIdx) (.lit 1)))
          ⟨b2, hp, [], out ++ [2] ++ [wi] ++ [cvi * S]⟩ ⟨b3, hp, [], out ++ [2] ++ [wi] ++ [cvi * S]⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, b2, b1, hie, show i < W by omega, h1W, show i + 1 < W by omega])
      obtain ⟨ev', k', hrec, hk'⟩ := ih (i + 1) (by omega) b3 (out ++ [2] ++ [wi] ++ [cvi * S]) (by omega)
        (by simp [b3, b2, b1, hNe]) (by simp [b3, b2, b1, hSe])
        (by simp [b3, b2, b1, hPie]) (by simp [b3, b2, b1, hCVe]) (by simp [b3])
      have hout : out ++ [2] ++ [wi] ++ [cvi * S] ++ (vertRows.drop (i + 1)).flatten =
          out ++ (vertRows.drop i).flatten := by
        conv_rhs => rw [List.drop_eq_getElem_cons (by simp [vertRows, hi_lt]), List.flatten_cons]
        simp [vertRows, wi, cvi, vF, List.append_assoc]
      rw [hout] at hrec
      exact ⟨ev', _, .whileTrue (v := 1) hc (by decide)
        (.seq t0 (.seq t1 (.seq t2 (.seq t3 (.seq t4 t5))))) hrec, by omega⟩
  obtain ⟨evEnd, kV, sV, hkV⟩ := hVLoop 0 (evA.set nIdx 0) (outA ++ [n]) (Nat.zero_le _)
    (by simp [hA_N]) (by simp [hA_S]) (by simp [hA_Pi]) (by simp [hA_CV]) (by simp)
  simp only [List.drop_zero, Nat.sub_zero] at sV hkV
  refine ⟨evEnd, _, .seq wM (.seq sI0 (.seq sA (.seq wN (.seq sI1 sV)))), by omega⟩

/-! ## 6. `preNativeCutProg` -/

theorem code_emptyCutSections :
    Code.encode (Value := ℕ) DirectedCutData.emptyData.sections =
      [3, 1, 6, 2, 0, 1, 1, 1, 1, 0, 2, 2, 1, 1, 2, 1, 1] := by
  rw [code_cutSections]; decide

private theorem parseNativeCutStmt_maxVar : parseNativeCutStmt.maxVar ≤ 40 := by decide
private theorem validateScaleStmt_maxVar : validateScaleStmt.maxVar ≤ 40 := by decide
private theorem emitScaledTablesStmt_maxVar : emitScaledTablesStmt.maxVar ≤ 40 := by decide
private theorem computeClog2_maxVar : (PreCodec.computeClog2 nR nLog nPow).maxVar ≤ 40 := by decide
private theorem powConst_nLog_maxVar (d : ℕ) : (powConst nLog nPow d).maxVar ≤ 40 := by
  induction d with
  | zero => decide
  | succ d ih =>
    change max (powConst nLog nPow d).maxVar (max (nPow + 1) (max (nPow + 1) (nLog + 1))) ≤ 40
    exact max_le ih (by decide)
private theorem powConst_nQ_maxVar : (powConst nQ nSize 7).maxVar ≤ 40 := by decide
private theorem writeLitList_maxVar (l : List ℕ) : (writeLitList l).maxVar ≤ 40 := by
  induction l with
  | nil => decide
  | cons _ _ ih => exact max_le (by simp [Stmt.maxVar, Expr.maxVar]) ih

private theorem clog2_le_self (x : ℕ) : Nat.clog 2 x ≤ x :=
  (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le

def preNativeCutProg (bits : Budget) : Prog where
  procs := []
  mainLocals := 40
  main :=
    .seq parseNativeCutStmt
      (.seq (.setVar nESign (.lit 0))
        (.seq (.setVar nENum (.lit 1))
          (.seq (.setVar nEDen (.lit 1))
            (.seq validateScaleStmt
              (.ifThenElse (.var nValid)
                (.seq
                  (if bits.factor = 0 then .setVar nBits (.lit 0)
                   else .seq (.setVar nR (.bin .mul (.lit 2) (.bin .add (.lit 2) (.bin .add (.var nN) (.bin .add (.var nM) (.var nU))))))
                     (.seq (PreCodec.computeClog2 nR nLog nPow)
                       (.seq (.setVar nLog (.bin .add (.var nLog) (.lit 1)))
                         (.seq (powConst nLog nPow bits.degree)
                           (.setVar nBits (.bin .mul (.lit bits.factor)
                             (.bin .mul (.bin .add (.bin .add (.var nN) (.var nM)) (.lit 1)) (.var nPow))))))))
                  (.seq (.writeOut (.var nBits))
                    (.seq (writeLitList [2, 1])
                      (.seq (.writeOut (.var nN))
                        (.seq (.writeOut (.bin .add (.lit 11) (.bin .add (.bin .mul (.lit 4) (.var nM)) (.bin .mul (.lit 3) (.var nN)))))
                          (.seq (writeLitList [3, 1, 6])
                            (.seq (.writeOut (.var nN))
                              (.seq (.writeOut (.var nM))
                                (.seq (.writeOut (.var nU))
                                  (.seq (.writeOut (.lit 1))
                                    (.seq (.writeOut (.var nKN))
                                      (.seq (.writeOut (.var nKD))
                                        emitScaledTablesStmt))))))))))))
                (writeLitList ([0, 2, 0, 0] ++ Code.encode (Value := ℕ) (Code.encode (Value := ℕ) DirectedCutData.emptyData.sections))))))))

theorem preNativeCutProg_wf (bits : Budget) : (preNativeCutProg bits).wf := by
  refine ⟨?_, ?_, by simp [preNativeCutProg]⟩
  · change (preNativeCutProg bits).main.maxVar ≤ 40
    have h1 := parseNativeCutStmt_maxVar
    have h2 := validateScaleStmt_maxVar
    have h3 := emitScaledTablesStmt_maxVar
    have h4 := computeClog2_maxVar
    have h5 := powConst_nLog_maxVar bits.degree
    have h6 := writeLitList_maxVar [2, 1]
    have h7 := writeLitList_maxVar [3, 1, 6]
    have h8 := writeLitList_maxVar ([0, 2, 0, 0] ++ Code.encode (Value := ℕ) (Code.encode (Value := ℕ) DirectedCutData.emptyData.sections))
    dsimp only [preNativeCutProg]
    split_ifs <;>
    · simp only [Stmt.maxVar, Expr.maxVar]
      repeat (first | refine max_le ?_ ?_ | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | exact h8 | decide)
  · unfold preNativeCutProg
    split_ifs <;>
      simp [parseNativeCutStmt_wf, validateScaleStmt_wf, emitScaledTablesStmt_wf,
        PreCodec.computeClog2_wf, powConst_wf, writeLitList_wf, Stmt.wfCalls]

/-- Word-size bound for `preNativeCutProg bits`. -/
noncomputable def WPreNativeCut (bits : Budget) (x : NativeCutInput) : ℕ :=
  let M := inputMetric x
  max (bits.factor * (4 * M + 4) * (8 * M + 16) ^ bits.degree + 40) ((M + 4) ^ 6 + 200)

theorem WPreNativeCut_poly (bits : Budget) :
    ∃ C d : ℕ, ∀ x : NativeCutInput, WPreNativeCut bits x ≤ C * (inputMetric x + 2) ^ d := by
  let d := max (bits.degree + 1) 6
  refine ⟨bits.factor * 4 * 8 ^ bits.degree + 2 ^ 6 + 300, d, fun x => ?_⟩
  set M := inputMetric x
  have h1 : 4 * M + 4 ≤ 4 * (M + 2) := by omega
  have h2 : 8 * M + 16 ≤ 8 * (M + 2) := by omega
  have hpow : (8 * M + 16) ^ bits.degree ≤ 8 ^ bits.degree * (M + 2) ^ bits.degree := by
    calc (8 * M + 16) ^ bits.degree ≤ (8 * (M + 2)) ^ bits.degree := Nat.pow_le_pow_left h2 _
      _ = 8 ^ bits.degree * (M + 2) ^ bits.degree := Nat.mul_pow _ _ _
  have hterm1 : bits.factor * (4 * M + 4) * (8 * M + 16) ^ bits.degree ≤
      (bits.factor * 4 * 8 ^ bits.degree) * (M + 2) ^ d := by
    have hdp : (M + 2) ^ (bits.degree + 1) ≤ (M + 2) ^ d := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    calc bits.factor * (4 * M + 4) * (8 * M + 16) ^ bits.degree
        ≤ bits.factor * (4 * (M + 2)) * (8 ^ bits.degree * (M + 2) ^ bits.degree) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) hpow
      _ = (bits.factor * 4 * 8 ^ bits.degree) * (M + 2) ^ (bits.degree + 1) := by rw [pow_succ]; ring
      _ ≤ (bits.factor * 4 * 8 ^ bits.degree) * (M + 2) ^ d := Nat.mul_le_mul_left _ hdp
  have hterm2 : (M + 4) ^ 6 ≤ 2 ^ 6 * (M + 2) ^ d := by
    have hdp : (M + 2) ^ 6 ≤ (M + 2) ^ d := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    calc (M + 4) ^ 6 ≤ (2 * (M + 2)) ^ 6 := Nat.pow_le_pow_left (by omega) 6
      _ = 2 ^ 6 * (M + 2) ^ 6 := Nat.mul_pow _ _ _
      _ ≤ 2 ^ 6 * (M + 2) ^ d := Nat.mul_le_mul_left _ hdp
  have hp1 : 1 ≤ (M + 2) ^ d := Nat.pow_pos (by omega)
  have hdist : (bits.factor * 4 * 8 ^ bits.degree + 2 ^ 6 + 300) * (M + 2) ^ d =
      (bits.factor * 4 * 8 ^ bits.degree) * (M + 2) ^ d + 2 ^ 6 * (M + 2) ^ d + 300 * (M + 2) ^ d := by ring
  have h300 : 300 ≤ 300 * (M + 2) ^ d := Nat.le_mul_of_pos_right 300 hp1
  change max (bits.factor * (4 * M + 4) * (8 * M + 16) ^ bits.degree + 40) ((M + 4) ^ 6 + 200) ≤ _
  omega

set_option maxHeartbeats 2400000 in
theorem preNativeCutProg_exec (bits : Budget) (x : NativeCutInput) :
    ∃ st steps,
      Exec (preNativeCutProg bits).procs (WPreNativeCut bits x) (preNativeCutProg bits).main
        ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩ st steps ∧
      steps ≤ (80 + 12 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
        (if nativeCutBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) ∧
      st.inStream = [] ∧
      st.outStream = Code.encode (Value := ℕ) (nativeCutBitsOf bits x, (nativeCutMetaOf x, nativeCutInnerInOf x)) := by
  classical
  rcases x with ⟨n, m, G, w, cV, cE, κ, δ⟩
  set x : NativeCutInput := ⟨n, m, G, w, cV, cE, κ, δ⟩
  set W := WPreNativeCut bits x
  set M := inputMetric x
  have hM_pow : ∀ p, p ≤ 6 → (M + 4) ^ p + 200 ≤ W := fun p hp =>
    le_trans (Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) hp) 200) (le_max_right _ _)
  have hW_bits : bits.factor * (4 * M + 4) * (8 * M + 16) ^ bits.degree + 40 ≤ W := le_max_left _ _
  have hlen_M : (Code.encode (Value := ℕ) x).length ≤ M := length_le_inputMetric x
  have hmem_M : ∀ a ∈ Code.encode (Value := ℕ) x, a ≤ M := fun a ha => le_inputMetric x ha
  have h1W : 1 < W := by have := hM_pow 1 (by decide); rw [pow_one] at this; omega
  have h2W : 2 < W := by have := hM_pow 1 (by decide); rw [pow_one] at this; omega
  have h3W : 3 < W := by have := hM_pow 1 (by decide); rw [pow_one] at this; omega
  have hM2 : (M + 4) ^ 2 + 100 < W := by have := hM_pow 2 (by decide); omega
  have hM4 : (M + 4) ^ 4 + 100 < W := by have := hM_pow 4 (by decide); omega
  have hW_lin : 16 * M + 116 < W := by
    have h4 := hM_pow 4 (by decide)
    have : 16 * M + 116 < (M + 4) ^ 4 + 200 := by
      have : (M + 4) ^ 4 = M ^ 4 + 16 * M ^ 3 + 96 * M ^ 2 + 256 * M + 256 := by ring
      omega
    omega
  have hW_parse : 2 * (Code.encode (Value := ℕ) x).length + 20 < W := by omega
  have hvals_parse : ∀ a ∈ Code.encode (Value := ℕ) x, a + 4 < W := fun a ha => by
    have := hmem_M a ha; have := hM_pow 1 (by decide); rw [pow_one] at this; omega
  obtain ⟨evP, kP, sP, hkP, hPN, hPM, hPVC, hPEC, hPEp, hPPi, hPCV, hPCE, hPKN, hPKD, hPZF, hPDS, hPDN, hPDD⟩ :=
    parseNativeCutStmt_exec (W := W) x [] hW_parse hvals_parse
  simp only [List.append_nil] at sP
  let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
    let p := G.endpoints e; [p.1.val, p.2.val]).flatten
  let piList := List.ofFn w
  let cVList := List.ofFn fun v : Fin n => (cV v).getD 0
  let cEList := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (cE e).getD 0
  let hp := [epFlat.toArray, piList.toArray, cVList.toArray, cEList.toArray]
  let ev1 := evP.set nESign 0
  let ev2 := ev1.set nENum 1
  let ev3 := ev2.set nEDen 1
  have sE1 : Exec [] W (.setVar nESign (.lit 0)) ⟨evP, hp, [], []⟩ ⟨ev1, hp, [], []⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  have sE2 : Exec [] W (.setVar nENum (.lit 1)) ⟨ev1, hp, [], []⟩ ⟨ev2, hp, [], []⟩ 1 :=
    .setVar _ (by simp [evalExpr, h1W])
  have sE3 : Exec [] W (.setVar nEDen (.lit 1)) ⟨ev2, hp, [], []⟩ ⟨ev3, hp, [], []⟩ 1 :=
    .setVar _ (by simp [evalExpr, h1W])
  -- Bound all components by `M` so `validateScaleStmt_exec` applies with `ε = 1`
  have hc := code_nativeCutInput x
  have hcomp_M : ∀ a, a ∈ Code.encode (Value := ℕ) x → a ≤ M := hmem_M
  have hn_M : n ≤ M := hcomp_M n (by dsimp only [x] at hc; rw [hc]; simp)
  have hm_M : m ≤ M := hcomp_M m (by dsimp only [x] at hc; rw [hc]; simp)
  have hdnum_M : δ.num.natAbs ≤ M := hcomp_M δ.num.natAbs (by dsimp only [x] at hc; rw [hc]; simp)
  have hdden_M : δ.den ≤ M := hcomp_M δ.den (by dsimp only [x] at hc; rw [hc]; simp)
  have hwF_M : piList.foldr max 0 ≤ M := foldr_max_le_all fun a ha => by
    rcases List.mem_ofFn.mp ha with ⟨v, rfl⟩
    apply hcomp_M (w v); dsimp only [x] at hc; rw [hc]; simp
  have hcvF_M : cVList.foldr max 0 ≤ M := foldr_max_le_all fun a ha => by
    rcases List.mem_ofFn.mp ha with ⟨v, rfl⟩
    cases hcv : cV v with
    | none => simp [hcv]
    | some k =>
      simp only [hcv, Option.getD_some]
      apply hcomp_M k
      dsimp only [x] at hc; rw [hc]
      simp only [List.mem_append, List.mem_cons, List.mem_flatten, List.mem_map, List.mem_ofFn]
      left; left; left; right; right
      exact ⟨[1, k], ⟨some k, ⟨v, hcv⟩, rfl⟩, by simp⟩
  have hceF_M : cEList.foldr max 0 ≤ M := foldr_max_le_all fun a ha => by
    rcases List.mem_map.mp ha with ⟨e, he, rfl⟩
    cases hce : cE e with
    | none => simp [hce]
    | some k =>
      simp only [hce, Option.getD_some]
      apply hcomp_M k
      dsimp only [x] at hc; rw [hc]
      simp only [List.mem_append, List.mem_cons, List.mem_flatten, List.mem_map]
      left; left; right; right
      exact ⟨[1, k], ⟨some k, ⟨e, he, hce⟩, rfl⟩, by simp⟩
  have hκ_M : optRatMax κ ≤ M + 1 := by
    cases hκ : κ with
    | none => simp [optRatMax]
    | some q =>
      have h1 : q.num.natAbs ≤ M := hcomp_M q.num.natAbs (by dsimp only [x] at hc; rw [hc]; simp [hκ])
      have h2 : q.den ≤ M := hcomp_M q.den (by dsimp only [x] at hc; rw [hc]; simp [hκ])
      simp [optRatMax]; omega
  have hW_val : (max (max (max n m) (max (max δ.num.natAbs δ.den) (max (1 : ℚ).num.natAbs (1 : ℚ).den)))
      (max ((List.ofFn w).foldr max 0)
        (max ((List.ofFn fun v => (cV v).getD 0).foldr max 0)
          (max (((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (cE e).getD 0).foldr max 0)
            (optRatMax κ)))) + 4) ^ 4 + 100 < W := by
    dsimp only [piList, cVList, cEList] at hwF_M hcvF_M hceF_M
    have h1 : max (max (max n m) (max (max δ.num.natAbs δ.den) (max (1 : ℚ).num.natAbs (1 : ℚ).den)))
        (max ((List.ofFn w).foldr max 0)
          (max ((List.ofFn fun v => (cV v).getD 0).foldr max 0)
            (max (((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (cE e).getD 0).foldr max 0)
              (optRatMax κ)))) ≤ M + 1 := by
      have h1q : (1 : ℚ).num.natAbs = 1 := by decide
      have h1d : (1 : ℚ).den = 1 := by decide
      rw [h1q, h1d]; omega
    have h2 : (M + 1 + 4) ^ 4 ≤ (M + 4) ^ 6 := by
      have hle : M + 1 + 4 ≤ 2 * (M + 4) := by omega
      have h4 : 2 ^ 4 ≤ (M + 4) ^ 2 := by
        have : 4 ≤ M + 4 := by omega
        calc 2 ^ 4 = 4 * 4 := by decide
          _ ≤ (M + 4) * (M + 4) := Nat.mul_le_mul this this
          _ = (M + 4) ^ 2 := (sq _).symm
      calc (M + 1 + 4) ^ 4 ≤ (2 * (M + 4)) ^ 4 := Nat.pow_le_pow_left hle 4
        _ = 2 ^ 4 * (M + 4) ^ 4 := Nat.mul_pow _ _ _
        _ ≤ (M + 4) ^ 2 * (M + 4) ^ 4 := Nat.mul_le_mul_right _ h4
        _ = (M + 4) ^ 6 := by rw [← Nat.pow_add]
    have := hM_pow 6 (by decide)
    have hmono := Nat.pow_le_pow_left (Nat.add_le_add_right h1 4) 4
    omega
  obtain ⟨evV, kV, sV, hkV, hVV, hVU, hpV⟩ := validateScaleStmt_exec (W := W) G w cV cE κ δ (1 : ℚ) ev3 [] []
    hW_val (by simp [ev3, ev2, ev1, hPN]) (by simp [ev3, ev2, ev1, hPM])
    (by simp [ev3, ev2, ev1, hPVC]) (by simp [ev3, ev2, ev1, hPEC])
    (by simp [ev3, ev2, ev1, hPEp]) (by simp [ev3, ev2, ev1, hPPi])
    (by simp [ev3, ev2, ev1, hPCV]) (by simp [ev3, ev2, ev1, hPCE])
    (by simp [ev3, ev2, ev1, hPKN]) (by simp [ev3, ev2, ev1, hPKD])
    (by simp [ev3, ev2, ev1, hPZF]) (by simp [ev3, ev2, ev1, hPDS])
    (by simp [ev3, ev2, ev1, hPDN]) (by simp [ev3, ev2, ev1, hPDD])
    (by simp [ev3, ev2, ev1]) (by simp [ev3, ev2]) (by simp [ev3])
  have hVN : evV nN = n := (hpV _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [ev3, ev2, ev1, hPN])
  have hVM : evV nM = m := (hpV _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [ev3, ev2, ev1, hPM])
  have hVKN : evV nKN = optRatNum κ := (hpV _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [ev3, ev2, ev1, hPKN])
  have hVKD : evV nKD = optRatDen κ := (hpV _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [ev3, ev2, ev1, hPKD])
  have hVDD : evV nDDen = δ.den := (hpV _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [ev3, ev2, ev1, hPDD])
  have hVEp : evV nEpA = 0 := (hpV _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [ev3, ev2, ev1, hPEp])
  have hVPi : evV nPiA = 1 := (hpV _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [ev3, ev2, ev1, hPPi])
  have hVCV : evV nCVA = 2 := (hpV _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [ev3, ev2, ev1, hPCV])
  have hVCE : evV nCEA = 3 := (hpV _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [ev3, ev2, ev1, hPCE])
  have h1ok : (0 : ℚ) < 1 ∧ (1 : ℚ) ≤ 1 := ⟨by norm_num, le_rfl⟩
  by_cases hval : isValidNativeCut x = true
  · have hNV : NativeValidCut G w cV cE κ δ := by simpa [isValidNativeCut, x] using hval
    have hV1 : evV nValid = 1 := by rw [hVV, if_pos ⟨hNV, h1ok⟩]
    set U := nativeU 1 G w cV cE κ δ
    have hVU' : evV nU = U := by
      have h := hVU hV1; simpa [U, show (1 : ℚ).den = 1 by decide] using h
    have hU_M : U ≤ 2 * M + 2 := by
      dsimp only [piList, cVList, cEList] at hwF_M hcvF_M hceF_M
      dsimp only [U, nativeU]; cases hκ : κ with
      | none => simp only [hκ, optRatNum, optRatDen]; omega
      | some q =>
        have h1 : q.num.natAbs ≤ M := hcomp_M q.num.natAbs (by dsimp only [x] at hc; rw [hc]; simp [hκ])
        have h2 : q.den ≤ M := hcomp_M q.den (by dsimp only [x] at hc; rw [hc]; simp [hκ])
        simp only [hκ, optRatNum, optRatDen]; omega
    have hU_W : U < W := by omega
    have hEuniv : G.edgeSet = Set.univ := hNV.2.1
    have hdata_eq : (nativeCutInputOf x).1 =
        mkCutData G hEuniv w (scaledCV δ.den cV) (scaledCE δ.den cE) (kappaToNatPair κ) U 1 := by
      unfold nativeCutInputOf; rw [dif_pos hval]
    have hbits_eq : nativeCutBitsOf bits x =
        bits.factor * (n + m + 1) * (Nat.clog 2 (2 * (2 + n + m + U)) + 1) ^ bits.degree := by
      unfold nativeCutBitsOf; rw [if_pos hval]
      unfold Budget.eval BlockConvexFlow.Word.logScale
      change bits.factor * ((nativeCutInputOf x).1.n + (nativeCutInputOf x).1.m + 1) *
        (Nat.clog 2 (nativeCutInputOf x).1.R + 1) ^ bits.degree = _
      rw [hdata_eq]; rfl
    have hcl_logIn : Nat.clog 2 (2 * (2 + n + m + U)) ≤ TDMachine.logInputSize x + 5 := by
      change Nat.clog 2 (2 * (2 + n + m + U)) ≤ Nat.log 2 M + 1 + 5
      have hM_lt : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by decide) M
      have hle : 2 * (2 + n + m + U) ≤ 2 ^ (Nat.log 2 M + 6) := by
        have h1 : 2 * (2 + n + m + U) ≤ 16 * (M + 1) := by omega
        have h2 : 16 * (M + 1) ≤ 16 * 2 ^ (Nat.log 2 M + 1) := Nat.mul_le_mul_left 16 hM_lt
        have h3 : 16 * 2 ^ (Nat.log 2 M + 1) = 2 ^ (Nat.log 2 M + 5) := by
          rw [show (16 : ℕ) = 2 ^ 4 by decide, ← Nat.pow_add]; congr 1; omega
        have h4 : 2 ^ (Nat.log 2 M + 5) ≤ 2 ^ (Nat.log 2 M + 6) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      exact (Nat.clog_le_iff_le_pow (by decide)).mpr hle
    have hcl_M : Nat.clog 2 (2 * (2 + n + m + U)) ≤ 8 * M + 15 := by
      have h1 : Nat.clog 2 (2 * (2 + n + m + U)) ≤ 2 * (2 + n + m + U) := clog2_le_self _
      omega
    have hBitsStep : ∃ evB kB,
        Exec [] W (if bits.factor = 0 then .setVar nBits (.lit 0)
          else .seq (.setVar nR (.bin .mul (.lit 2) (.bin .add (.lit 2) (.bin .add (.var nN) (.bin .add (.var nM) (.var nU))))))
            (.seq (PreCodec.computeClog2 nR nLog nPow)
              (.seq (.setVar nLog (.bin .add (.var nLog) (.lit 1)))
                (.seq (powConst nLog nPow bits.degree)
                  (.setVar nBits (.bin .mul (.lit bits.factor)
                    (.bin .mul (.bin .add (.bin .add (.var nN) (.var nM)) (.lit 1)) (.var nPow))))))))
          ⟨evV, hp, [], []⟩ ⟨evB, hp, [], []⟩ kB ∧
        kB ≤ 3 * (if nativeCutBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 4 * bits.degree + 30 ∧
        evB nBits = nativeCutBitsOf bits x ∧
        (∀ z, z ≠ nBits → z ≠ nR → z ≠ nLog → z ≠ nPow → evB z = evV z) := by
      by_cases hf0 : bits.factor = 0
      · rw [if_pos hf0]
        refine ⟨evV.set nBits 0, 1, .setVar _ (by simp [evalExpr, show 0 < W by omega]), by omega,
          by simp [hbits_eq, hf0], fun z h1 _ _ _ => Env.set_ne _ _ h1⟩
      · rw [if_neg hf0]
        have hf1 : 1 ≤ bits.factor := Nat.pos_of_ne_zero hf0
        have hbits_pos : 0 < nativeCutBitsOf bits x := by
          rw [hbits_eq]; exact Nat.mul_pos (Nat.mul_pos hf1 (Nat.succ_pos _)) (Nat.pow_pos (Nat.succ_pos _))
        have hbits_ne0 : nativeCutBitsOf bits x ≠ 0 := Nat.ne_of_gt hbits_pos
        let R := 2 * (2 + n + m + U)
        have hRW : 2 * R + 2 < W := by
          have h1 : R ≤ 8 * M + 8 := by dsimp only [R]; omega
          have h4 := hM_pow 4 (by decide)
          have : (M + 4) ^ 4 = M ^ 4 + 16 * M ^ 3 + 96 * M ^ 2 + 256 * M + 256 := by ring
          omega
        let ev1' := evV.set nR R
        have sr : Exec [] W (.setVar nR (.bin .mul (.lit 2) (.bin .add (.lit 2) (.bin .add (.var nN) (.bin .add (.var nM) (.var nU))))))
            ⟨evV, hp, [], []⟩ ⟨ev1', hp, [], []⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, hVN, hVM, hVU', h2W, show n < W by omega, show m < W by omega,
            hU_W, show m + U < W by omega, show n + (m + U) < W by omega, show 2 + (n + (m + U)) < W by omega,
            show 2 * (2 + (n + (m + U))) < W by omega, show 2 * (2 + (n + (m + U))) = R by dsimp [R]; omega,
            show R < W by omega])
        obtain ⟨ev2', kC, sC, hkC, hLog2, hpC⟩ := PreCodec.computeClog2_exec (W := W) (x := R) (xV := nR) (resV := nLog) (powV := nPow)
          (st := ⟨ev1', hp, [], []⟩) (by decide) (by decide) (by decide) (by dsimp [R]; omega) hRW (by simp [ev1'])
        let L := Nat.clog 2 R + 1
        have hL_le : L ≤ 8 * M + 16 := by dsimp only [L, R]; omega
        have hL_W : L < W := by omega
        let ev3' := ev2'.set nLog L
        have sL : Exec [] W (.setVar nLog (.bin .add (.var nLog) (.lit 1))) ⟨ev2', hp, [], []⟩ ⟨ev3', hp, [], []⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, hLog2, show Nat.clog 2 R < W by omega, h1W, hL_W, L])
        have hPow_W : L ^ bits.degree + 1 < W := by
          have h1 : L ^ bits.degree ≤ (8 * M + 16) ^ bits.degree := Nat.pow_le_pow_left hL_le _
          have h2 : L ^ bits.degree ≤ bits.factor * (4 * M + 4) * (8 * M + 16) ^ bits.degree := by
            calc L ^ bits.degree = 1 * 1 * L ^ bits.degree := by ring
              _ ≤ bits.factor * (4 * M + 4) * (8 * M + 16) ^ bits.degree :=
                Nat.mul_le_mul (Nat.mul_le_mul hf1 (by omega)) h1
          omega
        have sPow := powConst_exec (W := W) (b := L) (baseV := nLog) (resV := nPow) (st := ⟨ev3', hp, [], []⟩)
          (by decide) bits.degree (by omega) hPow_W (by simp [ev3'])
        let ev4' := ev3'.set nPow (L ^ bits.degree)
        have h4N : ev4' nN = n := by
          simp only [ev4', ev3', Env.set_ne _ _ (by decide : nN ≠ nPow), Env.set_ne _ _ (by decide : nN ≠ nLog)]
          rw [hpC _ (by decide) (by decide)]; simp [ev1', hVN]
        have h4M : ev4' nM = m := by
          simp only [ev4', ev3', Env.set_ne _ _ (by decide : nM ≠ nPow), Env.set_ne _ _ (by decide : nM ≠ nLog)]
          rw [hpC _ (by decide) (by decide)]; simp [ev1', hVM]
        have h4Pow : ev4' nPow = L ^ bits.degree := by simp [ev4']
        have hProd_W : (n + m + 1) * L ^ bits.degree < W := by
          have h1 : (n + m + 1) * L ^ bits.degree ≤ bits.factor * (4 * M + 4) * (8 * M + 16) ^ bits.degree := by
            calc (n + m + 1) * L ^ bits.degree = 1 * (n + m + 1) * L ^ bits.degree := by ring
              _ ≤ bits.factor * (4 * M + 4) * (8 * M + 16) ^ bits.degree :=
                Nat.mul_le_mul (Nat.mul_le_mul hf1 (by omega)) (Nat.pow_le_pow_left hL_le _)
          omega
        have hBits_W : bits.factor * ((n + m + 1) * L ^ bits.degree) < W := by
          have h1 : bits.factor * ((n + m + 1) * L ^ bits.degree) ≤ bits.factor * (4 * M + 4) * (8 * M + 16) ^ bits.degree := by
            calc bits.factor * ((n + m + 1) * L ^ bits.degree) = bits.factor * (n + m + 1) * L ^ bits.degree := by ring
              _ ≤ bits.factor * (4 * M + 4) * (8 * M + 16) ^ bits.degree :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_left hL_le _)
          omega
        have hf_W : bits.factor < W := by
          have h1 : 1 ≤ (4 * M + 4) * (8 * M + 16) ^ bits.degree := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
          have h2 := Nat.mul_le_mul_left bits.factor h1
          have h3 : bits.factor * ((4 * M + 4) * (8 * M + 16) ^ bits.degree) =
              bits.factor * (4 * M + 4) * (8 * M + 16) ^ bits.degree := by ring
          omega
        let ev5' := ev4'.set nBits (bits.factor * ((n + m + 1) * L ^ bits.degree))
        have sB : Exec [] W (.setVar nBits (.bin .mul (.lit bits.factor)
            (.bin .mul (.bin .add (.bin .add (.var nN) (.var nM)) (.lit 1)) (.var nPow))))
            ⟨ev4', hp, [], []⟩ ⟨ev5', hp, [], []⟩ 1 :=
          .setVar _ (by simp only [evalExpr, evalBinOp, h4N, h4M, h4Pow, hf_W, show n < W by omega,
            show m < W by omega, show n + m < W by omega, h1W, show n + m + 1 < W by omega,
            show L ^ bits.degree < W by omega, hProd_W, hBits_W, ↓reduceIte, Option.bind_eq_bind, Option.bind_some])
        refine ⟨ev5', _, .seq sr (.seq sC (.seq sL (.seq sPow sB))), ?_, ?_, fun z h1 h2 h3 h4 => ?_⟩
        · rw [if_neg hbits_ne0]; dsimp only [R] at hkC; omega
        · simp [ev5', hbits_eq, L, R, Nat.mul_assoc]
        · simp only [ev5', ev4', ev3', Env.set_ne _ _ h1, Env.set_ne _ _ h4, Env.set_ne _ _ h3]
          rw [hpC z h3 h4]; simp [ev1', Env.set_ne _ _ h2]
    obtain ⟨evB, kB, sB, hkB, hBB, hpB⟩ := hBitsStep
    have hBN : evB nN = n := (hpB _ (by decide) (by decide) (by decide) (by decide)).trans hVN
    have hBM : evB nM = m := (hpB _ (by decide) (by decide) (by decide) (by decide)).trans hVM
    have hBU : evB nU = U := (hpB _ (by decide) (by decide) (by decide) (by decide)).trans hVU'
    have hBKN : evB nKN = optRatNum κ := (hpB _ (by decide) (by decide) (by decide) (by decide)).trans hVKN
    have hBKD : evB nKD = optRatDen κ := (hpB _ (by decide) (by decide) (by decide) (by decide)).trans hVKD
    have hBDD : evB nDDen = δ.den := (hpB _ (by decide) (by decide) (by decide) (by decide)).trans hVDD
    have hBEp : evB nEpA = 0 := (hpB _ (by decide) (by decide) (by decide) (by decide)).trans hVEp
    have hBPi : evB nPiA = 1 := (hpB _ (by decide) (by decide) (by decide) (by decide)).trans hVPi
    have hBCV : evB nCVA = 2 := (hpB _ (by decide) (by decide) (by decide) (by decide)).trans hVCV
    have hBCE : evB nCEA = 3 := (hpB _ (by decide) (by decide) (by decide) (by decide)).trans hVCE
    have hB_W : nativeCutBitsOf bits x < W := by
      rw [hbits_eq]
      have h1 : bits.factor * (n + m + 1) * (Nat.clog 2 (2 * (2 + n + m + U)) + 1) ^ bits.degree ≤
          bits.factor * (4 * M + 4) * (8 * M + 16) ^ bits.degree :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_left (by omega) _)
      omega
    have hkN_W : optRatNum κ < W := by cases κ <;> simp [optRatNum, optRatMax] at hκ_M ⊢ <;> omega
    have hkD_W : optRatDen κ < W := by cases κ <;> simp [optRatDen, optRatMax] at hκ_M ⊢ <;> omega
    let secLen := 11 + (4 * m + 3 * n)
    have hsecLen_W : secLen < W := by omega
    let outHdr := [nativeCutBitsOf bits x, 2, 1, n, secLen, 3, 1, 6, n, m, U, 1, optRatNum κ, optRatDen κ]
    have w0 : Exec [] W (.writeOut (.var nBits)) ⟨evB, hp, [], []⟩ ⟨evB, hp, [], [nativeCutBitsOf bits x]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBB, hB_W])
    have w1 : Exec [] W (writeLitList [2, 1]) ⟨evB, hp, [], [nativeCutBitsOf bits x]⟩ ⟨evB, hp, [], [nativeCutBitsOf bits x, 2, 1]⟩ 3 :=
      writeLitList_exec [2, 1] _ (by intro a ha; simp at ha; omega)
    have w2 : Exec [] W (.writeOut (.var nN)) ⟨evB, hp, [], [nativeCutBitsOf bits x, 2, 1]⟩
        ⟨evB, hp, [], [nativeCutBitsOf bits x, 2, 1, n]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBN, show n < W by omega])
    have w2b : Exec [] W (.writeOut (.bin .add (.lit 11) (.bin .add (.bin .mul (.lit 4) (.var nM)) (.bin .mul (.lit 3) (.var nN)))))
        ⟨evB, hp, [], [nativeCutBitsOf bits x, 2, 1, n]⟩ ⟨evB, hp, [], [nativeCutBitsOf bits x, 2, 1, n, secLen]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, evalBinOp, hBN, hBM, show 11 < W by omega, show 4 < W by omega,
        h3W, show n < W by omega, show m < W by omega, show 4 * m < W by omega, show 3 * n < W by omega,
        show 4 * m + 3 * n < W by omega, hsecLen_W, secLen])
    have w3 : Exec [] W (writeLitList [3, 1, 6]) ⟨evB, hp, [], [nativeCutBitsOf bits x, 2, 1, n, secLen]⟩
        ⟨evB, hp, [], [nativeCutBitsOf bits x, 2, 1, n, secLen, 3, 1, 6]⟩ 4 :=
      writeLitList_exec [3, 1, 6] _ (by intro a ha; simp at ha; omega)
    have w4 : Exec [] W (.writeOut (.var nN)) ⟨evB, hp, [], [nativeCutBitsOf bits x, 2, 1, n, secLen, 3, 1, 6]⟩
        ⟨evB, hp, [], [nativeCutBitsOf bits x, 2, 1, n, secLen, 3, 1, 6, n]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBN, show n < W by omega])
    have w5 : Exec [] W (.writeOut (.var nM)) ⟨evB, hp, [], [nativeCutBitsOf bits x, 2, 1, n, secLen, 3, 1, 6, n]⟩
        ⟨evB, hp, [], [nativeCutBitsOf bits x, 2, 1, n, secLen, 3, 1, 6, n, m]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBM, show m < W by omega])
    have w6 : Exec [] W (.writeOut (.var nU)) ⟨evB, hp, [], [nativeCutBitsOf bits x, 2, 1, n, secLen, 3, 1, 6, n, m]⟩
        ⟨evB, hp, [], [nativeCutBitsOf bits x, 2, 1, n, secLen, 3, 1, 6, n, m, U]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBU, hU_W])
    have w7 : Exec [] W (.writeOut (.lit 1)) ⟨evB, hp, [], [nativeCutBitsOf bits x, 2, 1, n, secLen, 3, 1, 6, n, m, U]⟩
        ⟨evB, hp, [], [nativeCutBitsOf bits x, 2, 1, n, secLen, 3, 1, 6, n, m, U, 1]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, h1W])
    have w8 : Exec [] W (.writeOut (.var nKN)) ⟨evB, hp, [], [nativeCutBitsOf bits x, 2, 1, n, secLen, 3, 1, 6, n, m, U, 1]⟩
        ⟨evB, hp, [], [nativeCutBitsOf bits x, 2, 1, n, secLen, 3, 1, 6, n, m, U, 1, optRatNum κ]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBKN, hkN_W])
    have w9 : Exec [] W (.writeOut (.var nKD))
        ⟨evB, hp, [], [nativeCutBitsOf bits x, 2, 1, n, secLen, 3, 1, 6, n, m, U, 1, optRatNum κ]⟩
        ⟨evB, hp, [], outHdr⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBKD, hkD_W, outHdr])
    have hcv_M : ∀ v, (cV v).getD 0 ≤ M := fun v =>
      (foldr_max_ge_mem (List.mem_ofFn.mpr ⟨v, rfl⟩)).trans hcvF_M
    have hce_M : ∀ e, (cE e).getD 0 ≤ M := fun e =>
      (foldr_max_ge_mem (List.mem_map.mpr ⟨e, (Finset.mem_sort _).mpr (by simp), rfl⟩)).trans hceF_M
    have hw_M : ∀ v, w v ≤ M := fun v =>
      (foldr_max_ge_mem (List.mem_ofFn.mpr ⟨v, rfl⟩)).trans hwF_M
    obtain ⟨evEnd, kT, sT, hkT⟩ := emitScaledTablesStmt_exec (W := W) G hEuniv w cV cE evB outHdr
      (by omega) (by omega)
      (fun v => by have := hw_M v; omega) (fun v => by have := hcv_M v; omega) (fun e => by have := hce_M e; omega)
      (fun v => by
        have h1 : (cV v).getD 0 * δ.den ≤ (M + 4) ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul (by have := hcv_M v; omega) (by omega)
        omega)
      (fun e => by
        have h1 : (cE e).getD 0 * δ.den ≤ (M + 4) ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul (by have := hce_M e; omega) (by omega)
        omega)
      hBN hBM hBDD hBEp hBPi hBCV hBCE
    have hcv_sc : ∀ v, (scaledCV δ.den cV v).getD 0 = (cV v).getD 0 * δ.den := fun v => by
      unfold scaledCV; cases cV v <;> simp
    have hce_sc : ∀ e, (scaledCE δ.den cE e).getD 0 = (cE e).getD 0 * δ.den := fun e => by
      unfold scaledCE; cases cE e <;> simp
    have hout_eq : outHdr ++ [m] ++
        (List.ofFn fun e : Fin m =>
          let p := G.endpoints ⟨e, hEuniv ▸ Set.mem_univ e⟩;
          [3, p.1.val, p.2.val, (cE ⟨e, hEuniv ▸ Set.mem_univ e⟩).getD 0 * δ.den]).flatten ++
        [n] ++ (List.ofFn fun v : Fin n => [2, w v, (cV v).getD 0 * δ.den]).flatten =
        Code.encode (Value := ℕ) (nativeCutBitsOf bits x, (nativeCutMetaOf x, nativeCutInnerInOf x)) := by
      change _ = [nativeCutBitsOf bits x] ++ (Code.encode (Value := ℕ) (nativeCutMetaOf x) ++
        Code.encode (Value := ℕ) (nativeCutInnerInOf x))
      have hm_eq : nativeCutMetaOf x = [1, n] := by unfold nativeCutMetaOf; rw [if_pos hval]
      have hin_eq : nativeCutInnerInOf x = Code.encode (Value := ℕ)
          (mkCutData G hEuniv w (scaledCV δ.den cV) (scaledCE δ.den cE) (kappaToNatPair κ) U 1).sections := by
        unfold nativeCutInnerInOf; rw [hdata_eq]
      rw [hm_eq, hin_eq, code_list_nat, code_list_nat, code_cutSections_length, code_cutSections]
      have hsec_eq : secLen = 11 + 4 * m + 3 * n := by dsimp only [secLen]; omega
      simp only [outHdr, hsec_eq, mkCutData, hcv_sc, hce_sc,
        List.length_cons, List.length_nil, Fin.cast_eq_self,
        List.append_assoc, List.cons_append, List.nil_append]
      cases κ <;> rfl
    rw [hout_eq] at sT
    have hnm_len : n + m ≤ (Code.encode (Value := ℕ) x).length := by
      dsimp only [x] at hc; rw [hc]
      have hcardV : (G.vertexSet.toFinite.toFinset.sort.map Fin.val).length = n := by
        rw [List.length_map, Finset.length_sort, (set_eq_univ_iff_card_eq _).mp hNV.1]
      have hcardE : (G.edgeSet.toFinite.toFinset.sort.map Fin.val).length = m := by
        rw [List.length_map, Finset.length_sort, (set_eq_univ_iff_card_eq _).mp hNV.2.1]
      simp only [List.length_append, List.length_cons, List.length_nil, hcardV, hcardE]; omega
    rw [if_pos ⟨hNV.1, hNV.2.1⟩] at hkV
    refine ⟨_, _, .seq sP (.seq sE1 (.seq sE2 (.seq sE3 (.seq sV (.ifTrue (v := 1)
      (by simp [evalExpr, hV1, h1W]) (by decide)
      (.seq sB (.seq w0 (.seq w1 (.seq w2 (.seq w2b (.seq w3 (.seq w4 (.seq w5
        (.seq w6 (.seq w7 (.seq w8 (.seq w9 sT))))))))))))))))), ?_, rfl, rfl⟩
    have hbd1 : 4 * bits.degree ≤ 12 * bits.degree * ((Code.encode (Value := ℕ) x).length +
        (if nativeCutBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) := by
      have h1 : 1 ≤ ((Code.encode (Value := ℕ) x).length +
          (if nativeCutBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) := by omega
      have h2 := Nat.mul_le_mul_left (12 * bits.degree) h1; omega
    have hdist : (80 + 12 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
        (if nativeCutBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) =
        80 * ((Code.encode (Value := ℕ) x).length +
          (if nativeCutBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) +
        12 * bits.degree * ((Code.encode (Value := ℕ) x).length +
          (if nativeCutBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) := by ring
    have hlen_ge : 8 ≤ (Code.encode (Value := ℕ) x).length := by
      dsimp only [x] at hc; rw [hc]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
    omega
  · have hNNV : ¬ NativeValidCut G w cV cE κ δ := by simpa [isValidNativeCut, x] using hval
    have hV0 : evV nValid = 0 := by rw [hVV, if_neg (fun h => hNNV h.1)]
    let empLit := [0, 2, 0, 0] ++ Code.encode (Value := ℕ) (Code.encode (Value := ℕ) DirectedCutData.emptyData.sections)
    have hemp_eq : empLit = [0, 2, 0, 0, 17, 3, 1, 6, 2, 0, 1, 1, 1, 1, 0, 2, 2, 1, 1, 2, 1, 1] := by
      dsimp only [empLit]; rw [code_list_nat, code_emptyCutSections]; rfl
    have hemp_lt : ∀ a ∈ empLit, a < W := fun a ha => by rw [hemp_eq] at ha; simp at ha; omega
    have hemp_len : empLit.length = 22 := by rw [hemp_eq]; rfl
    have sInv := writeLitList_exec empLit ⟨evV, hp, [], []⟩ hemp_lt
    have hout_inv : [] ++ empLit = Code.encode (Value := ℕ) (nativeCutBitsOf bits x, (nativeCutMetaOf x, nativeCutInnerInOf x)) := by
      change empLit = [nativeCutBitsOf bits x] ++ (Code.encode (Value := ℕ) (nativeCutMetaOf x) ++
        Code.encode (Value := ℕ) (nativeCutInnerInOf x))
      have hb0 : nativeCutBitsOf bits x = 0 := by unfold nativeCutBitsOf; rw [if_neg hval]
      have hm0 : nativeCutMetaOf x = [0, 0] := by unfold nativeCutMetaOf; rw [if_neg hval]
      have hi0 : nativeCutInnerInOf x = Code.encode (Value := ℕ) DirectedCutData.emptyData.sections := by
        unfold nativeCutInnerInOf nativeCutInputOf; rw [dif_neg hval]
      rw [hb0, hm0, hi0, code_list_nat]; simp [empLit, List.append_assoc]
    rw [hout_inv] at sInv
    have hkV_len : kV ≤ 36 * ((Code.encode (Value := ℕ) x).length + 2) := by
      by_cases hVE : G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ
      · rw [if_pos hVE] at hkV
        have hnm : n + m ≤ (Code.encode (Value := ℕ) x).length := by
          dsimp only [x] at hc; rw [hc]
          have hcardV : (G.vertexSet.toFinite.toFinset.sort.map Fin.val).length = n := by
            rw [List.length_map, Finset.length_sort, (set_eq_univ_iff_card_eq _).mp hVE.1]
          have hcardE : (G.edgeSet.toFinite.toFinset.sort.map Fin.val).length = m := by
            rw [List.length_map, Finset.length_sort, (set_eq_univ_iff_card_eq _).mp hVE.2]
          simp only [List.length_append, List.length_cons, List.length_nil, hcardV, hcardE]; omega
        omega
      · rw [if_neg hVE] at hkV; omega
    refine ⟨_, _, .seq sP (.seq sE1 (.seq sE2 (.seq sE3 (.seq sV (.ifFalse
      (by simp [evalExpr, hV0, show 0 < W by omega]) sInv))))), ?_, rfl, rfl⟩
    have hdist : 80 * ((Code.encode (Value := ℕ) x).length + 1) ≤
        (80 + 12 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
          (if nativeCutBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hlen_ge : 8 ≤ (Code.encode (Value := ℕ) x).length := by
      dsimp only [x] at hc; rw [hc]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
    omega

/-! ## 7. `preNativeOptProg` -/

def preNativeOptProg (bits : Budget) : Prog where
  procs := []
  mainLocals := 40
  main :=
    .seq parseNativeCutStmt
      (.seq (.readIn nESign)
        (.seq (.readIn nENum)
          (.seq (.readIn nEDen)
            (.seq validateScaleStmt
              (.ifThenElse (.var nValid)
                (.seq (.setVar nEps (.bin .div (.bin .mul (.var nENum) (.var nU)) (.var nEDen)))
                  (.seq
                    (if bits.factor = 0 then .setVar nBits (.lit 0)
                     else
                       .seq (.setVar nR (.bin .mul (.lit 2) (.bin .add (.lit 2) (.bin .add (.var nN) (.bin .add (.var nM) (.var nU))))))
                         (.seq (PreCodec.computeClog2 nR nLog nPow)
                           (.seq (.setVar nLog (.bin .add (.var nLog) (.lit 1)))
                             (.seq (powConst nLog nPow bits.degree)
                               (.seq (.setVar nQ (.bin .add (.bin .div (.var nU) (.var nEps)) (.lit 1)))
                                 (.seq (powConst nQ nSize 7)
                                   (.setVar nBits (.bin .mul (.lit bits.factor)
                                     (.bin .mul (.bin .mul (.bin .add (.bin .add (.var nN) (.var nM)) (.lit 1)) (.var nSize))
                                       (.var nPow))))))))))
                    (.seq (.writeOut (.var nBits))
                      (.seq (writeLitList [4, 1])
                        (.seq (.writeOut (.var nN))
                          (.seq (.writeOut (.var nDDen))
                            (.seq (.writeOut (.var nU))
                              (.seq (.writeOut (.bin .add (.lit 12) (.bin .add (.bin .mul (.lit 4) (.var nM)) (.bin .mul (.lit 3) (.var nN)))))
                                (.seq (writeLitList [3, 1, 7])
                                  (.seq (.writeOut (.var nN))
                                    (.seq (.writeOut (.var nM))
                                      (.seq (.writeOut (.var nU))
                                        (.seq (.writeOut (.var nEps))
                                          (.seq (.writeOut (.lit 1))
                                            (.seq (.writeOut (.var nKN))
                                              (.seq (.writeOut (.var nKD))
                                                emitScaledTablesStmt))))))))))))))))
                (writeLitList ([0, 2, 0, 0] ++ Code.encode (Value := ℕ) (Code.encode (Value := ℕ) DirectedSpectralData.emptyData.sections))))))))

theorem preNativeOptProg_wf (bits : Budget) : (preNativeOptProg bits).wf := by
  refine ⟨?_, ?_, by simp [preNativeOptProg]⟩
  · change (preNativeOptProg bits).main.maxVar ≤ 40
    have h1 := parseNativeCutStmt_maxVar
    have h2 := validateScaleStmt_maxVar
    have h3 := emitScaledTablesStmt_maxVar
    have h4 := computeClog2_maxVar
    have h5 := powConst_nLog_maxVar bits.degree
    have h6 := powConst_nQ_maxVar
    have h7 := writeLitList_maxVar [4, 1]
    have h8 := writeLitList_maxVar [3, 1, 7]
    have h9 := writeLitList_maxVar ([0, 2, 0, 0] ++ Code.encode (Value := ℕ) (Code.encode (Value := ℕ) DirectedSpectralData.emptyData.sections))
    dsimp only [preNativeOptProg]
    split_ifs <;>
    · simp only [Stmt.maxVar, Expr.maxVar]
      repeat (first | refine max_le ?_ ?_ | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | exact h8 | exact h9 | decide)
  · unfold preNativeOptProg
    split_ifs <;>
      simp [parseNativeCutStmt_wf, validateScaleStmt_wf, emitScaledTablesStmt_wf,
        PreCodec.computeClog2_wf, powConst_wf, writeLitList_wf, Stmt.wfCalls]

/-- Word-size bound for `preNativeOptProg bits`. -/
noncomputable def WPreNativeOpt (bits : Budget) (x : NativeOptInput) : ℕ :=
  let M := inputMetric x
  max ((bits.factor + 1) * (4 * M + 4) * (2 * M + 4) ^ 7 * (8 * M + 16) ^ bits.degree + 40)
      ((M + 4) ^ 9 + 200)

theorem WPreNativeOpt_poly (bits : Budget) :
    ∃ C d : ℕ, ∀ x : NativeOptInput, WPreNativeOpt bits x ≤ C * (inputMetric x + 2) ^ d := by
  let d := max (bits.degree + 8) 9
  refine ⟨(bits.factor + 1) * 4 * 2 ^ 7 * 8 ^ bits.degree + 2 ^ 9 + 300, d, fun x => ?_⟩
  set M := inputMetric x
  have h1 : 4 * M + 4 ≤ 4 * (M + 2) := by omega
  have h2 : 2 * M + 4 ≤ 2 * (M + 2) := by omega
  have h3 : 8 * M + 16 ≤ 8 * (M + 2) := by omega
  have hpow7 : (2 * M + 4) ^ 7 ≤ 2 ^ 7 * (M + 2) ^ 7 := by
    calc (2 * M + 4) ^ 7 ≤ (2 * (M + 2)) ^ 7 := Nat.pow_le_pow_left h2 7
      _ = 2 ^ 7 * (M + 2) ^ 7 := Nat.mul_pow _ _ _
  have hpowD : (8 * M + 16) ^ bits.degree ≤ 8 ^ bits.degree * (M + 2) ^ bits.degree := by
    calc (8 * M + 16) ^ bits.degree ≤ (8 * (M + 2)) ^ bits.degree := Nat.pow_le_pow_left h3 _
      _ = 8 ^ bits.degree * (M + 2) ^ bits.degree := Nat.mul_pow _ _ _
  have hterm1 : (bits.factor + 1) * (4 * M + 4) * (2 * M + 4) ^ 7 * (8 * M + 16) ^ bits.degree ≤
      ((bits.factor + 1) * 4 * 2 ^ 7 * 8 ^ bits.degree) * (M + 2) ^ d := by
    have hdp : (M + 2) ^ (bits.degree + 8) ≤ (M + 2) ^ d := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    calc (bits.factor + 1) * (4 * M + 4) * (2 * M + 4) ^ 7 * (8 * M + 16) ^ bits.degree
        ≤ (bits.factor + 1) * (4 * (M + 2)) * (2 ^ 7 * (M + 2) ^ 7) * (8 ^ bits.degree * (M + 2) ^ bits.degree) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) hpow7) hpowD
      _ = ((bits.factor + 1) * 4 * 2 ^ 7 * 8 ^ bits.degree) * (M + 2) ^ (bits.degree + 8) := by
          rw [show bits.degree + 8 = bits.degree + 7 + 1 by omega, pow_succ, pow_add]; ring
      _ ≤ ((bits.factor + 1) * 4 * 2 ^ 7 * 8 ^ bits.degree) * (M + 2) ^ d := Nat.mul_le_mul_left _ hdp
  have hterm2 : (M + 4) ^ 9 ≤ 2 ^ 9 * (M + 2) ^ d := by
    have hdp : (M + 2) ^ 9 ≤ (M + 2) ^ d := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    calc (M + 4) ^ 9 ≤ (2 * (M + 2)) ^ 9 := Nat.pow_le_pow_left (by omega) 9
      _ = 2 ^ 9 * (M + 2) ^ 9 := Nat.mul_pow _ _ _
      _ ≤ 2 ^ 9 * (M + 2) ^ d := Nat.mul_le_mul_left _ hdp
  have hp1 : 1 ≤ (M + 2) ^ d := Nat.pow_pos (by omega)
  have hdist : ((bits.factor + 1) * 4 * 2 ^ 7 * 8 ^ bits.degree + 2 ^ 9 + 300) * (M + 2) ^ d =
      ((bits.factor + 1) * 4 * 2 ^ 7 * 8 ^ bits.degree) * (M + 2) ^ d + 2 ^ 9 * (M + 2) ^ d + 300 * (M + 2) ^ d := by ring
  have h300 : 300 ≤ 300 * (M + 2) ^ d := Nat.le_mul_of_pos_right 300 hp1
  change max ((bits.factor + 1) * (4 * M + 4) * (2 * M + 4) ^ 7 * (8 * M + 16) ^ bits.degree + 40) ((M + 4) ^ 9 + 200) ≤ _
  omega

private theorem preNativeOpt_valid_steps (n m a b d e l t deg : ℕ)
    (ha : a ≤ 14 * l + 40) (hb : b ≤ 36 * (n + m + 2)) (hd : d ≤ 3 * t + 4 * deg + 45)
    (he : e ≤ 12 * (n + m + 1)) (hnm : n + m ≤ l) (hl : 10 ≤ l)
    (hdeg : 4 * deg ≤ 12 * deg * (l + t + 1)) :
    a + b + d + e + 24 ≤ (80 + 12 * deg) * (l + t + 1) := by
  have h1 : (80 + 12 * deg) * (l + t + 1) = 80 * (l + t + 1) + 12 * deg * (l + t + 1) := by ring
  omega

private theorem preNativeOpt_invalid_steps (a b l t deg : ℕ)
    (ha : a ≤ 14 * l + 40) (hb : b ≤ 36 * (l + 2)) (hl : 10 ≤ l) :
    a + b + 28 ≤ (80 + 12 * deg) * (l + t + 1) := by
  have h1 : 80 * (l + 1) ≤ (80 + 12 * deg) * (l + t + 1) := Nat.mul_le_mul (by omega) (by omega)
  omega

set_option maxHeartbeats 3200000 in
theorem preNativeOptProg_exec (bits : Budget) (x : NativeOptInput) :
    ∃ st steps,
      Exec (preNativeOptProg bits).procs (WPreNativeOpt bits x) (preNativeOptProg bits).main
        ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩ st steps ∧
      steps ≤ (80 + 12 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
        (if nativeOptBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) ∧
      st.inStream = [] ∧
      st.outStream = Code.encode (Value := ℕ) (nativeOptBitsOf bits x, (nativeOptMetaOf x, nativeOptInnerInOf x)) := by
  classical
  rcases x with ⟨⟨n, m, G, w, cV, cE, κ, δ⟩, ε⟩
  set c : NativeCutInput := ⟨n, m, G, w, cV, cE, κ, δ⟩
  set x : NativeOptInput := (c, ε)
  set W := WPreNativeOpt bits x
  set M := inputMetric x
  have hM_pow : ∀ p, p ≤ 9 → (M + 4) ^ p + 200 ≤ W := fun p hp =>
    le_trans (Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) hp) 200) (le_max_right _ _)
  have hW_bits : (bits.factor + 1) * (4 * M + 4) * (2 * M + 4) ^ 7 * (8 * M + 16) ^ bits.degree + 40 ≤ W :=
    le_max_left _ _
  have hlen_M : (Code.encode (Value := ℕ) x).length ≤ M := length_le_inputMetric x
  have hmem_M : ∀ a ∈ Code.encode (Value := ℕ) x, a ≤ M := fun a ha => le_inputMetric x ha
  have h1W : 1 < W := by have := hM_pow 1 (by decide); rw [pow_one] at this; omega
  have h2W : 2 < W := by have := hM_pow 1 (by decide); rw [pow_one] at this; omega
  have h3W : 3 < W := by have := hM_pow 1 (by decide); rw [pow_one] at this; omega
  have h4W : 4 < W := by have := hM_pow 1 (by decide); rw [pow_one] at this; omega
  have hM2 : (M + 4) ^ 2 + 100 < W := by have := hM_pow 2 (by decide); omega
  have hM4 : (M + 4) ^ 4 + 100 < W := by have := hM_pow 4 (by decide); omega
  have hW_lin : 16 * M + 116 < W := by
    have h4 := hM_pow 4 (by decide)
    have : 16 * M + 116 < (M + 4) ^ 4 + 200 := by
      have : (M + 4) ^ 4 = M ^ 4 + 16 * M ^ 3 + 96 * M ^ 2 + 256 * M + 256 := by ring
      omega
    omega
  have hcode_split : Code.encode (Value := ℕ) x =
      Code.encode (Value := ℕ) c ++ [if ε.num < 0 then 1 else 0, ε.num.natAbs, ε.den] :=
    code_nativeOptInput x
  have hc_len : (Code.encode (Value := ℕ) c).length + 3 = (Code.encode (Value := ℕ) x).length := by
    rw [hcode_split, List.length_append]; simp
  have hcomp_c : ∀ a ∈ Code.encode (Value := ℕ) c, a ≤ M := fun a ha =>
    hmem_M a (by rw [hcode_split]; exact List.mem_append_left _ ha)
  have hW_parse : 2 * (Code.encode (Value := ℕ) c).length + 20 < W := by omega
  have hvals_parse : ∀ a ∈ Code.encode (Value := ℕ) c, a + 4 < W := fun a ha => by
    have := hcomp_c a ha; have := hM_pow 1 (by decide); rw [pow_one] at this; omega
  obtain ⟨evP, kP, sP, hkP, hPN, hPM, hPVC, hPEC, hPEp, hPPi, hPCV, hPCE, hPKN, hPKD, hPZF, hPDS, hPDN, hPDD⟩ :=
    parseNativeCutStmt_exec (W := W) c [if ε.num < 0 then 1 else 0, ε.num.natAbs, ε.den] hW_parse hvals_parse
  let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
    let p := G.endpoints e; [p.1.val, p.2.val]).flatten
  let piList := List.ofFn w
  let cVList := List.ofFn fun v : Fin n => (cV v).getD 0
  let cEList := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (cE e).getD 0
  let hp := [epFlat.toArray, piList.toArray, cVList.toArray, cEList.toArray]
  let eSgn := if ε.num < 0 then 1 else 0
  have heSgnW : eSgn < W := by dsimp only [eSgn]; split_ifs <;> omega
  have heNum_M : ε.num.natAbs ≤ M := hmem_M ε.num.natAbs (by rw [hcode_split]; simp)
  have heDen_M : ε.den ≤ M := hmem_M ε.den (by rw [hcode_split]; simp)
  let ev1 := evP.set nESign eSgn
  let ev2 := ev1.set nENum ε.num.natAbs
  let ev3 := ev2.set nEDen ε.den
  have sE1 : Exec [] W (.readIn nESign) ⟨evP, hp, [eSgn, ε.num.natAbs, ε.den], []⟩ ⟨ev1, hp, [ε.num.natAbs, ε.den], []⟩ 1 :=
    .readIn _ rfl heSgnW
  have sE2 : Exec [] W (.readIn nENum) ⟨ev1, hp, [ε.num.natAbs, ε.den], []⟩ ⟨ev2, hp, [ε.den], []⟩ 1 :=
    .readIn _ rfl (by have := hM_pow 1 (by decide); rw [pow_one] at this; omega)
  have sE3 : Exec [] W (.readIn nEDen) ⟨ev2, hp, [ε.den], []⟩ ⟨ev3, hp, [], []⟩ 1 :=
    .readIn _ rfl (by have := hM_pow 1 (by decide); rw [pow_one] at this; omega)
  have hc := code_nativeCutInput c
  have hn_M : n ≤ M := hcomp_c n (by dsimp only [c] at hc; rw [hc]; simp)
  have hm_M : m ≤ M := hcomp_c m (by dsimp only [c] at hc; rw [hc]; simp)
  have hdnum_M : δ.num.natAbs ≤ M := hcomp_c δ.num.natAbs (by dsimp only [c] at hc; rw [hc]; simp)
  have hdden_M : δ.den ≤ M := hcomp_c δ.den (by dsimp only [c] at hc; rw [hc]; simp)
  have hwF_M : piList.foldr max 0 ≤ M := foldr_max_le_all fun a ha => by
    rcases List.mem_ofFn.mp ha with ⟨v, rfl⟩
    apply hcomp_c (w v); dsimp only [c] at hc; rw [hc]; simp
  have hcvF_M : cVList.foldr max 0 ≤ M := foldr_max_le_all fun a ha => by
    rcases List.mem_ofFn.mp ha with ⟨v, rfl⟩
    cases hcv : cV v with
    | none => simp [hcv]
    | some k =>
      simp only [hcv, Option.getD_some]
      apply hcomp_c k
      dsimp only [c] at hc; rw [hc]
      simp only [List.mem_append, List.mem_cons, List.mem_flatten, List.mem_map, List.mem_ofFn]
      left; left; left; right; right
      exact ⟨[1, k], ⟨some k, ⟨v, hcv⟩, rfl⟩, by simp⟩
  have hceF_M : cEList.foldr max 0 ≤ M := foldr_max_le_all fun a ha => by
    rcases List.mem_map.mp ha with ⟨e, he, rfl⟩
    cases hce : cE e with
    | none => simp [hce]
    | some k =>
      simp only [hce, Option.getD_some]
      apply hcomp_c k
      dsimp only [c] at hc; rw [hc]
      simp only [List.mem_append, List.mem_cons, List.mem_flatten, List.mem_map]
      left; left; right; right
      exact ⟨[1, k], ⟨some k, ⟨e, he, hce⟩, rfl⟩, by simp⟩
  have hκ_M : optRatMax κ ≤ M + 1 := by
    cases hκ : κ with
    | none => simp [optRatMax]
    | some q =>
      have h1 : q.num.natAbs ≤ M := hcomp_c q.num.natAbs (by dsimp only [c] at hc; rw [hc]; simp [hκ])
      have h2 : q.den ≤ M := hcomp_c q.den (by dsimp only [c] at hc; rw [hc]; simp [hκ])
      simp [optRatMax]; omega
  have hW_val : (max (max (max n m) (max (max δ.num.natAbs δ.den) (max ε.num.natAbs ε.den)))
      (max ((List.ofFn w).foldr max 0)
        (max ((List.ofFn fun v => (cV v).getD 0).foldr max 0)
          (max (((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (cE e).getD 0).foldr max 0)
            (optRatMax κ)))) + 4) ^ 4 + 100 < W := by
    dsimp only [piList, cVList, cEList] at hwF_M hcvF_M hceF_M
    have h1 : max (max (max n m) (max (max δ.num.natAbs δ.den) (max ε.num.natAbs ε.den)))
        (max ((List.ofFn w).foldr max 0)
          (max ((List.ofFn fun v => (cV v).getD 0).foldr max 0)
            (max (((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (cE e).getD 0).foldr max 0)
              (optRatMax κ)))) ≤ M + 1 := by omega
    have h2 : (M + 1 + 4) ^ 4 ≤ (M + 4) ^ 6 := by
      have hle : M + 1 + 4 ≤ 2 * (M + 4) := by omega
      have h4 : 2 ^ 4 ≤ (M + 4) ^ 2 := by
        have : 4 ≤ M + 4 := by omega
        calc 2 ^ 4 = 4 * 4 := by decide
          _ ≤ (M + 4) * (M + 4) := Nat.mul_le_mul this this
          _ = (M + 4) ^ 2 := (sq _).symm
      calc (M + 1 + 4) ^ 4 ≤ (2 * (M + 4)) ^ 4 := Nat.pow_le_pow_left hle 4
        _ = 2 ^ 4 * (M + 4) ^ 4 := Nat.mul_pow _ _ _
        _ ≤ (M + 4) ^ 2 * (M + 4) ^ 4 := Nat.mul_le_mul_right _ h4
        _ = (M + 4) ^ 6 := by rw [← Nat.pow_add]
    have := hM_pow 6 (by decide)
    have hmono := Nat.pow_le_pow_left (Nat.add_le_add_right h1 4) 4
    omega
  obtain ⟨evV, kV, sV, hkV, hVV, hVU, hpV⟩ := validateScaleStmt_exec (W := W) G w cV cE κ δ ε ev3 [] []
    hW_val (by simp [ev3, ev2, ev1, hPN]) (by simp [ev3, ev2, ev1, hPM])
    (by simp [ev3, ev2, ev1, hPVC]) (by simp [ev3, ev2, ev1, hPEC])
    (by simp [ev3, ev2, ev1, hPEp]) (by simp [ev3, ev2, ev1, hPPi])
    (by simp [ev3, ev2, ev1, hPCV]) (by simp [ev3, ev2, ev1, hPCE])
    (by simp [ev3, ev2, ev1, hPKN]) (by simp [ev3, ev2, ev1, hPKD])
    (by simp [ev3, ev2, ev1, hPZF]) (by simp [ev3, ev2, ev1, hPDS])
    (by simp [ev3, ev2, ev1, hPDN]) (by simp [ev3, ev2, ev1, hPDD])
    (by simp [ev3, ev2, ev1, eSgn]) (by simp [ev3, ev2]) (by simp [ev3])
  have hVN : evV nN = n := (hpV _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [ev3, ev2, ev1, hPN])
  have hVM : evV nM = m := (hpV _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [ev3, ev2, ev1, hPM])
  have hVKN : evV nKN = optRatNum κ := (hpV _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [ev3, ev2, ev1, hPKN])
  have hVKD : evV nKD = optRatDen κ := (hpV _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [ev3, ev2, ev1, hPKD])
  have hVDD : evV nDDen = δ.den := (hpV _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [ev3, ev2, ev1, hPDD])
  have hVEN : evV nENum = ε.num.natAbs := (hpV _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [ev3, ev2])
  have hVED : evV nEDen = ε.den := (hpV _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [ev3])
  have hVEp : evV nEpA = 0 := (hpV _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [ev3, ev2, ev1, hPEp])
  have hVPi : evV nPiA = 1 := (hpV _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [ev3, ev2, ev1, hPPi])
  have hVCV : evV nCVA = 2 := (hpV _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [ev3, ev2, ev1, hPCV])
  have hVCE : evV nCEA = 3 := (hpV _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [ev3, ev2, ev1, hPCE])
  by_cases hval : isValidNativeOpt x = true
  · have hVO : NativeValidOpt x := by simpa [isValidNativeOpt] using hval
    have hVO' : NativeValidCut G w cV cE κ δ ∧ 0 < ε ∧ ε ≤ 1 := hVO
    have hV1 : evV nValid = 1 := by rw [hVV, if_pos hVO']
    set U := nativeU ε.den G w cV cE κ δ
    have hVU' : evV nU = U := hVU hV1
    have hU_M : U ≤ 2 * M + 2 := by
      dsimp only [piList, cVList, cEList] at hwF_M hcvF_M hceF_M
      dsimp only [U, nativeU]; cases hκ : κ with
      | none => simp only [hκ, optRatNum, optRatDen]; omega
      | some q =>
        have h1 : q.num.natAbs ≤ M := hcomp_c q.num.natAbs (by dsimp only [c] at hc; rw [hc]; simp [hκ])
        have h2 : q.den ≤ M := hcomp_c q.den (by dsimp only [c] at hc; rw [hc]; simp [hκ])
        simp only [hκ, optRatNum, optRatDen]; omega
    have hU_W : U < W := by omega
    have hU2 : 2 * ε.den ≤ U := by dsimp only [U, nativeU]; omega
    have heBnd := nativeEps_bounds hVO.2.1 hVO.2.2 hU2
    set epsI := nativeEps U ε
    have heps_W : epsI < W := by omega
    have hmul_W : ε.num.natAbs * U < W := by
      have h1 : ε.num.natAbs * U ≤ (M + 4) * (2 * (M + 4)) := Nat.mul_le_mul (by omega) (by omega)
      have h2 : (M + 4) * (2 * (M + 4)) ≤ (M + 4) ^ 3 := by
        have : 2 ≤ M + 4 := by omega
        calc (M + 4) * (2 * (M + 4)) = 2 * (M + 4) * (M + 4) := by ring
          _ ≤ (M + 4) * (M + 4) * (M + 4) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
          _ = (M + 4) ^ 3 := by ring
      have := hM_pow 3 (by decide); omega
    let evE0 := evV.set nEps epsI
    have sEps : Exec [] W (.setVar nEps (.bin .div (.bin .mul (.var nENum) (.var nU)) (.var nEDen)))
        ⟨evV, hp, [], []⟩ ⟨evE0, hp, [], []⟩ 1 :=
      .setVar _ (by simp [evalExpr, evalBinOp, hVEN, hVU', hVED, hU_W, hmul_W, heps_W,
        show ε.num.natAbs < W by have := hM_pow 1 (by decide); rw [pow_one] at this; omega,
        show ε.den < W by have := hM_pow 1 (by decide); rw [pow_one] at this; omega,
        Nat.ne_of_gt ε.den_pos, epsI, nativeEps])
    have hEuniv : G.edgeSet = Set.univ := hVO.1.2.1
    have hdata_eq : (nativeOptInputOf x).1 =
        (mkCutData G hEuniv w (scaledCV δ.den cV) (scaledCE δ.den cE) (kappaToNatPair κ) U 1).toSpectralData epsI := by
      unfold nativeOptInputOf; rw [dif_pos hval]
    have hbits_eq : nativeOptBitsOf bits x =
        bits.factor * ((n + m + 1) * (U / epsI + 1) ^ 7) * (Nat.clog 2 (2 * (2 + n + m + U)) + 1) ^ bits.degree := by
      unfold nativeOptBitsOf; rw [if_pos hval]
      unfold Budget.eval BlockConvexFlow.Word.logScale
      change bits.factor * (((nativeOptInputOf x).1.n + (nativeOptInputOf x).1.m + 1) *
          ((nativeOptInputOf x).1.U / (nativeOptInputOf x).1.eps + 1) ^ 7) *
        (Nat.clog 2 (nativeOptInputOf x).1.R + 1) ^ bits.degree = _
      rw [hdata_eq]; rfl
    have hcl_logIn : Nat.clog 2 (2 * (2 + n + m + U)) ≤ TDMachine.logInputSize x + 5 := by
      change Nat.clog 2 (2 * (2 + n + m + U)) ≤ Nat.log 2 M + 1 + 5
      have hM_lt : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by decide) M
      have hle : 2 * (2 + n + m + U) ≤ 2 ^ (Nat.log 2 M + 6) := by
        have h1 : 2 * (2 + n + m + U) ≤ 16 * (M + 1) := by omega
        have h2 : 16 * (M + 1) ≤ 16 * 2 ^ (Nat.log 2 M + 1) := Nat.mul_le_mul_left 16 hM_lt
        have h3 : 16 * 2 ^ (Nat.log 2 M + 1) = 2 ^ (Nat.log 2 M + 5) := by
          rw [show (16 : ℕ) = 2 ^ 4 by decide, ← Nat.pow_add]; congr 1; omega
        have h4 : 2 ^ (Nat.log 2 M + 5) ≤ 2 ^ (Nat.log 2 M + 6) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      exact (Nat.clog_le_iff_le_pow (by decide)).mpr hle
    have hcl_M : Nat.clog 2 (2 * (2 + n + m + U)) ≤ 8 * M + 15 := by
      have h1 : Nat.clog 2 (2 * (2 + n + m + U)) ≤ 2 * (2 + n + m + U) := clog2_le_self _
      omega
    have hBitsStep : ∃ evB kB,
        Exec [] W (if bits.factor = 0 then .setVar nBits (.lit 0)
          else
            .seq (.setVar nR (.bin .mul (.lit 2) (.bin .add (.lit 2) (.bin .add (.var nN) (.bin .add (.var nM) (.var nU))))))
              (.seq (PreCodec.computeClog2 nR nLog nPow)
                (.seq (.setVar nLog (.bin .add (.var nLog) (.lit 1)))
                  (.seq (powConst nLog nPow bits.degree)
                    (.seq (.setVar nQ (.bin .add (.bin .div (.var nU) (.var nEps)) (.lit 1)))
                      (.seq (powConst nQ nSize 7)
                        (.setVar nBits (.bin .mul (.lit bits.factor)
                          (.bin .mul (.bin .mul (.bin .add (.bin .add (.var nN) (.var nM)) (.lit 1)) (.var nSize))
                            (.var nPow))))))))))
          ⟨evE0, hp, [], []⟩ ⟨evB, hp, [], []⟩ kB ∧
        kB ≤ 3 * (if nativeOptBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 4 * bits.degree + 45 ∧
        evB nBits = nativeOptBitsOf bits x ∧
        (∀ z, z ≠ nBits → z ≠ nSize → z ≠ nQ → z ≠ nPow → z ≠ nLog → z ≠ nR → evB z = evE0 z) := by
      by_cases hf0 : bits.factor = 0
      · rw [if_pos hf0]
        refine ⟨evE0.set nBits 0, 1, .setVar _ (by simp [evalExpr, show 0 < W by omega]), by omega,
          by simp [hbits_eq, hf0], fun z h1 _ _ _ _ _ => Env.set_ne _ _ h1⟩
      · rw [if_neg hf0]
        have hf1 : 1 ≤ bits.factor := Nat.pos_of_ne_zero hf0
        have hbits_pos : 0 < nativeOptBitsOf bits x := by
          rw [hbits_eq]
          exact Nat.mul_pos (Nat.mul_pos hf1 (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _))))
            (Nat.pow_pos (Nat.succ_pos _))
        have hbits_ne0 : nativeOptBitsOf bits x ≠ 0 := Nat.ne_of_gt hbits_pos
        let R := 2 * (2 + n + m + U)
        have hRW : 2 * R + 2 < W := by
          have h1 : R ≤ 8 * M + 8 := by dsimp only [R]; omega
          have h4 := hM_pow 4 (by decide)
          have : (M + 4) ^ 4 = M ^ 4 + 16 * M ^ 3 + 96 * M ^ 2 + 256 * M + 256 := by ring
          omega
        let ev1' := evE0.set nR R
        have sr : Exec [] W (.setVar nR (.bin .mul (.lit 2) (.bin .add (.lit 2) (.bin .add (.var nN) (.bin .add (.var nM) (.var nU))))))
            ⟨evE0, hp, [], []⟩ ⟨ev1', hp, [], []⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, evE0, hVN, hVM, hVU', h2W, show n < W by omega, show m < W by omega,
            hU_W, show m + U < W by omega, show n + (m + U) < W by omega, show 2 + (n + (m + U)) < W by omega,
            show 2 * (2 + (n + (m + U))) < W by omega, show 2 * (2 + (n + (m + U))) = R by dsimp [R]; omega,
            show R < W by omega])
        obtain ⟨ev2', kC, sC, hkC, hLog2, hpC⟩ := PreCodec.computeClog2_exec (W := W) (x := R) (xV := nR) (resV := nLog) (powV := nPow)
          (st := ⟨ev1', hp, [], []⟩) (by decide) (by decide) (by decide) (by dsimp [R]; omega) hRW (by simp [ev1'])
        let L := Nat.clog 2 R + 1
        have hL_le : L ≤ 8 * M + 16 := by dsimp only [L, R]; omega
        have hL_W : L < W := by omega
        let ev3' := ev2'.set nLog L
        have sL : Exec [] W (.setVar nLog (.bin .add (.var nLog) (.lit 1))) ⟨ev2', hp, [], []⟩ ⟨ev3', hp, [], []⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, hLog2, show Nat.clog 2 R < W by omega, h1W, hL_W, L])
        have hPow_W : L ^ bits.degree + 1 < W := by
          have h1 : L ^ bits.degree ≤ (8 * M + 16) ^ bits.degree := Nat.pow_le_pow_left hL_le _
          have hp7 : 1 ≤ (2 * M + 4) ^ 7 := Nat.pow_pos (by omega)
          have h2 : L ^ bits.degree ≤ (bits.factor + 1) * (4 * M + 4) * (2 * M + 4) ^ 7 * (8 * M + 16) ^ bits.degree := by
            calc L ^ bits.degree = 1 * 1 * 1 * L ^ bits.degree := by ring
              _ ≤ (bits.factor + 1) * (4 * M + 4) * (2 * M + 4) ^ 7 * (8 * M + 16) ^ bits.degree :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hp7) h1
          omega
        have sPow := powConst_exec (W := W) (b := L) (baseV := nLog) (resV := nPow) (st := ⟨ev3', hp, [], []⟩)
          (by decide) bits.degree (by omega) hPow_W (by simp [ev3'])
        let ev4' := ev3'.set nPow (L ^ bits.degree)
        let Q := U / epsI + 1
        have hQ_le : Q ≤ 2 * M + 4 := by have := Nat.div_le_self U epsI; dsimp only [Q]; omega
        have hQ_W : Q < W := by omega
        have h4U : ev4' nU = U := by
          simp only [ev4', ev3', Env.set_ne _ _ (by decide : nU ≠ nPow), Env.set_ne _ _ (by decide : nU ≠ nLog)]
          rw [hpC _ (by decide) (by decide)]; simp [ev1', evE0, hVU']
        have h4Eps : ev4' nEps = epsI := by
          simp only [ev4', ev3', Env.set_ne _ _ (by decide : nEps ≠ nPow), Env.set_ne _ _ (by decide : nEps ≠ nLog)]
          rw [hpC _ (by decide) (by decide)]; simp [ev1', evE0]
        let ev5' := ev4'.set nQ Q
        have sQ : Exec [] W (.setVar nQ (.bin .add (.bin .div (.var nU) (.var nEps)) (.lit 1)))
            ⟨ev4', hp, [], []⟩ ⟨ev5', hp, [], []⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, h4U, h4Eps, hU_W, heps_W, show epsI ≠ 0 by omega,
            show U / epsI < W by have := Nat.div_le_self U epsI; omega, h1W, hQ_W, Q])
        have hQ7_W : Q ^ 7 + 1 < W := by
          have h1 : Q ^ 7 ≤ (2 * M + 4) ^ 7 := Nat.pow_le_pow_left hQ_le 7
          have hpD : 1 ≤ (8 * M + 16) ^ bits.degree := Nat.pow_pos (by omega)
          have h2 : Q ^ 7 ≤ (bits.factor + 1) * (4 * M + 4) * (2 * M + 4) ^ 7 * (8 * M + 16) ^ bits.degree := by
            calc Q ^ 7 = 1 * 1 * Q ^ 7 * 1 := by ring
              _ ≤ (bits.factor + 1) * (4 * M + 4) * (2 * M + 4) ^ 7 * (8 * M + 16) ^ bits.degree :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) h1) hpD
          omega
        have sPowQ := powConst_exec (W := W) (b := Q) (baseV := nQ) (resV := nSize) (st := ⟨ev5', hp, [], []⟩)
          (by decide) 7 (Nat.succ_pos _) hQ7_W (by simp [ev5'])
        let ev6' := ev5'.set nSize (Q ^ 7)
        have h6N : ev6' nN = n := by
          simp only [ev6', ev5', ev4', ev3', Env.set_ne _ _ (by decide : nN ≠ nSize), Env.set_ne _ _ (by decide : nN ≠ nQ),
            Env.set_ne _ _ (by decide : nN ≠ nPow), Env.set_ne _ _ (by decide : nN ≠ nLog)]
          rw [hpC _ (by decide) (by decide)]; simp [ev1', evE0, hVN]
        have h6M : ev6' nM = m := by
          simp only [ev6', ev5', ev4', ev3', Env.set_ne _ _ (by decide : nM ≠ nSize), Env.set_ne _ _ (by decide : nM ≠ nQ),
            Env.set_ne _ _ (by decide : nM ≠ nPow), Env.set_ne _ _ (by decide : nM ≠ nLog)]
          rw [hpC _ (by decide) (by decide)]; simp [ev1', evE0, hVM]
        have h6Pow : ev6' nPow = L ^ bits.degree := by simp [ev6', ev5', ev4']
        have h6Size : ev6' nSize = Q ^ 7 := by simp [ev6']
        have hSz_W : (n + m + 1) * Q ^ 7 < W := by
          have hpD : 1 ≤ (8 * M + 16) ^ bits.degree := Nat.pow_pos (by omega)
          have h1 : (n + m + 1) * Q ^ 7 ≤ (bits.factor + 1) * (4 * M + 4) * (2 * M + 4) ^ 7 * (8 * M + 16) ^ bits.degree := by
            calc (n + m + 1) * Q ^ 7 = 1 * (n + m + 1) * Q ^ 7 * 1 := by ring
              _ ≤ (bits.factor + 1) * (4 * M + 4) * (2 * M + 4) ^ 7 * (8 * M + 16) ^ bits.degree :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (Nat.pow_le_pow_left hQ_le 7)) hpD
          omega
        have hProd_W : (n + m + 1) * Q ^ 7 * L ^ bits.degree < W := by
          have h1 : (n + m + 1) * Q ^ 7 * L ^ bits.degree ≤ (bits.factor + 1) * (4 * M + 4) * (2 * M + 4) ^ 7 * (8 * M + 16) ^ bits.degree := by
            calc (n + m + 1) * Q ^ 7 * L ^ bits.degree = 1 * (n + m + 1) * Q ^ 7 * L ^ bits.degree := by ring
              _ ≤ (bits.factor + 1) * (4 * M + 4) * (2 * M + 4) ^ 7 * (8 * M + 16) ^ bits.degree :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (Nat.pow_le_pow_left hQ_le 7))
                  (Nat.pow_le_pow_left hL_le _)
          omega
        have hMulB_W : bits.factor * ((n + m + 1) * Q ^ 7 * L ^ bits.degree) < W := by
          have h1 : bits.factor * ((n + m + 1) * Q ^ 7 * L ^ bits.degree) ≤
              (bits.factor + 1) * (4 * M + 4) * (2 * M + 4) ^ 7 * (8 * M + 16) ^ bits.degree := by
            calc bits.factor * ((n + m + 1) * Q ^ 7 * L ^ bits.degree)
                = bits.factor * (n + m + 1) * Q ^ 7 * L ^ bits.degree := by ring
              _ ≤ (bits.factor + 1) * (4 * M + 4) * (2 * M + 4) ^ 7 * (8 * M + 16) ^ bits.degree :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (Nat.pow_le_pow_left hQ_le 7))
                  (Nat.pow_le_pow_left hL_le _)
          omega
        have hf_W : bits.factor < W := by
          have h1 : 1 ≤ (4 * M + 4) * (2 * M + 4) ^ 7 * (8 * M + 16) ^ bits.degree :=
            Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
          have h2 := Nat.mul_le_mul_left (bits.factor + 1) h1
          have h3 : (bits.factor + 1) * ((4 * M + 4) * (2 * M + 4) ^ 7 * (8 * M + 16) ^ bits.degree) =
              (bits.factor + 1) * (4 * M + 4) * (2 * M + 4) ^ 7 * (8 * M + 16) ^ bits.degree := by ring
          omega
        let ev7' := ev6'.set nBits (bits.factor * ((n + m + 1) * Q ^ 7 * L ^ bits.degree))
        have sB : Exec [] W (.setVar nBits (.bin .mul (.lit bits.factor)
            (.bin .mul (.bin .mul (.bin .add (.bin .add (.var nN) (.var nM)) (.lit 1)) (.var nSize))
              (.var nPow)))) ⟨ev6', hp, [], []⟩ ⟨ev7', hp, [], []⟩ 1 :=
          .setVar _ (by simp only [evalExpr, evalBinOp, h6N, h6M, h6Pow, h6Size, hf_W, show n < W by omega,
            show m < W by omega, show n + m < W by omega, h1W, show n + m + 1 < W by omega,
            show Q ^ 7 < W by omega, hSz_W, show L ^ bits.degree < W by omega, hProd_W,
            hMulB_W, ↓reduceIte, Option.bind_eq_bind, Option.bind_some])
        refine ⟨ev7', _, .seq sr (.seq sC (.seq sL (.seq sPow (.seq sQ (.seq sPowQ sB))))), ?_, ?_, fun z h1 h2 h3 h4 h5 h6 => ?_⟩
        · rw [if_neg hbits_ne0]; dsimp only [R] at hkC; omega
        · simp [ev7', hbits_eq, L, R, Q, Nat.mul_assoc]
        · simp only [ev7', ev6', ev5', ev4', ev3', Env.set_ne _ _ h1, Env.set_ne _ _ h2, Env.set_ne _ _ h3,
            Env.set_ne _ _ h4, Env.set_ne _ _ h5]
          rw [hpC z h5 h4]; simp [ev1', Env.set_ne _ _ h6]
    obtain ⟨evB, kB, sB, hkB, hBB, hpB⟩ := hBitsStep
    have hBN : evB nN = n := (hpB _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [evE0, hVN])
    have hBM : evB nM = m := (hpB _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [evE0, hVM])
    have hBU : evB nU = U := (hpB _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [evE0, hVU'])
    have hBEps : evB nEps = epsI := (hpB _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [evE0])
    have hBKN : evB nKN = optRatNum κ := (hpB _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [evE0, hVKN])
    have hBKD : evB nKD = optRatDen κ := (hpB _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [evE0, hVKD])
    have hBDD : evB nDDen = δ.den := (hpB _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [evE0, hVDD])
    have hBEp : evB nEpA = 0 := (hpB _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [evE0, hVEp])
    have hBPi : evB nPiA = 1 := (hpB _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [evE0, hVPi])
    have hBCV : evB nCVA = 2 := (hpB _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [evE0, hVCV])
    have hBCE : evB nCEA = 3 := (hpB _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [evE0, hVCE])
    have hB_W : nativeOptBitsOf bits x < W := by
      rw [hbits_eq]
      have hQ_le : U / epsI + 1 ≤ 2 * M + 4 := by have := Nat.div_le_self U epsI; omega
      have h1 : bits.factor * ((n + m + 1) * (U / epsI + 1) ^ 7) * (Nat.clog 2 (2 * (2 + n + m + U)) + 1) ^ bits.degree ≤
          (bits.factor + 1) * (4 * M + 4) * (2 * M + 4) ^ 7 * (8 * M + 16) ^ bits.degree := by
        calc bits.factor * ((n + m + 1) * (U / epsI + 1) ^ 7) * (Nat.clog 2 (2 * (2 + n + m + U)) + 1) ^ bits.degree
            = bits.factor * (n + m + 1) * (U / epsI + 1) ^ 7 * (Nat.clog 2 (2 * (2 + n + m + U)) + 1) ^ bits.degree := by ring
          _ ≤ (bits.factor + 1) * (4 * M + 4) * (2 * M + 4) ^ 7 * (8 * M + 16) ^ bits.degree :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (Nat.pow_le_pow_left hQ_le 7))
              (Nat.pow_le_pow_left (by omega) _)
      omega
    have hkN_W : optRatNum κ < W := by cases κ <;> simp [optRatNum, optRatMax] at hκ_M ⊢ <;> omega
    have hkD_W : optRatDen κ < W := by cases κ <;> simp [optRatDen, optRatMax] at hκ_M ⊢ <;> omega
    let secLen := 12 + (4 * m + 3 * n)
    have hsecLen_W : secLen < W := by omega
    let outHdr := [nativeOptBitsOf bits x, 4, 1, n, δ.den, U, secLen, 3, 1, 7, n, m, U, epsI, 1, optRatNum κ, optRatDen κ]
    have w0 : Exec [] W (.writeOut (.var nBits)) ⟨evB, hp, [], []⟩ ⟨evB, hp, [], [nativeOptBitsOf bits x]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBB, hB_W])
    have w1 : Exec [] W (writeLitList [4, 1]) ⟨evB, hp, [], [nativeOptBitsOf bits x]⟩
        ⟨evB, hp, [], [nativeOptBitsOf bits x, 4, 1]⟩ 3 :=
      writeLitList_exec [4, 1] _ (by intro a ha; simp at ha; omega)
    have w2 : Exec [] W (.writeOut (.var nN)) ⟨evB, hp, [], [nativeOptBitsOf bits x, 4, 1]⟩
        ⟨evB, hp, [], [nativeOptBitsOf bits x, 4, 1, n]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBN, show n < W by omega])
    have w3 : Exec [] W (.writeOut (.var nDDen)) ⟨evB, hp, [], [nativeOptBitsOf bits x, 4, 1, n]⟩
        ⟨evB, hp, [], [nativeOptBitsOf bits x, 4, 1, n, δ.den]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBDD, show δ.den < W by omega])
    have w4 : Exec [] W (.writeOut (.var nU)) ⟨evB, hp, [], [nativeOptBitsOf bits x, 4, 1, n, δ.den]⟩
        ⟨evB, hp, [], [nativeOptBitsOf bits x, 4, 1, n, δ.den, U]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBU, hU_W])
    have w5 : Exec [] W (.writeOut (.bin .add (.lit 12) (.bin .add (.bin .mul (.lit 4) (.var nM)) (.bin .mul (.lit 3) (.var nN)))))
        ⟨evB, hp, [], [nativeOptBitsOf bits x, 4, 1, n, δ.den, U]⟩
        ⟨evB, hp, [], [nativeOptBitsOf bits x, 4, 1, n, δ.den, U, secLen]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, evalBinOp, hBN, hBM, show 12 < W by omega, h4W, h3W,
        show n < W by omega, show m < W by omega, show 4 * m < W by omega, show 3 * n < W by omega,
        show 4 * m + 3 * n < W by omega, hsecLen_W, secLen])
    have w6 : Exec [] W (writeLitList [3, 1, 7]) ⟨evB, hp, [], [nativeOptBitsOf bits x, 4, 1, n, δ.den, U, secLen]⟩
        ⟨evB, hp, [], [nativeOptBitsOf bits x, 4, 1, n, δ.den, U, secLen, 3, 1, 7]⟩ 4 :=
      writeLitList_exec [3, 1, 7] _ (by intro a ha; simp at ha; omega)
    have w7 : Exec [] W (.writeOut (.var nN)) ⟨evB, hp, [], [nativeOptBitsOf bits x, 4, 1, n, δ.den, U, secLen, 3, 1, 7]⟩
        ⟨evB, hp, [], [nativeOptBitsOf bits x, 4, 1, n, δ.den, U, secLen, 3, 1, 7, n]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBN, show n < W by omega])
    have w8 : Exec [] W (.writeOut (.var nM)) ⟨evB, hp, [], [nativeOptBitsOf bits x, 4, 1, n, δ.den, U, secLen, 3, 1, 7, n]⟩
        ⟨evB, hp, [], [nativeOptBitsOf bits x, 4, 1, n, δ.den, U, secLen, 3, 1, 7, n, m]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBM, show m < W by omega])
    have w9 : Exec [] W (.writeOut (.var nU)) ⟨evB, hp, [], [nativeOptBitsOf bits x, 4, 1, n, δ.den, U, secLen, 3, 1, 7, n, m]⟩
        ⟨evB, hp, [], [nativeOptBitsOf bits x, 4, 1, n, δ.den, U, secLen, 3, 1, 7, n, m, U]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBU, hU_W])
    have w10 : Exec [] W (.writeOut (.var nEps)) ⟨evB, hp, [], [nativeOptBitsOf bits x, 4, 1, n, δ.den, U, secLen, 3, 1, 7, n, m, U]⟩
        ⟨evB, hp, [], [nativeOptBitsOf bits x, 4, 1, n, δ.den, U, secLen, 3, 1, 7, n, m, U, epsI]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBEps, heps_W])
    have w11 : Exec [] W (.writeOut (.lit 1)) ⟨evB, hp, [], [nativeOptBitsOf bits x, 4, 1, n, δ.den, U, secLen, 3, 1, 7, n, m, U, epsI]⟩
        ⟨evB, hp, [], [nativeOptBitsOf bits x, 4, 1, n, δ.den, U, secLen, 3, 1, 7, n, m, U, epsI, 1]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, h1W])
    have w12 : Exec [] W (.writeOut (.var nKN)) ⟨evB, hp, [], [nativeOptBitsOf bits x, 4, 1, n, δ.den, U, secLen, 3, 1, 7, n, m, U, epsI, 1]⟩
        ⟨evB, hp, [], [nativeOptBitsOf bits x, 4, 1, n, δ.den, U, secLen, 3, 1, 7, n, m, U, epsI, 1, optRatNum κ]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBKN, hkN_W])
    have w13 : Exec [] W (.writeOut (.var nKD))
        ⟨evB, hp, [], [nativeOptBitsOf bits x, 4, 1, n, δ.den, U, secLen, 3, 1, 7, n, m, U, epsI, 1, optRatNum κ]⟩
        ⟨evB, hp, [], outHdr⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBKD, hkD_W, outHdr])
    have hcv_M : ∀ v, (cV v).getD 0 ≤ M := fun v => (foldr_max_ge_mem (List.mem_ofFn.mpr ⟨v, rfl⟩)).trans hcvF_M
    have hce_M : ∀ e, (cE e).getD 0 ≤ M := fun e =>
      (foldr_max_ge_mem (List.mem_map.mpr ⟨e, (Finset.mem_sort _).mpr (by simp), rfl⟩)).trans hceF_M
    have hw_M : ∀ v, w v ≤ M := fun v => (foldr_max_ge_mem (List.mem_ofFn.mpr ⟨v, rfl⟩)).trans hwF_M
    obtain ⟨evEnd, kT, sT, hkT⟩ := emitScaledTablesStmt_exec (W := W) G hEuniv w cV cE evB outHdr
      (by omega) (by omega)
      (fun v => by have := hw_M v; omega) (fun v => by have := hcv_M v; omega) (fun e => by have := hce_M e; omega)
      (fun v => by
        have h1 : (cV v).getD 0 * δ.den ≤ (M + 4) ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul (by have := hcv_M v; omega) (by omega)
        omega)
      (fun e => by
        have h1 : (cE e).getD 0 * δ.den ≤ (M + 4) ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul (by have := hce_M e; omega) (by omega)
        omega)
      hBN hBM hBDD hBEp hBPi hBCV hBCE
    have hcv_sc : ∀ v, (scaledCV δ.den cV v).getD 0 = (cV v).getD 0 * δ.den := fun v => by unfold scaledCV; cases cV v <;> simp
    have hce_sc : ∀ e, (scaledCE δ.den cE e).getD 0 = (cE e).getD 0 * δ.den := fun e => by unfold scaledCE; cases cE e <;> simp
    have hout_eq : outHdr ++ [m] ++
        (List.ofFn fun e : Fin m =>
          let p := G.endpoints ⟨e, hEuniv ▸ Set.mem_univ e⟩;
          [3, p.1.val, p.2.val, (cE ⟨e, hEuniv ▸ Set.mem_univ e⟩).getD 0 * δ.den]).flatten ++
        [n] ++ (List.ofFn fun v : Fin n => [2, w v, (cV v).getD 0 * δ.den]).flatten =
        Code.encode (Value := ℕ) (nativeOptBitsOf bits x, (nativeOptMetaOf x, nativeOptInnerInOf x)) := by
      change _ = [nativeOptBitsOf bits x] ++ (Code.encode (Value := ℕ) (nativeOptMetaOf x) ++
        Code.encode (Value := ℕ) (nativeOptInnerInOf x))
      have hm_eq : nativeOptMetaOf x = [1, n, δ.den, U] := by
        unfold nativeOptMetaOf; rw [if_pos hval]
      have hin_eq : nativeOptInnerInOf x = Code.encode (Value := ℕ)
          ((mkCutData G hEuniv w (scaledCV δ.den cV) (scaledCE δ.den cE) (kappaToNatPair κ) U 1).toSpectralData epsI).sections := by
        unfold nativeOptInnerInOf; rw [hdata_eq]
      rw [hm_eq, hin_eq, code_list_nat, code_list_nat, code_optSections_length, code_optSections]
      have hsec_eq : secLen = 12 + 4 * m + 3 * n := by dsimp only [secLen]; omega
      simp only [outHdr, hsec_eq, mkCutData, DirectedCutData.toSpectralData,
        hcv_sc, hce_sc, List.length_cons, List.length_nil, Fin.cast_eq_self,
        List.append_assoc, List.cons_append, List.nil_append]
      cases κ <;> rfl
    rw [hout_eq] at sT
    have hnm_len : n + m ≤ (Code.encode (Value := ℕ) x).length := by
      have h1 : n + m ≤ (Code.encode (Value := ℕ) c).length := by
        dsimp only [c] at hc; rw [hc]
        have hcardV : (G.vertexSet.toFinite.toFinset.sort.map Fin.val).length = n := by
          rw [List.length_map, Finset.length_sort, (set_eq_univ_iff_card_eq _).mp hVO.1.1]
        have hcardE : (G.edgeSet.toFinite.toFinset.sort.map Fin.val).length = m := by
          rw [List.length_map, Finset.length_sort, (set_eq_univ_iff_card_eq _).mp hVO.1.2.1]
        simp only [List.length_append, List.length_cons, List.length_nil, hcardV, hcardE]; omega
      omega
    rw [if_pos ⟨hVO.1.1, hVO.1.2.1⟩] at hkV
    rw [hcode_split]
    refine ⟨_, _, .seq sP (.seq sE1 (.seq sE2 (.seq sE3 (.seq sV (.ifTrue (v := 1)
      (by simp [evalExpr, hV1, h1W]) (by decide)
      (.seq sEps (.seq sB (.seq w0 (.seq w1 (.seq w2 (.seq w3 (.seq w4 (.seq w5
        (.seq w6 (.seq w7 (.seq w8 (.seq w9 (.seq w10 (.seq w11 (.seq w12 (.seq w13 sT))))))))))))))))))))),
      ?_, rfl, rfl⟩
    have hbd1 : 4 * bits.degree ≤ 12 * bits.degree * ((Code.encode (Value := ℕ) x).length +
        (if nativeOptBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) := by
      have h1 : 1 ≤ ((Code.encode (Value := ℕ) x).length +
          (if nativeOptBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) := by omega
      have h2 := Nat.mul_le_mul_left (12 * bits.degree) h1; omega
    have hlen_ge : 10 ≤ (Code.encode (Value := ℕ) x).length := by
      have : 7 ≤ (Code.encode (Value := ℕ) c).length := by
        dsimp only [c] at hc; rw [hc]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
      omega
    have hkP_x : kP ≤ 14 * (Code.encode (Value := ℕ) x).length + 40 := by omega
    have hstep := preNativeOpt_valid_steps n m kP kV kB kT (Code.encode (Value := ℕ) x).length
      (if nativeOptBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) bits.degree
      hkP_x hkV hkB hkT hnm_len hlen_ge hbd1
    rw [← hcode_split]; refine le_trans ?_ hstep; exact le_of_eq (by ring)
  · have hNVO : ¬ NativeValidOpt x := by simpa [isValidNativeOpt] using hval
    have hNVO' : ¬ (NativeValidCut G w cV cE κ δ ∧ 0 < ε ∧ ε ≤ 1) := hNVO
    have hV0 : evV nValid = 0 := by rw [hVV, if_neg hNVO']
    let empLit := [0, 2, 0, 0] ++ Code.encode (Value := ℕ) (Code.encode (Value := ℕ) DirectedSpectralData.emptyData.sections)
    have hemp_eq : empLit = [0, 2, 0, 0, 18, 3, 1, 7, 2, 0, 1, 1, 1, 1, 1, 0, 2, 2, 1, 1, 2, 1, 1] := by
      dsimp only [empLit]; rw [code_list_nat, code_emptyOptSections]; rfl
    have hemp_lt : ∀ a ∈ empLit, a < W := fun a ha => by rw [hemp_eq] at ha; simp at ha; omega
    have hemp_len : empLit.length = 23 := by rw [hemp_eq]; rfl
    have sInv := writeLitList_exec empLit ⟨evV, hp, [], []⟩ hemp_lt
    have hout_inv : [] ++ empLit = Code.encode (Value := ℕ) (nativeOptBitsOf bits x, (nativeOptMetaOf x, nativeOptInnerInOf x)) := by
      change empLit = [nativeOptBitsOf bits x] ++ (Code.encode (Value := ℕ) (nativeOptMetaOf x) ++
        Code.encode (Value := ℕ) (nativeOptInnerInOf x))
      have hb0 : nativeOptBitsOf bits x = 0 := by unfold nativeOptBitsOf; rw [if_neg hval]
      have hm0 : nativeOptMetaOf x = [0, 0] := by unfold nativeOptMetaOf; rw [if_neg hval]
      have hi0 : nativeOptInnerInOf x = Code.encode (Value := ℕ) DirectedSpectralData.emptyData.sections := by
        unfold nativeOptInnerInOf nativeOptInputOf; rw [dif_neg hval]
      rw [hb0, hm0, hi0, code_list_nat]; simp [empLit, List.append_assoc]
    rw [hout_inv] at sInv
    have hkV_len : kV ≤ 36 * ((Code.encode (Value := ℕ) x).length + 2) := by
      by_cases hVE : G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ
      · rw [if_pos hVE] at hkV
        have hnm : n + m ≤ (Code.encode (Value := ℕ) x).length := by
          have h1 : n + m ≤ (Code.encode (Value := ℕ) c).length := by
            dsimp only [c] at hc; rw [hc]
            have hcardV : (G.vertexSet.toFinite.toFinset.sort.map Fin.val).length = n := by
              rw [List.length_map, Finset.length_sort, (set_eq_univ_iff_card_eq _).mp hVE.1]
            have hcardE : (G.edgeSet.toFinite.toFinset.sort.map Fin.val).length = m := by
              rw [List.length_map, Finset.length_sort, (set_eq_univ_iff_card_eq _).mp hVE.2]
            simp only [List.length_append, List.length_cons, List.length_nil, hcardV, hcardE]; omega
          omega
        omega
      · rw [if_neg hVE] at hkV; omega
    rw [hcode_split]
    refine ⟨_, _, .seq sP (.seq sE1 (.seq sE2 (.seq sE3 (.seq sV (.ifFalse
      (by simp [evalExpr, hV0, show 0 < W by omega]) sInv))))), ?_, rfl, rfl⟩
    rw [hemp_len]
    have hlen_ge : 10 ≤ (Code.encode (Value := ℕ) x).length := by
      have : 7 ≤ (Code.encode (Value := ℕ) c).length := by
        dsimp only [c] at hc; rw [hc]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
      omega
    have hkP_x : kP ≤ 14 * (Code.encode (Value := ℕ) x).length + 40 := by omega
    have hstep := preNativeOpt_invalid_steps kP kV (Code.encode (Value := ℕ) x).length
      (if nativeOptBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) bits.degree
      hkP_x hkV_len hlen_ge
    rw [← hcode_split]; refine le_trans ?_ hstep; exact le_of_eq (by ring)

end Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.NativePreCodec
