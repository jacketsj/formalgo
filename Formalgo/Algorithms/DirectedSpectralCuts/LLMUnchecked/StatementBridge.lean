import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.InternalDefs
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.NativePreCodec
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Proof

set_option linter.all false

/-! # Statement bridge for `Formalgo.Algorithms.DirectedSpectralCuts`

LLM-generated; not checked by a human.

Connects the native `CutInput` / `OptInput` specifications in
`Formalgo.Algorithms.DirectedSpectralCuts.Statement` to `tDirectedSpectralCut` and
`tSpectralSolve` via exact degree-1 capacity homogeneity (`S / U` scaling) and linear-time
WordRAM pre/post codecs.
-/

set_option synthInstance.maxSize 512

namespace Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked

open Formalgo Formalgo.Lib.IR Formalgo.Lib.IR.ChannelCompile
open MachineKit.Portable MachineKit.ChannelWord
open Formalgo.Algorithms.Flow.LLMUnchecked.StreamCodecs
open Formalgo.Algorithms.Flow.LLMUnchecked.ChannelHelpers
open Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts
open Formalgo.Algorithms.DirectedSpectralCuts.Word
open Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Codec
open Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.PreCodec
open Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.NativePostCodec
open Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.NativePreCodec
open BlockFlow.Word.DirectedSpectral
open scoped ENNReal Pointwise

/-! ## 1. Homogeneity of `Defs` under positive capacity scaling & bridge to `Proof` -/

private noncomputable def scaleCap (α : ℝ) (c : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal α * c

private noncomputable def toENNReal : Cap' → ℝ≥0∞
  | none => ⊤
  | some r => ENNReal.ofReal r

private theorem cap'_nonneg_of_decode {ι : Type*} (U : ℕ) (c : ι → Option ℕ) (i : ι)
    {r : ℝ} (h : decodeCap' U c i = some r) : 0 ≤ r := by
  unfold decodeCap' at h
  cases hc : c i with
  | none => simp [hc] at h
  | some k => simp [hc] at h; rw [← h]; positivity

private theorem toENNReal_decodeCap'_scaled {ι : Type*} {U S : ℕ} (hU : 0 < U) (hS : 0 < S)
    (c : ι → Option ℕ) (i : ι) :
    toENNReal (decodeCap' U (fun j => (c j).map (· * S)) i) =
      scaleCap ((S : ℝ) / (U : ℝ)) (capVal (c i)) := by
  have hα : (0 : ℝ) < (S : ℝ) / (U : ℝ) := by positivity
  cases hc : c i with
  | none =>
    simp [decodeCap', scaleCap, toENNReal, capVal, hc, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hα).ne']
  | some k =>
    simp [decodeCap', scaleCap, toENNReal, capVal, hc]
    rw [← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul hα.le]
    congr 1; push_cast; ring

private theorem toENNReal_sum {ι : Type*} (s : Finset ι) (f : ι → Cap')
    (hnn : ∀ i ∈ s, ∀ r, f i = some r → 0 ≤ r) :
    (∑ i ∈ s, toENNReal (f i)) = toENNReal (Cap'.sum s f) := by
  classical
  unfold Cap'.sum
  split_ifs with hall
  · have hsome : ∀ i ∈ s, ∃ r ≥ 0, f i = some r := fun i hi => by
      cases hfi : f i with
      | none => exact absurd (hall i hi) (by simp [hfi])
      | some r => exact ⟨r, hnn i hi r hfi, rfl⟩
    rw [toENNReal, ENNReal.ofReal_sum_of_nonneg (fun i hi => by
      obtain ⟨r, hr, hfi⟩ := hsome i hi; simp [hfi, Cap'.toReal, hr])]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨r, _, hfi⟩ := hsome i hi; simp [hfi, toENNReal, Cap'.toReal]
  · push Not at hall
    obtain ⟨i, hi, hnone⟩ := hall
    have hfn : f i = none := by cases h : f i <;> simp_all
    rw [toENNReal, ENNReal.sum_eq_top]
    exact ⟨i, hi, by simp [hfn, toENNReal]⟩

private theorem toENNReal_min (a b : Cap') :
    min (toENNReal a) (toENNReal b) = toENNReal (Cap'.min a b) := by
  cases a with
  | none => simp [toENNReal, Cap'.min]
  | some x =>
    cases b with
    | none => simp [toENNReal, Cap'.min]
    | some y =>
      simp only [toENNReal, Cap'.min]
      by_cases h : x ≤ y
      · rw [min_eq_left h, min_eq_left (ENNReal.ofReal_le_ofReal h)]
      · rw [min_eq_right (le_of_not_ge h), min_eq_right (ENNReal.ofReal_le_ofReal (le_of_not_ge h))]

private theorem toENNReal_toReal (a : Cap') (hnn : ∀ r, a = some r → 0 ≤ r) :
    (toENNReal a).toReal = a.toReal := by
  cases a with
  | none => simp [toENNReal, Cap'.toReal]
  | some r => simp [toENNReal, Cap'.toReal, ENNReal.toReal_ofReal (hnn r rfl)]

private theorem toENNReal_lt_iff (a b : Cap')
    (ha : ∀ r, a = some r → 0 ≤ r) (hb : ∀ r, b = some r → 0 ≤ r) :
    toENNReal a < toENNReal b ↔ Cap'.lt a b := by
  cases a with
  | none => simp [toENNReal, Cap'.lt]
  | some x =>
    cases b with
    | none => simp [toENNReal, Cap'.lt, ENNReal.ofReal_lt_top]
    | some y =>
      simp only [toENNReal, Cap'.lt]
      constructor
      · intro hlt; by_contra hge
        exact not_lt_of_ge (ENNReal.ofReal_le_ofReal (le_of_not_gt hge)) hlt
      · intro hlt
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (ha x rfl) hlt)).mpr hlt

private theorem toENNReal_le_iff (x : ℝ) (_ : 0 ≤ x) (a : Cap')
    (ha : ∀ r, a = some r → 0 ≤ r) :
    ENNReal.ofReal x ≤ toENNReal a ↔ Cap'.leReal x a := by
  cases a with
  | none => simp [toENNReal, Cap'.leReal]
  | some r => simp only [toENNReal, Cap'.leReal]; exact ENNReal.ofReal_le_ofReal_iff (ha r rfl)

private theorem cap'_sum_nonneg {ι : Type*} (s : Finset ι) (f : ι → Cap')
    (hnn : ∀ i ∈ s, ∀ r, f i = some r → 0 ≤ r) {r : ℝ} (h : Cap'.sum s f = some r) : 0 ≤ r := by
  classical
  unfold Cap'.sum at h
  split_ifs at h with hall
  injection h with hsum; rw [← hsum]
  exact Finset.sum_nonneg fun i hi => by
    cases hfi : f i with
    | none => exact absurd (hall i hi) (by simp [hfi])
    | some rv => simp [Cap'.toReal, hnn i hi rv hfi]

private theorem cap'_min_nonneg {a b : Cap'}
    (ha : ∀ r, a = some r → 0 ≤ r) (hb : ∀ r, b = some r → 0 ≤ r)
    {r : ℝ} (h : Cap'.min a b = some r) : 0 ≤ r := by
  cases a with
  | none => exact hb r h
  | some x =>
    cases b with
    | none => simp [Cap'.min] at h; rw [← h]; exact ha x rfl
    | some y => simp [Cap'.min] at h; rw [← h]; exact le_min (ha x rfl) (hb y rfl)

private theorem inflow_eq_sum_filter {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (cE : G.edgeSet → ℝ≥0∞) (v : Fin n) :
    open Classical in
    G.inflow cE v =
      ∑ e ∈ (Finset.univ : Finset G.edgeSet).filter (fun e => (G.endpoints e).2 = v), cE e := by
  classical
  unfold MultiDigraph.inflow
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => by split_ifs <;> rfl

private theorem ennreal_min_mul_left (c a b : ℝ≥0∞) :
    min (c * a) (c * b) = c * min a b := by
  by_cases h : a ≤ b
  · rw [min_eq_left h, min_eq_left (mul_le_mul_left' h c)]
  · rw [min_eq_right (le_of_not_ge h), min_eq_right (mul_le_mul_left' (le_of_not_ge h) c)]

private theorem cutCost_scale {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    {α : ℝ} (hα : 0 < α) (cV : Fin n → ℝ≥0∞) (cE : G.edgeSet → ℝ≥0∞) (S : Set (Fin n)) :
    cutCost G (scaleCap α ∘ cV) (scaleCap α ∘ cE) S = α * cutCost G cV cE S := by
  classical
  unfold cutCost scaleCap
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Function.comp_apply, ← Finset.mul_sum, ennreal_min_mul_left,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hα.le]

private theorem expansion_scale {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m)) (π : Fin n → ℝ)
    {α : ℝ} (hα : 0 < α) (cV : Fin n → ℝ≥0∞) (cE : G.edgeSet → ℝ≥0∞) (S : Set (Fin n)) :
    expansion G π (scaleCap α ∘ cV) (scaleCap α ∘ cE) S = α * expansion G π cV cE S := by
  unfold expansion
  rw [cutCost_scale G hα, cutCost_scale G hα, ← mul_min_of_nonneg _ _ hα.le, mul_div_assoc]

private theorem inflow_scale {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    {α : ℝ} (cE : G.edgeSet → ℝ≥0∞) (v : Fin n) :
    G.inflow (scaleCap α ∘ cE) v = ENNReal.ofReal α * G.inflow cE v := by
  classical
  unfold MultiDigraph.inflow scaleCap
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Function.comp_apply, mul_ite, mul_zero]

private theorem capRatio_scale {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m)) (π : Fin n → ℝ)
    {α : ℝ} (hα : 0 < α) (cV : Fin n → ℝ≥0∞) (cE : G.edgeSet → ℝ≥0∞) :
    capRatio G π (scaleCap α ∘ cV) (scaleCap α ∘ cE) = α * capRatio G π cV cE := by
  classical
  unfold capRatio
  split_ifs with hn
  · have hterm : ∀ v : Fin n,
        (min ((scaleCap α ∘ cV) v) (G.inflow (scaleCap α ∘ cE) v)).toReal / π v =
          α * ((min (cV v) (G.inflow cE v)).toReal / π v) := fun v => by
      simp only [Function.comp_apply, inflow_scale, scaleCap, ennreal_min_mul_left,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hα.le, mul_div_assoc]
    simp_rw [hterm]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun v hv => ?_
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun u => (min (cV u) (G.inflow cE u)).toReal / π u) hv) hα.le
    · have hle : Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun v => (min (cV v) (G.inflow cE v)).toReal / π v) ≤
          (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
            (fun u => α * ((min (cV u) (G.inflow cE u)).toReal / π u))) / α := by
        refine Finset.sup'_le _ _ fun v hv => (le_div_iff₀' hα).mpr ?_
        exact Finset.le_sup' (fun u => α * ((min (cV u) (G.inflow cE u)).toReal / π u)) hv
      exact (le_div_iff₀' hα).mp hle
  · ring

private theorem ennreal_mul_le_mul_left_iff {c a b : ℝ≥0∞} (hc0 : c ≠ 0) (hcTop : c ≠ ⊤) :
    c * a ≤ c * b ↔ a ≤ b := by
  constructor
  · intro h
    have h1 := mul_le_mul_left' h c⁻¹
    rwa [← mul_assoc, ENNReal.inv_mul_cancel hc0 hcTop, one_mul,
         ← mul_assoc, ENNReal.inv_mul_cancel hc0 hcTop, one_mul] at h1
  · exact fun h => mul_le_mul_left' h c

private theorem shadowGraph_scale {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    {α : ℝ} (hα : 0 < α) (cV : Fin n → ℝ≥0∞) (cE : G.edgeSet → ℝ≥0∞) :
    shadowGraph G (scaleCap α ∘ cV) (scaleCap α ∘ cE) = shadowGraph G cV cE := by
  have hne0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα).ne'
  have hneTop : ENNReal.ofReal α ≠ ⊤ := ENNReal.ofReal_ne_top
  have hlt : ∀ a b : ℝ≥0∞, ENNReal.ofReal α * a < ENNReal.ofReal α * b ↔ a < b := fun a b => by
    simp only [lt_iff_le_not_ge, ennreal_mul_le_mul_left_iff hne0 hneTop]
  ext u v
  simp only [shadowGraph, SimpleGraph.fromRel_adj, Function.comp_apply, inflow_scale, scaleCap, hlt]

private theorem isCirculation_scale {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    {α : ℝ} (hα : 0 < α) (cV : Fin n → ℝ≥0∞) (cE : G.edgeSet → ℝ≥0∞) (x : G.edgeSet → ℝ) :
    IsCirculation G (scaleCap α ∘ cV) (scaleCap α ∘ cE) x ↔
      IsCirculation G cV cE (fun e => α⁻¹ * x e) := by
  classical
  have hne0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα).ne'
  have hneTop : ENNReal.ofReal α ≠ ⊤ := ENNReal.ofReal_ne_top
  have hinv : 0 < α⁻¹ := inv_pos.mpr hα
  have hofReal : ∀ r : ℝ, ENNReal.ofReal r = ENNReal.ofReal α * ENNReal.ofReal (α⁻¹ * r) := fun r => by
    rw [← ENNReal.ofReal_mul hα.le, mul_inv_cancel_left₀ hα.ne']
  have hin : ∀ v, G.inflow (fun e => α⁻¹ * x e) v = α⁻¹ * G.inflow x v := fun v => by
    unfold MultiDigraph.inflow; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by simp [mul_ite]
  have hout : ∀ v, G.outflow (fun e => α⁻¹ * x e) v = α⁻¹ * G.outflow x v := fun v => by
    unfold MultiDigraph.outflow; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by simp [mul_ite]
  unfold IsCirculation scaleCap
  simp only [Function.comp_apply, hin, hout]
  constructor
  · rintro ⟨h0, he, hbal, hv⟩
    refine ⟨fun e => mul_nonneg hinv.le (h0 e),
      fun e => (ennreal_mul_le_mul_left_iff hne0 hneTop).mp (by rw [← hofReal]; exact he e),
      fun v => by rw [hbal v],
      fun v => (ennreal_mul_le_mul_left_iff hne0 hneTop).mp (by rw [← hofReal]; exact hv v)⟩
  · rintro ⟨h0, he, hbal, hv⟩
    refine ⟨fun e => by have := mul_nonneg hα.le (h0 e); rwa [mul_inv_cancel_left₀ hα.ne'] at this,
      fun e => by rw [hofReal]; exact (ennreal_mul_le_mul_left_iff hne0 hneTop).mpr (he e),
      fun v => mul_left_cancel₀ hinv.ne' (hbal v),
      fun v => by rw [hofReal]; exact (ennreal_mul_le_mul_left_iff hne0 hneTop).mpr (hv v)⟩

private theorem embedCost_scale {n m k : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    {α : ℝ} (hα : 0 < α) (cV : Fin n → ℝ≥0∞) (cE : G.edgeSet → ℝ≥0∞) (f : Fin n → Fin k → ℝ) :
    embedCost G (scaleCap α ∘ cV) (scaleCap α ∘ cE) f = α * embedCost G cV cE f := by
  classical
  unfold embedCost
  have hset :
      {r : ℝ | ∃ x, IsCirculation G (scaleCap α ∘ cV) (scaleCap α ∘ cE) x ∧
        r = ∑ e : G.edgeSet, x e * ∑ j : Fin k, (f (G.endpoints e).1 j - f (G.endpoints e).2 j) ^ 2} =
      α • {r : ℝ | ∃ y, IsCirculation G cV cE y ∧
        r = ∑ e : G.edgeSet, y e * ∑ j : Fin k, (f (G.endpoints e).1 j - f (G.endpoints e).2 j) ^ 2} := by
    ext r
    simp only [Set.mem_setOf_eq, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨∑ e : G.edgeSet, (α⁻¹ * x e) * ∑ j : Fin k, (f (G.endpoints e).1 j - f (G.endpoints e).2 j) ^ 2,
        ⟨fun e => α⁻¹ * x e, (isCirculation_scale G hα cV cE x).mp hx, rfl⟩, ?_⟩
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by rw [← mul_assoc, mul_inv_cancel_left₀ hα.ne']
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨fun e => α * y e, ?_, ?_⟩
      · rw [isCirculation_scale G hα cV cE]
        simpa only [inv_mul_cancel_left₀ hα.ne'] using hy
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring
  rw [hset, Real.sSup_smul_of_nonneg hα.le, smul_eq_mul]

private theorem spectralExpansion_scale {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m)) (π : Fin n → ℝ)
    {α : ℝ} (hα : 0 < α) (cV : Fin n → ℝ≥0∞) (cE : G.edgeSet → ℝ≥0∞) (κ : ℝ≥0∞) :
    spectralExpansion G π (scaleCap α ∘ cV) (scaleCap α ∘ cE) κ =
      α * spectralExpansion G π cV cE κ := by
  unfold spectralExpansion
  have hset :
      {r : ℝ | ∃ f : Fin n → Fin n → ℝ, IsBalanced π κ f ∧
        r = embedCost G (scaleCap α ∘ cV) (scaleCap α ∘ cE) f} =
      α • {r : ℝ | ∃ f : Fin n → Fin n → ℝ, IsBalanced π κ f ∧ r = embedCost G cV cE f} := by
    ext r
    simp only [Set.mem_setOf_eq, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨embedCost G cV cE f, ⟨f, hf, rfl⟩, (embedCost_scale G hα cV cE f).symm⟩
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      exact ⟨f, hf, (embedCost_scale G hα cV cE f).symm⟩
  rw [hset, Real.sInf_smul_of_nonneg hα.le, smul_eq_mul]

private theorem embedCost_nonneg {n m k : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (cV : Fin n → Option ℕ) (cE : G.edgeSet → Option ℕ)
    (harc : ∀ e : G.edgeSet, (cE e).isSome ∨ (cV (G.endpoints e).2).isSome)
    (f : Fin n → Fin k → ℝ) :
    0 ≤ embedCost G (capVal ∘ cV) (capVal ∘ cE) f := by
  classical
  unfold embedCost
  have hzero : (0 : ℝ) ∈ {r : ℝ | ∃ x, IsCirculation G (capVal ∘ cV) (capVal ∘ cE) x ∧
      r = ∑ e : G.edgeSet, x e * ∑ j : Fin k, (f (G.endpoints e).1 j - f (G.endpoints e).2 j) ^ 2} := by
    refine ⟨fun _ => 0, ⟨fun _ => le_rfl, fun _ => by simp, fun _ => by simp [MultiDigraph.inflow, MultiDigraph.outflow],
      fun _ => by simp [MultiDigraph.inflow]⟩, by simp⟩
  have hbdd : BddAbove {r : ℝ | ∃ x, IsCirculation G (capVal ∘ cV) (capVal ∘ cE) x ∧
      r = ∑ e : G.edgeSet, x e * ∑ j : Fin k, (f (G.endpoints e).1 j - f (G.endpoints e).2 j) ^ 2} := by
    refine ⟨∑ e : G.edgeSet, ((cE e).getD 0 + (cV (G.endpoints e).2).getD 0 : ℝ) *
        ∑ j : Fin k, (f (G.endpoints e).1 j - f (G.endpoints e).2 j) ^ 2, ?_⟩
    rintro _ ⟨x, ⟨hx0, hxe, _, hxv⟩, rfl⟩
    refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right ?_
      (Finset.sum_nonneg fun j _ => sq_nonneg _)
    rcases harc e with hce | hcv
    · cases h : cE e with
      | none => simp [h] at hce
      | some a =>
        have hle : x e ≤ (a : ℝ) := by
          have := hxe e
          simp only [Function.comp_apply, h, capVal] at this
          rwa [← ENNReal.ofReal_natCast a, ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg a)] at this
        have : (0 : ℝ) ≤ ((cV (G.endpoints e).2).getD 0 : ℝ) := Nat.cast_nonneg _
        simp only [h, Option.getD_some]; linarith
    · cases h : cV (G.endpoints e).2 with
      | none => simp [h] at hcv
      | some a =>
        have hin_ge : x e ≤ G.inflow x (G.endpoints e).2 := by
          unfold MultiDigraph.inflow
          have h1 : x e ≤ ∑ e' : G.edgeSet, if (G.endpoints e').2 = (G.endpoints e).2 then x e' else 0 := by
            have := Finset.single_le_sum (f := fun e' : G.edgeSet => if (G.endpoints e').2 = (G.endpoints e).2 then x e' else 0)
              (fun e' _ => by split_ifs <;> [exact hx0 e'; exact le_rfl]) (Finset.mem_univ e)
            simpa using this
          convert h1
        have hle : G.inflow x (G.endpoints e).2 ≤ (a : ℝ) := by
          have := hxv (G.endpoints e).2
          simp only [Function.comp_apply, h, capVal] at this
          rwa [← ENNReal.ofReal_natCast a, ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg a)] at this
        have : (0 : ℝ) ≤ ((cE e).getD 0 : ℝ) := Nat.cast_nonneg _
        simp only [h, Option.getD_some]; linarith
  exact le_csSup hbdd hzero

private theorem spectralExpansion_nonneg {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m)) (π : Fin n → ℝ)
    (cV : Fin n → Option ℕ) (cE : G.edgeSet → Option ℕ)
    (harc : ∀ e : G.edgeSet, (cE e).isSome ∨ (cV (G.endpoints e).2).isSome) (κ : ℝ≥0∞) :
    0 ≤ spectralExpansion G π (capVal ∘ cV) (capVal ∘ cE) κ := by
  unfold spectralExpansion
  exact Real.sInf_nonneg fun r hr => by rcases hr with ⟨f, _, rfl⟩; exact embedCost_nonneg G cV cE harc f

-- Bridge between `Defs` at `scaleCap (S / U)` and `Proof`'s `*' ` at `decodeCap' U (scaled* S)`
private theorem cutCost_scaled_eq_cutCost' {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    {U S : ℕ} (hU : 0 < U) (hS : 0 < S)
    (cV : Fin n → Option ℕ) (cE : G.edgeSet → Option ℕ) (X : Set (Fin n)) :
    cutCost G (scaleCap ((S : ℝ) / U) ∘ capVal ∘ cV) (scaleCap ((S : ℝ) / U) ∘ capVal ∘ cE) X =
      cutCost' G (decodeCap' U (scaledCV S cV)) (decodeCap' U (scaledCE S cE)) X := by
  classical
  unfold cutCost cutCost'
  refine Finset.sum_congr rfl fun v _ => ?_
  have hV := (toENNReal_decodeCap'_scaled hU hS cV v).symm
  have hE : ∀ e, scaleCap ((S : ℝ) / U) (capVal (cE e)) = toENNReal (decodeCap' U (scaledCE S cE) e) :=
    fun e => (toENNReal_decodeCap'_scaled hU hS cE e).symm
  simp only [Function.comp_apply, hV, hE]
  rw [toENNReal_sum _ _ (fun e _ _ h => cap'_nonneg_of_decode U (scaledCE S cE) e h), toENNReal_min]
  exact toENNReal_toReal _ fun r hr =>
    cap'_min_nonneg (fun _ h => cap'_nonneg_of_decode U (scaledCV S cV) v h)
      (fun _ h => cap'_sum_nonneg _ _ (fun e _ _ he => cap'_nonneg_of_decode U (scaledCE S cE) e he) h) hr

private theorem expansion_scaled_eq_expansion' {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (w : Fin n → ℕ) {U S : ℕ} (hU : 0 < U) (hS : 0 < S)
    (cV : Fin n → Option ℕ) (cE : G.edgeSet → Option ℕ) (X : Set (Fin n)) :
    expansion G (normalizeWeight w) (scaleCap ((S : ℝ) / U) ∘ capVal ∘ cV)
        (scaleCap ((S : ℝ) / U) ∘ capVal ∘ cE) X =
      expansion' G (decodeMeasure' w) (decodeCap' U (scaledCV S cV)) (decodeCap' U (scaledCE S cE)) X := by
  unfold expansion expansion'
  rw [cutCost_scaled_eq_cutCost' G hU hS, cutCost_scaled_eq_cutCost' G hU hS]; rfl

private theorem capRatio_scaled_eq_capRatioMax' {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (w : Fin n → ℕ) {U S : ℕ} (hU : 0 < U) (hS : 0 < S)
    (cV : Fin n → Option ℕ) (cE : G.edgeSet → Option ℕ) :
    capRatio G (normalizeWeight w) (scaleCap ((S : ℝ) / U) ∘ capVal ∘ cV)
        (scaleCap ((S : ℝ) / U) ∘ capVal ∘ cE) =
      capRatioMax' G (decodeMeasure' w) (decodeCap' U (scaledCV S cV)) (decodeCap' U (scaledCE S cE)) := by
  classical
  unfold capRatio capRatioMax'
  split_ifs with hn
  · congr 1; funext v
    rw [inflow_eq_sum_filter]
    have hV : scaleCap ((S : ℝ) / U) (capVal (cV v)) = toENNReal (decodeCap' U (scaledCV S cV) v) :=
      (toENNReal_decodeCap'_scaled hU hS cV v).symm
    have hE : ∀ e, scaleCap ((S : ℝ) / U) (capVal (cE e)) = toENNReal (decodeCap' U (scaledCE S cE) e) :=
      fun e => (toENNReal_decodeCap'_scaled hU hS cE e).symm
    simp only [Function.comp_apply, hV, hE]
    rw [toENNReal_sum _ _ (fun e _ _ he => cap'_nonneg_of_decode U (scaledCE S cE) e he), toENNReal_min]
    rw [toENNReal_toReal _ fun r hr =>
      cap'_min_nonneg (fun _ h => cap'_nonneg_of_decode U (scaledCV S cV) v h)
        (fun _ h => cap'_sum_nonneg _ _ (fun e _ _ he => cap'_nonneg_of_decode U (scaledCE S cE) e he) h) hr]
    rfl
  · rfl

private theorem shadowGraph_scaled_eq_shadowGraph' {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    {U S : ℕ} (hU : 0 < U) (hS : 0 < S)
    (cV : Fin n → Option ℕ) (cE : G.edgeSet → Option ℕ) :
    shadowGraph G (scaleCap ((S : ℝ) / U) ∘ capVal ∘ cV) (scaleCap ((S : ℝ) / U) ∘ capVal ∘ cE) =
      shadowGraph' G (decodeCap' U (scaledCV S cV)) (decodeCap' U (scaledCE S cE)) := by
  classical
  ext u v
  simp only [shadowGraph, SimpleGraph.fromRel_adj]
  dsimp only [shadowGraph']
  have hlt : ∀ w : Fin n,
      (scaleCap ((S : ℝ) / U) ∘ capVal ∘ cV) w < G.inflow (scaleCap ((S : ℝ) / U) ∘ capVal ∘ cE) w ↔
      Cap'.lt (decodeCap' U (scaledCV S cV) w)
        (Cap'.sum ((Finset.univ : Finset G.edgeSet).filter fun e' => (G.endpoints e').2 = w)
          (decodeCap' U (scaledCE S cE))) := fun w => by
    rw [inflow_eq_sum_filter]
    have hV := (toENNReal_decodeCap'_scaled hU hS cV w).symm
    have hE : ∀ e, scaleCap ((S : ℝ) / U) (capVal (cE e)) = toENNReal (decodeCap' U (scaledCE S cE) e) :=
      fun e => (toENNReal_decodeCap'_scaled hU hS cE e).symm
    simp only [Function.comp_apply, hV, hE]
    rw [toENNReal_sum _ _ (fun e _ _ he => cap'_nonneg_of_decode U (scaledCE S cE) e he)]
    exact toENNReal_lt_iff _ _ (fun _ h => cap'_nonneg_of_decode U (scaledCV S cV) w h)
      (fun _ h => cap'_sum_nonneg _ _ (fun e _ _ he => cap'_nonneg_of_decode U (scaledCE S cE) e he) h)
  constructor <;> rintro ⟨hne, h1 | h2⟩
  · exact ⟨hne, Or.inl (by rcases h1 with ⟨e, he, hlt'⟩; exact ⟨e, congrArg Prod.fst he, congrArg Prod.snd he, (hlt v).mp hlt'⟩)⟩
  · exact ⟨hne, Or.inr (by rcases h2 with ⟨e, he, hlt'⟩; exact ⟨e, congrArg Prod.fst he, congrArg Prod.snd he, (hlt u).mp hlt'⟩)⟩
  · exact ⟨hne, Or.inl (by rcases h1 with ⟨e, h1', h2', hlt'⟩; exact ⟨e, Prod.ext h1' h2', (hlt v).mpr hlt'⟩)⟩
  · exact ⟨hne, Or.inr (by rcases h2 with ⟨e, h1', h2', hlt'⟩; exact ⟨e, Prod.ext h1' h2', (hlt u).mpr hlt'⟩)⟩

private theorem closedBall_eq_ball' {n : ℕ} (Γ : SimpleGraph (Fin n)) (v : Fin n) (r : ℕ) :
    closedBall Γ v r = ball' Γ v r := by
  induction r with
  | zero =>
    ext u
    simp only [closedBall, ball', Set.mem_setOf_eq, Nat.cast_zero, nonpos_iff_eq_zero,
      SimpleGraph.edist_eq_zero_iff, Function.iterate_zero_apply, Set.mem_singleton_iff]
    exact eq_comm
  | succ r ih =>
    rw [ball', Function.iterate_succ_apply']
    change closedBall Γ v (r + 1) = ball' Γ v r ∪ {u | ∃ w ∈ ball' Γ v r, Γ.Adj w u}
    rw [← ih]
    ext u
    simp only [closedBall, Set.mem_setOf_eq, Set.mem_union]
    constructor
    · intro hle
      have hne : Γ.edist v u ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top (r + 1)) hle
      obtain ⟨p, hp⟩ := Γ.exists_walk_of_edist_ne_top hne
      have hplen : p.length ≤ r + 1 := by
        have h1 : (p.length : ℕ∞) ≤ ((r + 1 : ℕ) : ℕ∞) := by simpa [hp] using hle
        exact Nat.cast_le.mp h1
      rcases Nat.lt_or_eq_of_le hplen with hlt | heq
      · left
        have h1 : (p.length : ℕ∞) ≤ (r : ℕ∞) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp hlt)
        exact (Γ.edist_le p).trans h1
      · right
        cases hrp : p.reverse with
        | nil =>
          have := congrArg SimpleGraph.Walk.length hrp
          simp [heq] at this
        | @cons _ w _ hadj q =>
          refine ⟨w, ?_, hadj.symm⟩
          have hqlen : q.length = r := by
            have := congrArg SimpleGraph.Walk.length hrp
            simp [heq] at this; omega
          have : (q.reverse.length : ℕ∞) ≤ (r : ℕ) := by simp [hqlen]
          exact (Γ.edist_le q.reverse).trans this
    · rintro (hle | ⟨w, hw, hadj⟩)
      · exact hle.trans (by exact_mod_cast Nat.le_succ r)
      · calc Γ.edist v u ≤ Γ.edist v w + Γ.edist w u := Γ.edist_triangle
          _ ≤ (r : ℕ∞) + 1 := add_le_add hw (Γ.edist_le (.cons hadj .nil))
          _ = ((r + 1 : ℕ) : ℕ∞) := by push_cast; rfl

private theorem ballEntropyProfile'_le_two_mul {n : ℕ} {π : Fin n → ℝ} (hπ : ∀ v, 0 < π v)
    (Γ : SimpleGraph (Fin n)) :
    ballEntropyProfile' π Γ ≤ 2 * ballEntropy π Γ := by
  classical
  unfold ballEntropy ballEntropyProfile'
  have hlog2 : Real.log 2 ≤ 1 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have := Real.log_le_log (by norm_num) h2
    rwa [Real.log_exp] at this
  have hterm_nonneg : ∀ (r : ℕ), 0 ≤ ∑ v : Fin n, π v * Real.log (mass π (closedBall Γ v r) / π v) := by
    intro r
    refine Finset.sum_nonneg fun v _ => mul_nonneg (hπ v).le (Real.log_nonneg ?_)
    rw [one_le_div (hπ v)]
    unfold mass
    have hmem : v ∈ closedBall Γ v r := by simp [closedBall]
    calc π v = if v ∈ closedBall Γ v r then π v else 0 := by rw [if_pos hmem]
      _ ≤ ∑ u : Fin n, if u ∈ closedBall Γ v r then π u else 0 :=
        Finset.single_le_sum (f := fun u => if u ∈ closedBall Γ v r then π u else 0)
          (fun u _ => by split_ifs <;> [exact (hπ u).le; exact le_rfl]) (Finset.mem_univ v)
  have hH_pos : ∀ r : ℕ, 1 ≤ r → 0 < ∑ i ∈ Finset.Icc 1 r, (1 : ℝ) / (i : ℝ) := fun r hr =>
    Finset.sum_pos (fun i hi => div_pos one_pos (Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hi).1; omega)))
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hr⟩⟩
  have hne : {x : ℝ | ∃ r : ℕ, 1 ≤ r ∧
      x = ((∑ v : Fin n, π v * Real.log (mass π (closedBall Γ v r) / π v)) + (r : ℝ)) /
          (∑ i ∈ Finset.Icc 1 r, (1 : ℝ) / (i : ℝ))}.Nonempty :=
    ⟨_, 1, le_rfl, rfl⟩
  have hbdd' : BddBelow {x : ℝ | ∃ r : ℕ, 1 ≤ r ∧
      x = ((∑ v : Fin n, π v * Real.log (mass π (ball' Γ v r) / π v)) + (1 / 2 + Real.log 2) * (r : ℝ)) /
          (∑ i ∈ Finset.Icc 1 r, (1 : ℝ) / (i : ℝ))} := by
    refine ⟨0, ?_⟩
    rintro x ⟨r, hr, rfl⟩
    have hE := hterm_nonneg r
    simp_rw [closedBall_eq_ball'] at hE
    exact div_nonneg (add_nonneg hE (mul_nonneg (by positivity) (Nat.cast_nonneg r))) (hH_pos r hr).le
  rw [← div_le_iff₀' (by norm_num : (0 : ℝ) < 2)]
  refine le_csInf hne ?_
  rintro _ ⟨r, hr, rfl⟩
  rw [div_le_iff₀' (by norm_num : (0 : ℝ) < 2)]
  refine (csInf_le hbdd' ⟨r, hr, rfl⟩).trans ?_
  simp only [← closedBall_eq_ball']
  have hH := hH_pos r hr
  have hE := hterm_nonneg r
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right hH]
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  nlinarith

private theorem ballEntropy_nonneg {n : ℕ} {π : Fin n → ℝ} (hπ : ∀ v, 0 < π v)
    (Γ : SimpleGraph (Fin n)) : 0 ≤ ballEntropy π Γ := by
  classical
  unfold ballEntropy
  refine Real.sInf_nonneg ?_
  rintro _ ⟨r, hr, rfl⟩
  refine div_nonneg (add_nonneg ?_ (Nat.cast_nonneg r)) ?_
  · refine Finset.sum_nonneg fun v _ => mul_nonneg (hπ v).le (Real.log_nonneg ?_)
    rw [one_le_div (hπ v)]
    unfold mass
    have hmem : v ∈ closedBall Γ v r := by simp [closedBall]
    calc π v = if v ∈ closedBall Γ v r then π v else 0 := by rw [if_pos hmem]
      _ ≤ ∑ u : Fin n, if u ∈ closedBall Γ v r then π u else 0 :=
        Finset.single_le_sum (f := fun u => if u ∈ closedBall Γ v r then π u else 0)
          (fun u _ => by split_ifs <;> [exact (hπ u).le; exact le_rfl]) (Finset.mem_univ v)
  · exact (Finset.sum_pos (fun i hi => div_pos one_pos (Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hi).1; omega)))
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hr⟩⟩).le

private theorem capRatio_nonneg {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    {π : Fin n → ℝ} (hπ : ∀ v, 0 < π v) (cV : Fin n → ℝ≥0∞) (cE : G.edgeSet → ℝ≥0∞) :
    0 ≤ capRatio G π cV cE := by
  unfold capRatio
  split_ifs with h
  · refine le_trans ?_ (Finset.le_sup' (f := fun v => (min (cV v) (G.inflow cE v)).toReal / π v)
      (Finset.mem_univ ⟨0, h⟩))
    exact div_nonneg ENNReal.toReal_nonneg (hπ _).le
  · exact le_rfl

private theorem isCirculation_scaled_iff {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    {U S : ℕ} (hU : 0 < U) (hS : 0 < S)
    (cV : Fin n → Option ℕ) (cE : G.edgeSet → Option ℕ) (x : G.edgeSet → ℝ) :
    IsCirculation G (scaleCap ((S : ℝ) / U) ∘ capVal ∘ cV) (scaleCap ((S : ℝ) / U) ∘ capVal ∘ cE) x ↔
      IsCirculation' G (decodeCap' U (scaledCV S cV)) (decodeCap' U (scaledCE S cE)) x := by
  classical
  unfold IsCirculation IsCirculation' MultiDigraph.inflow MultiDigraph.outflow
  have hV : ∀ v, scaleCap ((S : ℝ) / U) (capVal (cV v)) = toENNReal (decodeCap' U (scaledCV S cV) v) :=
    fun v => (toENNReal_decodeCap'_scaled hU hS cV v).symm
  have hE : ∀ e, scaleCap ((S : ℝ) / U) (capVal (cE e)) = toENNReal (decodeCap' U (scaledCE S cE) e) :=
    fun e => (toENNReal_decodeCap'_scaled hU hS cE e).symm
  simp only [Function.comp_apply, hV, hE]
  constructor
  · rintro ⟨h0, he, hbal, hv⟩
    refine ⟨h0, fun e => (toENNReal_le_iff _ (h0 e) _ (fun _ h => cap'_nonneg_of_decode U (scaledCE S cE) e h)).mp (he e),
      fun v => by convert hbal v,
      fun v => (toENNReal_le_iff _ (Finset.sum_nonneg fun e _ => by split_ifs <;> [exact h0 e; exact le_rfl]) _
        (fun _ h => cap'_nonneg_of_decode U (scaledCV S cV) v h)).mp (by convert hv v)⟩
  · rintro ⟨h0, he, hbal, hv⟩
    refine ⟨h0, fun e => (toENNReal_le_iff _ (h0 e) _ (fun _ h => cap'_nonneg_of_decode U (scaledCE S cE) e h)).mpr (he e),
      fun v => by convert hbal v,
      fun v => (toENNReal_le_iff _ (Finset.sum_nonneg fun e _ => by split_ifs <;> [exact h0 e; exact le_rfl]) _
        (fun _ h => cap'_nonneg_of_decode U (scaledCV S cV) v h)).mpr (by convert hv v)⟩

private theorem embedCost_scaled_eq_embedCost' {n m k : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    {U S : ℕ} (hU : 0 < U) (hS : 0 < S)
    (cV : Fin n → Option ℕ) (cE : G.edgeSet → Option ℕ) (f : Fin n → Fin k → ℝ) :
    embedCost G (scaleCap ((S : ℝ) / U) ∘ capVal ∘ cV) (scaleCap ((S : ℝ) / U) ∘ capVal ∘ cE) f =
      embedCost' G (decodeCap' U (scaledCV S cV)) (decodeCap' U (scaledCE S cE)) f := by
  classical
  unfold embedCost embedCost' sqDist'
  simp_rw [isCirculation_scaled_iff G hU hS]

private theorem isBalanced_iff_ofReal {n k : ℕ} (π : Fin n → ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (f : Fin n → Fin k → ℝ) :
    IsBalanced π (ENNReal.ofReal κ) f ↔ IsBalanced' π κ f := by
  unfold IsBalanced IsBalanced' IsCentred IsCentred' normSq normSq' vecNormSq'
  simp only [ENNReal.ofReal_le_ofReal_iff hκ]

private theorem spectralExpansion_scaled_eq_targetGamma' {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (w : Fin n → ℕ) {U S : ℕ} (hU : 0 < U) (hS : 0 < S)
    (cV : Fin n → Option ℕ) (cE : G.edgeSet → Option ℕ)
    (κ : Option ℚ) (hκ : ∀ q, κ = some q → 0 < q) :
    spectralExpansion G (normalizeWeight w) (scaleCap ((S : ℝ) / U) ∘ capVal ∘ cV)
        (scaleCap ((S : ℝ) / U) ∘ capVal ∘ cE) (κ.elim ⊤ fun q => ENNReal.ofReal (q : ℝ)) =
      targetGamma' G (decodeMeasure' w) (decodeCap' U (scaledCV S cV)) (decodeCap' U (scaledCE S cE))
        ((kappaToNatPair κ).map fun p => (p.1 : ℝ) / p.2) := by
  unfold spectralExpansion targetGamma' kappaToNatPair
  cases hκc : κ with
  | none =>
    simp only [Option.elim_none, Option.map_none]
    congr 1; ext r; constructor
    · rintro ⟨f, ⟨hc, hn, _⟩, rfl⟩; exact ⟨f, hc, hn, embedCost_scaled_eq_embedCost' G hU hS cV cE f⟩
    · rintro ⟨f, hc, hn, rfl⟩; exact ⟨f, ⟨hc, hn, fun _ => le_top⟩, (embedCost_scaled_eq_embedCost' G hU hS cV cE f).symm⟩
  | some q =>
    have hq0 : 0 < q := hκ q hκc
    have hqR : (q : ℝ) = (q.num.natAbs : ℝ) / (q.den : ℝ) := rat_cast_eq_natAbs_div hq0
    simp only [Option.elim_some, Option.map_some]
    rw [← hqR]
    congr 1; ext r; constructor
    · rintro ⟨f, hb, rfl⟩
      exact ⟨f, (isBalanced_iff_ofReal _ (by exact_mod_cast hq0.le) f).mp hb,
        embedCost_scaled_eq_embedCost' G hU hS cV cE f⟩
    · rintro ⟨f, hb, rfl⟩
      exact ⟨f, (isBalanced_iff_ofReal _ (by exact_mod_cast hq0.le) f).mpr hb,
        (embedCost_scaled_eq_embedCost' G hU hS cV cE f).symm⟩

private theorem effKappa'_kappaToNatPair {n : ℕ} (w : Fin n → ℕ) (κ : Option ℚ)
    (hκ : ∀ q, κ = some q → 0 < q) :
    effKappa' w (kappaToNatPair κ) = κ.elim (∑ v : Fin n, (w v : ℝ)) fun q => (q : ℝ) := by
  cases hκc : κ with
  | none => rfl
  | some q =>
    simp only [kappaToNatPair, Option.map_some, effKappa', Option.elim_some]
    exact (rat_cast_eq_natAbs_div (hκ q hκc)).symm

private theorem effKappa_pos {n : ℕ} (w : Fin n → ℕ) (hn : 2 ≤ n) (hw : ∀ v, 0 < w v)
    (κ : Option ℚ) (hκ : ∀ q, κ = some q → 1 ≤ q) :
    0 < κ.elim (∑ v : Fin n, (w v : ℝ)) fun q => (q : ℝ) := by
  cases hκc : κ with
  | none =>
    simp only [Option.elim_none]
    have hv : (0 : ℝ) < (w ⟨0, by omega⟩ : ℝ) := Nat.cast_pos.mpr (hw ⟨0, by omega⟩)
    exact lt_of_lt_of_le hv (Finset.single_le_sum (fun v _ => Nat.cast_nonneg (w v)) (Finset.mem_univ _))
  | some q =>
    simp only [Option.elim_some]
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hκ q hκc)
    linarith

/-! ## 2. Metadata-padding wrapper `Certificate.prependOptMeta` -/

/-- Expand a 4-word optimization metadata header `[a, b, c, d]` into `a :: b :: c :: padWord d`
so `postNativeOptProg` has `O(log d)` budget for Euclid GCD reduction. -/
def padOptMeta : List ℕ → List ℕ
  | [a, b, c, d] => a :: b :: c :: padWord d
  | md => md

private def clearVars7 : Stmt :=
  .seq (.setVar 0 (.lit 0))
    (.seq (.setVar 1 (.lit 0))
      (.seq (.setVar 2 (.lit 0))
        (.seq (.setVar 3 (.lit 0))
          (.seq (.setVar 4 (.lit 0))
            (.seq (.setVar 5 (.lit 0))
              (.setVar 6 (.lit 0)))))))

private theorem clearVars7_exec {procs : List Proc} {W : ℕ} (h0W : 0 < W)
    (env : Env) (hp : List (Array ℕ)) (inp out : List ℕ)
    (hhi : ∀ v, 7 ≤ v → env v = 0) :
    Exec procs W clearVars7 ⟨env, hp, inp, out⟩ ⟨Env.empty, hp, inp, out⟩ 7 := by
  have heq : ((((((env.set 0 0).set 1 0).set 2 0).set 3 0).set 4 0).set 5 0).set 6 0 = Env.empty := by
    funext v
    match v with
    | 0 => simp [Env.empty, Env.set_ne]
    | 1 => simp [Env.empty, Env.set_ne]
    | 2 => simp [Env.empty, Env.set_ne]
    | 3 => simp [Env.empty, Env.set_ne]
    | 4 => simp [Env.empty, Env.set_ne]
    | 5 => simp [Env.empty, Env.set_ne]
    | 6 => simp [Env.empty, Env.set_ne]
    | v + 7 =>
      simp only [Env.set_ne _ _ (Nat.ne_of_gt (Nat.lt_add_left v (by decide : 6 < 7))),
        Env.set_ne _ _ (Nat.ne_of_gt (Nat.lt_add_left v (by decide : 5 < 7))),
        Env.set_ne _ _ (Nat.ne_of_gt (Nat.lt_add_left v (by decide : 4 < 7))),
        Env.set_ne _ _ (Nat.ne_of_gt (Nat.lt_add_left v (by decide : 3 < 7))),
        Env.set_ne _ _ (Nat.ne_of_gt (Nat.lt_add_left v (by decide : 2 < 7))),
        Env.set_ne _ _ (Nat.ne_of_gt (Nat.lt_add_left v (by decide : 1 < 7))),
        Env.set_ne _ _ (Nat.ne_of_gt (Nat.lt_add_left v (by decide : 0 < 7))), Env.empty]
      exact hhi (v + 7) (Nat.le_add_left 7 v)
  have h1 : Exec procs W (.setVar 0 (.lit 0)) ⟨env, hp, inp, out⟩ ⟨env.set 0 0, hp, inp, out⟩ 1 :=
    .setVar _ (by simp [evalExpr, h0W])
  have h2 : Exec procs W (.setVar 1 (.lit 0)) ⟨env.set 0 0, hp, inp, out⟩ ⟨(env.set 0 0).set 1 0, hp, inp, out⟩ 1 :=
    .setVar _ (by simp [evalExpr, h0W])
  have h3 : Exec procs W (.setVar 2 (.lit 0)) ⟨(env.set 0 0).set 1 0, hp, inp, out⟩
      ⟨((env.set 0 0).set 1 0).set 2 0, hp, inp, out⟩ 1 := .setVar _ (by simp [evalExpr, h0W])
  have h4 : Exec procs W (.setVar 3 (.lit 0)) ⟨((env.set 0 0).set 1 0).set 2 0, hp, inp, out⟩
      ⟨(((env.set 0 0).set 1 0).set 2 0).set 3 0, hp, inp, out⟩ 1 := .setVar _ (by simp [evalExpr, h0W])
  have h5 : Exec procs W (.setVar 4 (.lit 0)) ⟨(((env.set 0 0).set 1 0).set 2 0).set 3 0, hp, inp, out⟩
      ⟨((((env.set 0 0).set 1 0).set 2 0).set 3 0).set 4 0, hp, inp, out⟩ 1 := .setVar _ (by simp [evalExpr, h0W])
  have h6 : Exec procs W (.setVar 5 (.lit 0)) ⟨((((env.set 0 0).set 1 0).set 2 0).set 3 0).set 4 0, hp, inp, out⟩
      ⟨(((((env.set 0 0).set 1 0).set 2 0).set 3 0).set 4 0).set 5 0, hp, inp, out⟩ 1 := .setVar _ (by simp [evalExpr, h0W])
  have h7 : Exec procs W (.setVar 6 (.lit 0)) ⟨(((((env.set 0 0).set 1 0).set 2 0).set 3 0).set 4 0).set 5 0, hp, inp, out⟩
      ⟨Env.empty, hp, inp, out⟩ 1 := by
    have h := Exec.setVar (procs := procs) (W := W) (x := 6) (e := .lit 0) (v := 0)
      ⟨(((((env.set 0 0).set 1 0).set 2 0).set 3 0).set 4 0).set 5 0, hp, inp, out⟩
      (by simp [evalExpr, h0W])
    simpa [heq] using h
  exact .seq h1 (.seq h2 (.seq h3 (.seq h4 (.seq h5 (.seq h6 h7)))))

private def padOptMetaStmt : Stmt :=
  .seq (.readIn 0)
    (.seq
      (.ifThenElse (.bin .eq (.var 0) (.lit 4))
        (.seq (.readIn 3)
          (.seq (.readIn 4)
            (.seq (.readIn 5)
              (.seq (.readIn 6)
                (.seq (NativePreCodec.computeLog2 6 1 2)
                  (.seq (.writeOut (.bin .add (.lit 4) (.var 1)))
                    (.seq (.writeOut (.var 3))
                      (.seq (.writeOut (.var 4))
                        (.seq (.writeOut (.var 5))
                          (.seq (.writeOut (.var 6))
                            (writeZeros 1 2)))))))))))
        (.seq (.writeOut (.var 0))
          (.seq (.setVar 1 (.lit 0))
            (.whileLoop (.bin .less (.var 1) (.var 0))
              (.seq (.readIn 2)
                (.seq (.writeOut (.var 2))
                  (.setVar 1 (.bin .add (.var 1) (.lit 1)))))))))
      clearVars7)

private theorem padOptMetaStmt_maxVar : padOptMetaStmt.maxVar ≤ 7 := by decide

private theorem padOptMetaStmt_wf (procs : List Proc) : padOptMetaStmt.wfCalls procs := by
  simp [padOptMetaStmt, NativePreCodec.computeLog2_wf, writeZeros_wf, clearVars7, Stmt.wfCalls]

private theorem exec_nil_mono {procs : List Proc} {W s st₀ st₁ k}
    (h : Exec [] W s st₀ st₁ k) : Exec procs W s st₀ st₁ k := by
  induction h with
  | skip st => exact .skip st
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | setVar st he => exact .setVar st he
  | alloc st h1 h2 h3 => exact .alloc st h1 h2 h3
  | load st h1 h2 h3 h4 h5 => exact .load st h1 h2 h3 h4 h5
  | store st h1 h2 h3 h4 h5 => exact .store st h1 h2 h3 h4 h5
  | lenOf st h1 h2 h3 => exact .lenOf st h1 h2 h3
  | ifTrue he hne _ ih => exact .ifTrue he hne ih
  | ifFalse he _ ih => exact .ifFalse he ih
  | whileFalse he => exact .whileFalse he
  | whileTrue he hne _ _ ih₁ ih₂ => exact .whileTrue he hne ih₁ ih₂
  | call hp => simp at hp
  | withArena _ ih => exact .withArena ih
  | readIn st h1 h2 => exact .readIn st h1 h2
  | writeOut st he => exact .writeOut st he

private theorem copyLoop_exec {procs : List Proc} {W : ℕ} (h1W : 1 < W)
    (len : ℕ) (hlenW : len + 1 < W) (xs rest out : List ℕ) (hxsW : ∀ v ∈ xs, v < W) :
    ∀ (env : Env) (i : ℕ), i + xs.length = len → env 0 = len → env 1 = i →
      (∀ v, 7 ≤ v → env v = 0) →
      ∃ env' k, Exec procs W
        (.whileLoop (.bin .less (.var 1) (.var 0))
          (.seq (.readIn 2) (.seq (.writeOut (.var 2)) (.setVar 1 (.bin .add (.var 1) (.lit 1))))))
        ⟨env, [], xs ++ rest, out⟩ ⟨env', [], rest, out ++ xs⟩ k ∧
        k ≤ 4 * xs.length + 1 ∧ (∀ v, 7 ≤ v → env' v = 0) := by
  induction xs generalizing out with
  | nil =>
    intro env i hi h0 h1 hhi
    simp only [List.length_nil, Nat.add_zero] at hi
    simp only [List.nil_append, List.append_nil, List.length_nil]
    refine ⟨env, 1, .whileFalse (by simp [evalExpr, evalBinOp, h0, h1, hi, h1W, show len < W by omega,
      show 0 < W by omega]), by omega, hhi⟩
  | cons a t ih =>
    intro env i hi h0 h1 hhi
    simp only [List.length_cons] at hi
    have haW : a < W := hxsW a List.mem_cons_self
    have hcond : evalExpr W env (.bin .less (.var 1) (.var 0)) = some 1 := by
      simp [evalExpr, evalBinOp, h0, h1, show i < W by omega, show len < W by omega, show i < len by omega, h1W]
    let env1 := env.set 2 a
    have sr : Exec procs W (.readIn 2) ⟨env, [], a :: (t ++ rest), out⟩ ⟨env1, [], t ++ rest, out⟩ 1 :=
      .readIn _ rfl haW
    have sw : Exec procs W (.writeOut (.var 2)) ⟨env1, [], t ++ rest, out⟩ ⟨env1, [], t ++ rest, out ++ [a]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, env1, haW])
    let env2 := env1.set 1 (i + 1)
    have si : Exec procs W (.setVar 1 (.bin .add (.var 1) (.lit 1)))
        ⟨env1, [], t ++ rest, out ++ [a]⟩ ⟨env2, [], t ++ rest, out ++ [a]⟩ 1 :=
      .setVar _ (by simp [evalExpr, evalBinOp, env1, h1, h1W, show i < W by omega, show i + 1 < W by omega])
    obtain ⟨env', k', sRest, hk', hhi'⟩ := ih (out := out ++ [a])
      (fun v hv => hxsW v (List.mem_cons_of_mem _ hv)) env2 (i + 1) (by omega)
      (by simp [env2, env1, h0]) (by simp [env2])
      (fun v hv => by
        dsimp only [env2, env1]
        rw [Env.set_ne _ _ (by intro h; subst h; exact absurd hv (by decide)),
            Env.set_ne _ _ (by intro h; subst h; exact absurd hv (by decide))]
        exact hhi v hv)
    refine ⟨env', 1 + (1 + (1 + 1)) + k', .whileTrue (v := 1) hcond (by decide) (.seq sr (.seq sw si))
      (by simpa [List.append_assoc] using sRest), by simp only [List.length_cons]; omega, hhi'⟩

private theorem padOptMetaStmt_exec {procs : List Proc} {W : ℕ}
    (md rest : List ℕ) (h4W : 4 < W)
    (hlenW : md.length + 1 < W) (hvalsW : ∀ v ∈ md, v < W)
    (hlogW : Nat.log 2 (md.getD 3 0) + 5 < W) :
    ∃ k, Exec procs W padOptMetaStmt
      ⟨Env.empty, [], md.length :: md ++ rest, []⟩
      ⟨Env.empty, [], rest, (padOptMeta md).length :: padOptMeta md⟩ k ∧
      k ≤ 4 * md.length + 6 * Nat.log 2 (md.getD 3 0) + 30 := by
  have h0W : 0 < W := by omega
  have h1W : 1 < W := by omega
  have h2W : 2 < W := by omega
  let e0 := Env.empty.set 0 md.length
  have sLen : Exec procs W (.readIn 0) ⟨Env.empty, [], md.length :: (md ++ rest), []⟩
      ⟨e0, [], md ++ rest, []⟩ 1 := .readIn _ rfl (by omega)
  by_cases hlen4 : md.length = 4
  · rcases md with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at hlen4
    have haW : a < W := hvalsW a (by simp)
    have hbW : b < W := hvalsW b (by simp)
    have hcW : c < W := hvalsW c (by simp)
    have hdW : d < W := hvalsW d (by simp)
    have hlogdW : Nat.log 2 d + 5 < W := by simpa using hlogW
    have hcond : evalExpr W e0 (.bin .eq (.var 0) (.lit 4)) = some 1 := by
      simp [evalExpr, evalBinOp, e0, h4W, h1W]
    let e1 := e0.set 3 a
    let e2 := e1.set 4 b
    let e3 := e2.set 5 c
    let e4 := e3.set 6 d
    have sr3 : Exec procs W (.readIn 3) ⟨e0, [], a :: b :: c :: d :: rest, []⟩ ⟨e1, [], b :: c :: d :: rest, []⟩ 1 :=
      .readIn _ rfl haW
    have sr4 : Exec procs W (.readIn 4) ⟨e1, [], b :: c :: d :: rest, []⟩ ⟨e2, [], c :: d :: rest, []⟩ 1 :=
      .readIn _ rfl hbW
    have sr5 : Exec procs W (.readIn 5) ⟨e2, [], c :: d :: rest, []⟩ ⟨e3, [], d :: rest, []⟩ 1 :=
      .readIn _ rfl hcW
    have sr6 : Exec procs W (.readIn 6) ⟨e3, [], d :: rest, []⟩ ⟨e4, [], rest, []⟩ 1 :=
      .readIn _ rfl hdW
    obtain ⟨e5, kL, sL0, hkL, hLog5, hpL⟩ := NativePreCodec.computeLog2_exec (W := W)
      (x := d) (xV := 6) (resV := 1) (curV := 2) (st := ⟨e4, [], rest, []⟩)
      (by decide) (by decide) (by decide) h2W hdW (by simp [e4])
    have sL : Exec procs W (NativePreCodec.computeLog2 6 1 2) ⟨e4, [], rest, []⟩ ⟨e5, [], rest, []⟩ kL :=
      exec_nil_mono sL0
    have h53 : e5 3 = a := (hpL 3 (by decide) (by decide)).trans (by simp [e4, e3, e2, e1])
    have h54 : e5 4 = b := (hpL 4 (by decide) (by decide)).trans (by simp [e4, e3, e2])
    have h55 : e5 5 = c := (hpL 5 (by decide) (by decide)).trans (by simp [e4, e3])
    have h56 : e5 6 = d := (hpL 6 (by decide) (by decide)).trans (by simp [e4])
    have sw0 : Exec procs W (.writeOut (.bin .add (.lit 4) (.var 1))) ⟨e5, [], rest, []⟩
        ⟨e5, [], rest, [4 + Nat.log 2 d]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, evalBinOp, hLog5, h4W, show Nat.log 2 d < W by omega,
        show 4 + Nat.log 2 d < W by omega])
    have sw3 : Exec procs W (.writeOut (.var 3)) ⟨e5, [], rest, [4 + Nat.log 2 d]⟩
        ⟨e5, [], rest, [4 + Nat.log 2 d, a]⟩ 1 := .writeOut _ (by simp [evalExpr, h53, haW])
    have sw4 : Exec procs W (.writeOut (.var 4)) ⟨e5, [], rest, [4 + Nat.log 2 d, a]⟩
        ⟨e5, [], rest, [4 + Nat.log 2 d, a, b]⟩ 1 := .writeOut _ (by simp [evalExpr, h54, hbW])
    have sw5 : Exec procs W (.writeOut (.var 5)) ⟨e5, [], rest, [4 + Nat.log 2 d, a, b]⟩
        ⟨e5, [], rest, [4 + Nat.log 2 d, a, b, c]⟩ 1 := .writeOut _ (by simp [evalExpr, h55, hcW])
    have sw6 : Exec procs W (.writeOut (.var 6)) ⟨e5, [], rest, [4 + Nat.log 2 d, a, b, c]⟩
        ⟨e5, [], rest, [4 + Nat.log 2 d, a, b, c, d]⟩ 1 := .writeOut _ (by simp [evalExpr, h56, hdW])
    obtain ⟨e6, kZ, sZ0, hkZ, hpZ⟩ := writeZeros_exec (W := W)
      (c := Nat.log 2 d) (cntV := 1) (idxV := 2) (st := ⟨e5, [], rest, [4 + Nat.log 2 d, a, b, c, d]⟩)
      (by decide) (by omega) hLog5
    have sZ : Exec procs W (writeZeros 1 2) ⟨e5, [], rest, [4 + Nat.log 2 d, a, b, c, d]⟩
        ⟨e6, [], rest, [4 + Nat.log 2 d, a, b, c, d] ++ List.replicate (Nat.log 2 d) 0⟩ kZ :=
      exec_nil_mono sZ0
    have hhi6 : ∀ v, 7 ≤ v → e6 v = 0 := fun v hv => by
      have hne : ∀ u : Var, u < 7 → v ≠ u := fun u hu => Nat.ne_of_gt (Nat.lt_of_lt_of_le hu hv)
      rw [hpZ v (hne 2 (by decide))]; dsimp only
      rw [hpL v (hne 1 (by decide)) (hne 2 (by decide))]; dsimp only
      dsimp only [e4, e3, e2, e1, e0]
      rw [Env.set_ne _ _ (hne 6 (by decide)), Env.set_ne _ _ (hne 5 (by decide)),
          Env.set_ne _ _ (hne 4 (by decide)), Env.set_ne _ _ (hne 3 (by decide)),
          Env.set_ne _ _ (hne 0 (by decide))]; rfl
    have hout : [4 + Nat.log 2 d, a, b, c, d] ++ List.replicate (Nat.log 2 d) 0 =
        (padOptMeta [a, b, c, d]).length :: padOptMeta [a, b, c, d] := by
      simp only [padOptMeta, padWord, List.length_cons, List.length_append, List.length_replicate,
        List.cons_append, List.nil_append]
      congr 1; omega
    have sZ' : Exec procs W (writeZeros 1 2) ⟨e5, [], rest, [4 + Nat.log 2 d, a, b, c, d]⟩
        ⟨e6, [], rest, (padOptMeta [a, b, c, d]).length :: padOptMeta [a, b, c, d]⟩ kZ := by
      rw [← hout]; exact sZ
    have sClr := clearVars7_exec (procs := procs) h0W e6 [] rest
      ((padOptMeta [a, b, c, d]).length :: padOptMeta [a, b, c, d]) hhi6
    refine ⟨_, .seq sLen (.seq (.ifTrue (v := 1) hcond (by decide)
      (.seq sr3 (.seq sr4 (.seq sr5 (.seq sr6 (.seq sL (.seq sw0 (.seq sw3 (.seq sw4 (.seq sw5 (.seq sw6 sZ')))))))))))
      sClr), ?_⟩
    simp only [List.length_cons, List.length_nil, List.getD_cons_succ, List.getD_cons_zero]
    omega
  · have hpad_eq : padOptMeta md = md := by
      rcases md with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp_all [padOptMeta]
    have hcond : evalExpr W e0 (.bin .eq (.var 0) (.lit 4)) = some 0 := by
      simp [evalExpr, evalBinOp, e0, h4W, h1W, h0W, show md.length < W by omega, hlen4]
    have sw0 : Exec procs W (.writeOut (.var 0)) ⟨e0, [], md ++ rest, []⟩
        ⟨e0, [], md ++ rest, [md.length]⟩ 1 := .writeOut _ (by simp [evalExpr, e0, show md.length < W by omega])
    let e1 := e0.set 1 0
    have si0 : Exec procs W (.setVar 1 (.lit 0)) ⟨e0, [], md ++ rest, [md.length]⟩
        ⟨e1, [], md ++ rest, [md.length]⟩ 1 := .setVar _ (by simp [evalExpr, h0W])
    obtain ⟨e2, kC, sC, hkC, hhi2⟩ := copyLoop_exec (procs := procs) h1W md.length hlenW
      md rest [md.length] hvalsW e1 0 (by omega) (by simp [e1, e0]) (by simp [e1])
      (fun v hv => by
        dsimp only [e1, e0]
        rw [Env.set_ne _ _ (by intro h; subst h; exact absurd hv (by decide)),
            Env.set_ne _ _ (by intro h; subst h; exact absurd hv (by decide))]; rfl)
    have sClr := clearVars7_exec (procs := procs) h0W e2 [] rest ([md.length] ++ md) hhi2
    refine ⟨_, .seq sLen (.seq (.ifFalse hcond (.seq sw0 (.seq si0 sC)))
      (by simpa [hpad_eq] using sClr)), by omega⟩

private def prependOptMetaProg (pSol : Prog) : Prog where
  procs := pSol.procs
  mainLocals := max 7 pSol.mainLocals
  main := .seq padOptMetaStmt pSol.main

private theorem prependOptMetaProg_wf {pSol : Prog} (hwf : pSol.wf) :
    (prependOptMetaProg pSol).wf := by
  refine ⟨?_, ⟨padOptMetaStmt_wf pSol.procs, hwf.2.1⟩, hwf.2.2⟩
  change max padOptMetaStmt.maxVar pSol.main.maxVar ≤ max 7 pSol.mainLocals
  exact max_le_max padOptMetaStmt_maxVar hwf.1

private theorem Certificate.prependOptMeta {InnerIn InnerOut : Type}
    [Code InnerIn ℕ] [Code InnerOut ℕ]
    {pSol : Prog} {fSol : InnerIn × List ℕ → InnerOut} {solBudget : InnerIn × List ℕ → ℕ}
    (cert : Certificate pSol ⟨fun z y => y = fSol z⟩ solBudget) :
    Certificate (prependOptMetaProg pSol)
      ⟨fun (z : (List ℕ × InnerIn) × List ℕ) y => y = (padOptMeta z.1.1, fSol (z.1.2, z.2))⟩
      (fun z => solBudget (z.1.2, z.2) + 4 * z.1.1.length + 6 * Nat.log 2 (z.1.1.getD 3 0) + 30) := by
  obtain ⟨W, T, factor, hW1, ⟨Cs, ds, hPoly⟩, hReal, hTle⟩ := cert.proof
  refine ⟨prependOptMetaProg_wf cert.formed, ?_⟩
  let W' : (List ℕ × InnerIn) × List ℕ → ℕ := fun z => max (W (z.1.2, z.2)) (inputMetric z + 10)
  let T' : (List ℕ × InnerIn) × List ℕ → ℕ :=
    fun z => T (z.1.2, z.2) + 4 * z.1.1.length + 6 * Nat.log 2 (z.1.1.getD 3 0) + 30
  have hmet_sub : ∀ z : (List ℕ × InnerIn) × List ℕ, inputMetric (z.1.2, z.2) ≤ inputMetric z := by
    intro ⟨⟨md, inner⟩, bits⟩
    have henc : Code.encode (Value := ℕ) ((md, inner), bits) =
        Code.encode (Value := ℕ) md ++ Code.encode (Value := ℕ) (inner, bits) := by
      change (Code.encode (Value := ℕ) md ++ Code.encode (Value := ℕ) inner) ++ Code.encode (Value := ℕ) bits = _
      exact List.append_assoc _ _ _
    refine inputMetric_le_of_bounds (inner, bits) ?_ ?_
    · have h1 := length_le_inputMetric ((md, inner), bits); rw [henc, List.length_append] at h1; omega
    · intro v hv; apply le_inputMetric ((md, inner), bits); rw [henc]; exact List.mem_append_right _ hv
  have hmlen : ∀ z : (List ℕ × InnerIn) × List ℕ, z.1.1.length ≤ inputMetric z := by
    intro ⟨⟨md, inner⟩, bits⟩
    have h1 := length_le_inputMetric ((md, inner), bits)
    change (Code.encode (Value := ℕ) md ++ Code.encode (Value := ℕ) inner ++ Code.encode (Value := ℕ) bits).length ≤ _ at h1
    rw [code_list_nat] at h1; simp only [List.length_append, List.length_cons] at h1; dsimp only; omega
  have hget3 : ∀ z : (List ℕ × InnerIn) × List ℕ, z.1.1.getD 3 0 ≤ inputMetric z := by
    intro ⟨⟨md, inner⟩, bits⟩
    by_cases h3 : 3 < md.length
    · rw [List.getD_eq_getElem _ _ h3]
      apply le_inputMetric ((md, inner), bits)
      change md[3] ∈ (Code.encode (Value := ℕ) md ++ Code.encode (Value := ℕ) inner) ++ Code.encode (Value := ℕ) bits
      rw [code_list_nat]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.getElem_mem h3)))
    · rw [List.getD_eq_default _ _ (by dsimp only; omega)]; exact Nat.zero_le _
  refine ⟨W', T', max factor 1, fun z => le_trans (by omega) (le_max_right _ _), ?_, ?_, ?_⟩
  · refine ⟨Cs + 42, max ds 1, fun z => ?_⟩
    have hp := hPoly (z.1.2, z.2)
    have hm := hmet_sub z
    have hl := hmlen z
    have hlog3 : Nat.log 2 (z.1.1.getD 3 0) ≤ inputMetric z := (Nat.log_le_self 2 _).trans (hget3 z)
    have hpow1 : (inputMetric (z.1.2, z.2) + 2) ^ ds ≤ (inputMetric z + 2) ^ max ds 1 :=
      (Nat.pow_le_pow_left (by omega) ds).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    have hpow2 : inputMetric z + 2 ≤ (inputMetric z + 2) ^ max ds 1 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < inputMetric z + 2 by omega) (le_max_right ds 1)
    have hWT : W (z.1.2, z.2) + T (z.1.2, z.2) ≤ Cs * (inputMetric z + 2) ^ max ds 1 :=
      hp.trans (Nat.mul_le_mul_left Cs hpow1)
    have hW'le : W' z ≤ W (z.1.2, z.2) + (inputMetric z + 10) := by dsimp only [W']; omega
    have hdist : (Cs + 42) * (inputMetric z + 2) ^ max ds 1 =
        Cs * (inputMetric z + 2) ^ max ds 1 + 42 * (inputMetric z + 2) ^ max ds 1 := by ring
    dsimp only [T']; omega
  · intro ⟨⟨md, inner⟩, bits⟩
    obtain ⟨y, st, k, hex, hk, hin, hout, rfl⟩ := hReal (inner, bits)
    have hW_ge : W (inner, bits) ≤ W' ((md, inner), bits) := le_max_left _ _
    have hW_gt : 4 < W' ((md, inner), bits) := lt_of_lt_of_le (by omega) (le_max_right _ _)
    have henc_in : Code.encode (Value := ℕ) ((md, inner), bits) =
        md.length :: md ++ Code.encode (Value := ℕ) (inner, bits) := by
      change (Code.encode (Value := ℕ) md ++ Code.encode (Value := ℕ) inner) ++ Code.encode (Value := ℕ) bits = _
      rw [code_list_nat, List.append_assoc, List.cons_append]; rfl
    have hlenW : md.length + 1 < W' ((md, inner), bits) := by
      have h1 : md.length ≤ inputMetric ((md, inner), bits) := hmlen ((md, inner), bits)
      dsimp only [W']; omega
    have hvalsW : ∀ v ∈ md, v < W' ((md, inner), bits) := fun v hv => by
      have h1 : v ≤ inputMetric ((md, inner), bits) := by
        apply le_inputMetric ((md, inner), bits); rw [henc_in]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ hv)
      dsimp only [W']; omega
    have hlogW : Nat.log 2 (md.getD 3 0) + 5 < W' ((md, inner), bits) := by
      have h1 : Nat.log 2 (md.getD 3 0) ≤ inputMetric ((md, inner), bits) :=
        (Nat.log_le_self 2 _).trans (hget3 ((md, inner), bits))
      dsimp only [W']; omega
    obtain ⟨kMeta, hMeta, hkMeta⟩ := padOptMetaStmt_exec (procs := pSol.procs)
      (W := W' ((md, inner), bits)) md (Code.encode (Value := ℕ) (inner, bits))
      hW_gt hlenW hvalsW hlogW
    have hexW : Exec pSol.procs (W' ((md, inner), bits)) pSol.main
        ⟨Env.empty, [], Code.encode (Value := ℕ) (inner, bits), []⟩ st k := exec_mono_W hW_ge hex
    have hexPref := exec_outStream_append hexW ((padOptMeta md).length :: padOptMeta md)
    simp only [List.append_nil] at hexPref
    refine ⟨(padOptMeta md, fSol (inner, bits)),
      { st with outStream := (padOptMeta md).length :: padOptMeta md ++ st.outStream },
      kMeta + k, ?_, ?_, hin, ?_, rfl⟩
    · change Exec pSol.procs (W' ((md, inner), bits)) (.seq padOptMetaStmt pSol.main)
        ⟨Env.empty, [], Code.encode (Value := ℕ) ((md, inner), bits), []⟩ _ (kMeta + k)
      rw [henc_in]; exact .seq hMeta hexPref
    · dsimp only [T']; omega
    · rw [hout]
      change (padOptMeta md).length :: padOptMeta md ++ Code.encode (Value := ℕ) (fSol (inner, bits)) =
        Code.encode (Value := ℕ) (padOptMeta md) ++ Code.encode (Value := ℕ) (fSol (inner, bits))
      rw [code_list_nat, List.cons_append]
  · intro z; dsimp only [T']
    have h1 := hTle (z.1.2, z.2)
    have h2 : factor ≤ max factor 1 := le_max_left _ _
    have h3 : 1 ≤ max factor 1 := le_max_right _ _
    have h4 := Nat.mul_le_mul_right (solBudget (z.1.2, z.2)) h2
    have h5 := Nat.mul_le_mul_right (4 * z.1.1.length + 6 * Nat.log 2 (z.1.1.getD 3 0) + 30) h3
    calc T (z.1.2, z.2) + 4 * z.1.1.length + 6 * Nat.log 2 (z.1.1.getD 3 0) + 30
        = T (z.1.2, z.2) + (4 * z.1.1.length + 6 * Nat.log 2 (z.1.1.getD 3 0) + 30) := by omega
      _ ≤ max factor 1 * solBudget (z.1.2, z.2) +
          max factor 1 * (4 * z.1.1.length + 6 * Nat.log 2 (z.1.1.getD 3 0) + 30) := by omega
      _ = max factor 1 * (solBudget (z.1.2, z.2) + (4 * z.1.1.length + 6 * Nat.log 2 (z.1.1.getD 3 0) + 30)) :=
          (Nat.mul_add _ _ _).symm
      _ = max factor 1 * (solBudget (z.1.2, z.2) + 4 * z.1.1.length + 6 * Nat.log 2 (z.1.1.getD 3 0) + 30) := by
          congr 1; omega

/-! ## 3. Shared log helper (`WordCodeCompat ℤ/ℚ` come from `CodeCompatBase`) -/

private theorem log2_le_of_mul_three {A B : ℕ} (h : A ≤ 3 * B) (hB : 2 ≤ B) :
    Nat.log 2 A + 1 ≤ 3 * (Nat.log 2 B + 1) := by
  have hBlt : B < 2 ^ (Nat.log 2 B + 1) := Nat.lt_pow_succ_log_self (by decide) B
  have hAlt : A < 2 ^ (Nat.log 2 B + 3) := by
    have h1 : 3 * B < 4 * 2 ^ (Nat.log 2 B + 1) := by omega
    have h2 : 4 * 2 ^ (Nat.log 2 B + 1) = 2 ^ (Nat.log 2 B + 3) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_add]; congr 1; omega
    omega
  by_cases hA0 : A = 0
  · rw [hA0]; simp; omega
  · have := (Nat.log_lt_iff_lt_pow (by decide) hA0).mpr hAlt; omega

/-! ## 4. Top-level bridge 1: `spectralCutBridge` -/

theorem spectralCutBridge
    (spec : ℝ → ℝ → IOSpec NativeCutInput (Σ n, Set (Fin n)))
    (hspec : ∀ C c x output,
      (let ⟨n, _, G, w, cV, cE, κ, δ⟩ := x
       G.IsFull → 2 ≤ n → (∀ v, 0 < w v) →
       (∀ v k, cV v = some k → 0 < k) → (∀ e k, cE e = some k → 0 < k) →
       (∀ e, (cE e).isSome ∨ (cV (G.endpoints e).2).isSome) →
       (∀ q, κ = some q → 1 ≤ q ∧ ∀ v, normalizeWeight w v ≤ (q : ℝ) / (1 + (q : ℝ))) →
       0 < δ → δ ≤ 1 →
       ∃ S : Set (Fin n), output = ⟨n, S⟩ ∧
         let π := normalizeWeight w
         let cV' := capVal ∘ cV
         let cE' := capVal ∘ cE
         let κ' : ℝ≥0∞ := κ.elim ⊤ fun q => ENNReal.ofReal (q : ℝ)
         let κEff : ℝ := κ.elim (∑ v, (w v : ℝ)) fun q => (q : ℝ)
         c / κEff ≤ min (mass π S) (mass π Sᶜ) ∧
         expansion G π cV' cE' S ≤
           C * Real.sqrt (spectralExpansion G π cV' cE' κ' *
             capRatio G π cV' cE' * ballEntropy π (shadowGraph G cV' cE')) + C * (δ : ℝ)) →
      (spec C c).valid x output) :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧ ∀ a : ℕ, ∃ K d,
      (tdWordRAM.withChannel [.less, .add, .sub, .mul, .div]).SolvableMonteCarlo
        uniformWordStream (spec C c)
        (fun x =>
          let ⟨n, m, _, w, cV, cE, κ, δ⟩ := x
          let M := max (max (sSup (Set.range w)) (sSup (Set.range fun v => (cV v).getD 0)))
            (max (sSup (Set.range fun e => (cE e).getD 0))
              (max (κ.elim 0 fun q => max q.num.natAbs q.den) δ.den))
          K * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ d)
        (fun x =>
          let ⟨n, m, _, w, cV, cE, κ, δ⟩ := x
          let M := max (max (sSup (Set.range w)) (sSup (Set.range fun v => (cV v).getD 0)))
            (max (sSup (Set.range fun e => (cE e).getD 0))
              (max (κ.elim 0 fun q => max q.num.natAbs q.den) δ.den))
          1 - 1 / ((n + m + M + 2 : ℝ)) ^ a) := by
  classical
  refine ⟨2 * cutExpansionConst, 1 / cutBalanceConst, by norm_num [cutExpansionConst],
    by norm_num [cutBalanceConst], fun a => ?_⟩
  obtain ⟨time, bits, badSol, run, pSol, solBudget, ⟨cert⟩, hle, hfail, hsol, hhalt⟩ := Word.tDirectedSpectralCut a
  let certP := Certificate.prependList cert
  let r : NativeCutInput → ℕ := nativeCutBitsOf bits
  let innerIn : NativeCutInput → List ℕ × List ℕ := fun x => (nativeCutMetaOf x, nativeCutInnerInOf x)
  let fSol : (List ℕ × List ℕ) × List ℕ → List ℕ × BlockConvexFlow.Word.Output := fun z => (z.1.1, run (z.1.2, z.2))
  obtain ⟨Cout, dout, hOutP⟩ := cert_output_poly certP
  obtain ⟨Cpre, dpre, hPreP⟩ := WPreNativeCut_poly bits
  have hMetIn : ∀ x (b : Fin (r x) → Fin 2),
      inputMetric (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val) ≤
        (Cpre + 2 * (80 + 12 * bits.degree) + 4) * (inputMetric x + 2) ^ (dpre + 1) := by
    intro x b
    obtain ⟨st, k, hex, hk, _, hout⟩ := preNativeCutProg_exec bits x
    have hPreOut := hex.outStream_le
    have hPreVal : ∀ v ∈ st.outStream, v < WPreNativeCut bits x := hex.outputBound (by simp)
    rw [hout] at hPreOut hPreVal
    have hEncPre : Code.encode (Value := ℕ) (r x, innerIn x) = [r x] ++ Code.encode (Value := ℕ) (innerIn x) := rfl
    have hInLen : (Code.encode (Value := ℕ) (innerIn x)).length ≤ k := by
      rw [hEncPre, List.length_append, List.length_singleton] at hPreOut
      simp only [List.length_nil, Nat.zero_add] at hPreOut; omega
    have hInVal : ∀ v ∈ Code.encode (Value := ℕ) (innerIn x), v < WPreNativeCut bits x := fun v hv =>
      hPreVal v (by rw [hEncPre]; exact List.mem_append_right _ hv)
    have hRlt : r x < WPreNativeCut bits x := hPreVal (r x) (by rw [hEncPre]; simp)
    have hWle := hPreP x
    have hlog_le : TDMachine.logInputSize x ≤ inputMetric x + 1 := by
      change Nat.log 2 (inputMetric x) + 1 ≤ _; have := Nat.log_le_self 2 (inputMetric x); omega
    have hlen_le := length_le_inputMetric x
    have hk_le : k ≤ 2 * (80 + 12 * bits.degree) * (inputMetric x + 2) := by
      have : (Code.encode (Value := ℕ) x).length +
          (if nativeCutBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1 ≤ 2 * (inputMetric x + 2) := by
        split_ifs <;> omega
      exact hk.trans (by
        calc (80 + 12 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
              (if nativeCutBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1)
            ≤ (80 + 12 * bits.degree) * (2 * (inputMetric x + 2)) := Nat.mul_le_mul_left _ this
          _ = 2 * (80 + 12 * bits.degree) * (inputMetric x + 2) := by ring)
    have hpow1 : (inputMetric x + 2) ^ dpre ≤ (inputMetric x + 2) ^ (dpre + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
    have hlin1 : inputMetric x + 2 ≤ (inputMetric x + 2) ^ (dpre + 1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < inputMetric x + 2 by omega) (show 1 ≤ dpre + 1 by omega)
    have hp0 : 1 ≤ (inputMetric x + 2) ^ (dpre + 1) := Nat.pow_pos (by omega)
    have hW1 : WPreNativeCut bits x ≤ Cpre * (inputMetric x + 2) ^ (dpre + 1) :=
      hWle.trans (Nat.mul_le_mul_left Cpre hpow1)
    have hk1 : k ≤ 2 * (80 + 12 * bits.degree) * (inputMetric x + 2) ^ (dpre + 1) :=
      hk_le.trans (Nat.mul_le_mul_left _ hlin1)
    have hdist : (Cpre + 2 * (80 + 12 * bits.degree) + 4) * (inputMetric x + 2) ^ (dpre + 1) =
        Cpre * (inputMetric x + 2) ^ (dpre + 1) +
        2 * (80 + 12 * bits.degree) * (inputMetric x + 2) ^ (dpre + 1) +
        4 * (inputMetric x + 2) ^ (dpre + 1) := by ring
    refine inputMetric_le_of_bounds _ ?_ ?_
    · change (Code.encode (Value := ℕ) (innerIn x) ++ Code.encode (Value := ℕ) (List.ofFn fun i : Fin (r x) => (b i).val)).length ≤ _
      rw [List.length_append, code_list_nat]; simp only [List.length_cons, List.length_ofFn]; omega
    · intro v hv
      change v ∈ Code.encode (Value := ℕ) (innerIn x) ++ Code.encode (Value := ℕ) (List.ofFn fun i : Fin (r x) => (b i).val) at hv
      rw [List.mem_append, code_list_nat] at hv
      rcases hv with hv | hv
      · exact (hInVal v hv).le.trans (by omega)
      · simp only [List.mem_cons, List.length_ofFn, List.mem_ofFn] at hv
        rcases hv with rfl | ⟨i, rfl⟩
        · omega
        · have := (b i).isLt; omega
  let C1 := Cpre + 2 * (80 + 12 * bits.degree) + 4
  let d1 := dpre + 1
  let BIn : NativeCutInput → ℕ := fun x => C1 * (inputMetric x + 2) ^ d1
  let WPost : NativeCutInput → ℕ := fun x => 2 * (Cout * (BIn x + 2) ^ dout) + 40
  have hPostPoly : ∃ C d : ℕ, ∀ x : NativeCutInput, WPreNativeCut bits x + WPost x + r x ≤ C * (inputMetric x + 2) ^ d := by
    refine ⟨2 * Cpre + 2 * Cout * (C1 + 2) ^ dout + 50, max dpre (d1 * dout), fun x => ?_⟩
    have hpow1 : 1 ≤ (inputMetric x + 2) ^ d1 := Nat.pow_pos (by omega)
    have hB2 : BIn x + 2 ≤ (C1 + 2) * (inputMetric x + 2) ^ d1 := by
      dsimp only [BIn, C1, d1]
      calc C1 * (inputMetric x + 2) ^ d1 + 2
          ≤ C1 * (inputMetric x + 2) ^ d1 + 2 * (inputMetric x + 2) ^ d1 :=
            Nat.add_le_add_left (Nat.le_mul_of_pos_right 2 hpow1) _
        _ = (C1 + 2) * (inputMetric x + 2) ^ d1 := by ring
    have hW1 : Cout * (BIn x + 2) ^ dout ≤ Cout * (C1 + 2) ^ dout * (inputMetric x + 2) ^ (d1 * dout) := by
      calc Cout * (BIn x + 2) ^ dout
          ≤ Cout * ((C1 + 2) * (inputMetric x + 2) ^ d1) ^ dout :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB2 dout)
        _ = Cout * (C1 + 2) ^ dout * (inputMetric x + 2) ^ (d1 * dout) := by rw [mul_pow, ← pow_mul, mul_assoc]
    have hp1 : (inputMetric x + 2) ^ dpre ≤ (inputMetric x + 2) ^ max dpre (d1 * dout) :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hp2 : (inputMetric x + 2) ^ (d1 * dout) ≤ (inputMetric x + 2) ^ max dpre (d1 * dout) :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have hp0 : 1 ≤ (inputMetric x + 2) ^ max dpre (d1 * dout) := Nat.pow_pos (by omega)
    have h1 := (hPreP x).trans (Nat.mul_le_mul_left Cpre hp1)
    have h2 := hW1.trans (Nat.mul_le_mul_left (Cout * (C1 + 2) ^ dout) hp2)
    have hr_le_W : r x ≤ WPreNativeCut bits x := by
      obtain ⟨st, _, hex, _, _, hout⟩ := preNativeCutProg_exec bits x
      have hlt := hex.outputBound (by simp) (r x) (by rw [hout]; change r x ∈ [r x] ++ _; simp)
      omega
    have hR : (2 * Cpre + 2 * Cout * (C1 + 2) ^ dout + 50) * (inputMetric x + 2) ^ max dpre (d1 * dout) =
        2 * (Cpre * (inputMetric x + 2) ^ max dpre (d1 * dout)) +
        2 * (Cout * (C1 + 2) ^ dout * (inputMetric x + 2) ^ max dpre (d1 * dout)) +
        50 * (inputMetric x + 2) ^ max dpre (d1 * dout) := by ring
    dsimp only [WPost]; omega
  let cInv := solBudget (Code.encode (Value := ℕ) DirectedCutData.emptyData.sections, [])
  let solTime : NativeCutInput → ℕ := fun x => time.eval (nativeCutInputOf x) + cInv + 16 * (nativeCutMetaOf x).length + 32
  have hSolTime : ∀ x (b : Fin (r x) → Fin 2),
      (fun z : (List ℕ × List ℕ) × List ℕ => solBudget (z.1.2, z.2) + 4 * z.1.1.length + 7)
        (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val) ≤ solTime x := by
    intro x b
    dsimp only [innerIn, solTime]
    by_cases hval : isValidNativeCut x = true
    · have hr_eq : r x = bits.eval (nativeCutInputOf x) := by unfold r nativeCutBitsOf; rw [if_pos hval]
      let t : BlockConvexFlow.Word.Trial DirectedCutInput bits.eval :=
        ⟨nativeCutInputOf x, fun i => b (i.cast hr_eq.symm)⟩
      have hbits_eq : (List.ofFn fun i : Fin (r x) => (b i).val) = (List.ofFn t.bits).map Fin.val := by
        apply List.ext_getElem (by simp [hr_eq, t]); intro i _ _
        simp only [t, List.getElem_map, List.getElem_ofFn]; rfl
      have h1 := hhalt t; dsimp only [t] at h1; rw [← hbits_eq] at h1
      have h2 : solBudget (nativeCutInnerInOf x, List.ofFn fun i : Fin (r x) => (b i).val) ≤ time.eval (nativeCutInputOf x) := h1
      omega
    · have hr0 : r x = 0 := by unfold r nativeCutBitsOf; rw [if_neg hval]
      have hbl : (List.ofFn fun i : Fin (r x) => (b i).val) = [] := by
        apply List.eq_nil_of_length_eq_zero; simp [hr0]
      have hin0 : nativeCutInnerInOf x = Code.encode (Value := ℕ) DirectedCutData.emptyData.sections := by
        unfold nativeCutInnerInOf nativeCutInputOf; rw [dif_neg hval]
      rw [hin0, hbl]; dsimp only [cInv]; omega
  let dTot := max (max time.degree bits.degree) 1
  let K0 : ℕ := (time.factor + bits.factor + 1) * 18 ^ dTot +
    time.eval (⟨DirectedCutData.emptyData, DirectedCutData.emptyData_valid⟩ : DirectedCutInput) + cInv + 200
  let budget : NativeCutInput → ℕ := fun x =>
    K0 * (x.1 + x.2.1 + 1) * (Nat.log 2 (x.1 + x.2.1 + nativeMCut x + 2) + 1) ^ dTot
  have hbudget : ∀ x : NativeCutInput,
      solTime x + (Code.encode (Value := ℕ) x).length + r x +
        (if r x = 0 then 0 else TDMachine.logInputSize x) + 1 ≤ budget x := by
    intro x
    rcases x with ⟨n, m, G, w, cV, cE, κ, δ⟩
    set x : NativeCutInput := ⟨n, m, G, w, cV, cE, κ, δ⟩
    set M := nativeMCut x
    have hlen_x := code_nativeCutInput_length_le x
    have hmeta_len : (nativeCutMetaOf x).length = 2 := by unfold nativeCutMetaOf; split_ifs <;> rfl
    have hpow_pos : 1 ≤ (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := Nat.pow_pos (by omega)
    have hsz_ge1 : 1 ≤ n + m + 1 := by omega
    have hlen_b : (Code.encode (Value := ℕ) x).length ≤
        20 * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
      have h1 : (Code.encode (Value := ℕ) x).length ≤ 20 * (n + m + 1) := by dsimp only [x] at hlen_x ⊢; omega
      exact h1.trans (Nat.le_mul_of_pos_right _ hpow_pos)
    by_cases hval : isValidNativeCut x = true
    · have hNV : NativeValidCut G w cV cE κ δ := by simpa [isValidNativeCut, x] using hval
      set U := nativeU 1 G w cV cE κ δ
      have hU_le : U ≤ 2 * M + 2 := nativeU_le_M_cut x
      have hdata : (nativeCutInputOf x).1 =
          mkCutData G hNV.2.1 w (scaledCV δ.den cV) (scaledCE δ.den cE) (kappaToNatPair κ) U 1 := by
        unfold nativeCutInputOf; rw [dif_pos hval]
      have hR_le : PublicInput.R (nativeCutInputOf x) ≤ 6 * (n + m + M + 2) := by
        change (nativeCutInputOf x).1.R ≤ _; rw [hdata]; unfold DirectedCutData.R; simp [mkCutData]; omega
      have hlogS_le : BlockConvexFlow.Word.logScale (nativeCutInputOf x) ≤ 18 * (Nat.log 2 (n + m + M + 2) + 1) := by
        unfold BlockConvexFlow.Word.logScale
        have hlt : n + m + M + 2 < 2 ^ (Nat.log 2 (n + m + M + 2) + 1) := Nat.lt_pow_succ_log_self (by decide) _
        have hRpow : PublicInput.R (nativeCutInputOf x) ≤ 2 ^ (Nat.log 2 (n + m + M + 2) + 4) := by
          calc PublicInput.R (nativeCutInputOf x) ≤ 6 * (n + m + M + 2) := hR_le
            _ ≤ 8 * 2 ^ (Nat.log 2 (n + m + M + 2) + 1) := by omega
            _ = 2 ^ (Nat.log 2 (n + m + M + 2) + 4) := by
                rw [show (8 : ℕ) = 2 ^ 3 by decide, ← Nat.pow_add]; congr 1; omega
        have hcl := (Nat.clog_le_iff_le_pow (by decide)).mpr hRpow
        omega
      have hsz_eq : PublicInput.size (nativeCutInputOf x) = n + m + 1 := by
        change (nativeCutInputOf x).1.n + (nativeCutInputOf x).1.m + 1 = _; rw [hdata]; rfl
      have heval_le : ∀ (B : Budget), B.degree ≤ dTot →
          B.eval (nativeCutInputOf x) ≤ B.factor * 18 ^ dTot * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
        intro B hBd
        unfold Budget.eval; rw [hsz_eq]
        have hpowB : (BlockConvexFlow.Word.logScale (nativeCutInputOf x)) ^ B.degree ≤
            18 ^ dTot * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
          calc _ ≤ (18 * (Nat.log 2 (n + m + M + 2) + 1)) ^ B.degree := Nat.pow_le_pow_left hlogS_le _
            _ ≤ (18 * (Nat.log 2 (n + m + M + 2) + 1)) ^ dTot := Nat.pow_le_pow_right (by omega) hBd
            _ = 18 ^ dTot * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := Nat.mul_pow _ _ _
        calc B.factor * (n + m + 1) * (BlockConvexFlow.Word.logScale (nativeCutInputOf x)) ^ B.degree
            ≤ B.factor * (n + m + 1) * (18 ^ dTot * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot) :=
              Nat.mul_le_mul_left _ hpowB
          _ = B.factor * 18 ^ dTot * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by ring
      have htime_b := heval_le time (le_trans (le_max_left _ _) (le_max_left _ _))
      have hbits_b := heval_le bits (le_trans (le_max_right _ _) (le_max_left _ _))
      have hr_le : r x ≤ bits.eval (nativeCutInputOf x) := by unfold r nativeCutBitsOf; rw [if_pos hval]
      have hmet_x : inputMetric x ≤ 8 * (n + m + M + 2) ^ 2 := by
        have h1 := validNativeCut_inputMetric_le x hval
        have h3 : 3 ≤ n + m + M + 2 := by have := hNV.2.2.1; omega
        have h2 : 20 * (n + m + M + 2) ≤ 8 * (n + m + M + 2) ^ 2 := by
          calc 20 * (n + m + M + 2) ≤ 8 * (n + m + M + 2) * (n + m + M + 2) := Nat.mul_le_mul_right _ (by omega)
            _ = 8 * (n + m + M + 2) ^ 2 := by ring
        exact h1.trans h2
      have hlogIn_le := logInputSize_le_of_sq x (n + m + M + 2) (by omega) hmet_x
      have hlogIn_pow : (if r x = 0 then 0 else TDMachine.logInputSize x) ≤
          6 * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
        have hlin : Nat.log 2 (n + m + M + 2) + 1 ≤ (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
          simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < Nat.log 2 (n + m + M + 2) + 1 by omega)
            (show 1 ≤ dTot by omega)
        have h1 : 6 * (Nat.log 2 (n + m + M + 2) + 1) ≤ 6 * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
          calc 6 * (Nat.log 2 (n + m + M + 2) + 1)
              ≤ 6 * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := Nat.mul_le_mul_left 6 hlin
            _ ≤ 6 * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
                rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 6 (Nat.le_mul_of_pos_left _ hsz_ge1)
        split_ifs <;> omega
      have hconst_b : cInv + 16 * (nativeCutMetaOf x).length + 33 ≤
          (cInv + 150) * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
        have h1 : cInv + 16 * (nativeCutMetaOf x).length + 33 ≤ cInv + 150 := by omega
        rw [Nat.mul_assoc]; exact h1.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hsz_ge1 hpow_pos))
      have hK_split : budget x =
          time.factor * 18 ^ dTot * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot +
          bits.factor * 18 ^ dTot * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot +
          (18 ^ dTot + time.eval (⟨DirectedCutData.emptyData, DirectedCutData.emptyData_valid⟩ : DirectedCutInput)) *
            (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot +
          20 * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot +
          6 * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot +
          (cInv + 150) * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot +
          24 * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
        dsimp only [budget, K0, x, M]; ring
      dsimp only [solTime]; omega
    · have hr0 : r x = 0 := by unfold r nativeCutBitsOf; rw [if_neg hval]
      have hxi0 : nativeCutInputOf x = ⟨DirectedCutData.emptyData, DirectedCutData.emptyData_valid⟩ := by
        apply Subtype.ext; unfold nativeCutInputOf; rw [dif_neg hval]
      dsimp only [solTime]; rw [hr0, hxi0]; simp only [↓reduceIte, Nat.add_zero]
      have hconst_b : time.eval (⟨DirectedCutData.emptyData, DirectedCutData.emptyData_valid⟩ : DirectedCutInput) +
          cInv + 16 * (nativeCutMetaOf x).length + 33 ≤
          (time.eval (⟨DirectedCutData.emptyData, DirectedCutData.emptyData_valid⟩ : DirectedCutInput) + cInv + 150) *
            (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
        have h1 : time.eval (⟨DirectedCutData.emptyData, DirectedCutData.emptyData_valid⟩ : DirectedCutInput) +
            cInv + 16 * (nativeCutMetaOf x).length + 33 ≤
            time.eval (⟨DirectedCutData.emptyData, DirectedCutData.emptyData_valid⟩ : DirectedCutInput) + cInv + 150 := by omega
        rw [Nat.mul_assoc]; exact h1.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hsz_ge1 hpow_pos))
      have hK_split : budget x =
          (time.factor + bits.factor + 1) * 18 ^ dTot * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot +
          20 * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot +
          (time.eval (⟨DirectedCutData.emptyData, DirectedCutData.emptyData_valid⟩ : DirectedCutInput) + cInv + 150) *
            (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot +
          30 * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
        dsimp only [budget, K0, x, M]; ring
      omega
  let badPub : ∀ x : NativeCutInput, (Fin (r x) → Fin 2) → Prop := fun x b =>
    if hval : isValidNativeCut x = true then
      have hr_eq : r x = bits.eval (nativeCutInputOf x) := by unfold r nativeCutBitsOf; rw [if_pos hval]
      badSol ⟨nativeCutInputOf x, fun i => b (i.cast hr_eq.symm)⟩
    else False
  obtain ⟨Cmc, hMC⟩ := solvableMonteCarlo_of_certificate
    (pre := preNativeCutProg bits) (post := postCutProg)
    (preNativeCutProg_wf bits) postCutProg_wf
    r innerIn fSol postCutOut
    (WPreNativeCut bits)
    (fun x => (80 + 12 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
      (if r x = 0 then 0 else TDMachine.logInputSize x) + 1))
    (80 + 12 * bits.degree)
    (fun x => le_trans (by omega : 1 ≤ 200) (le_trans (by omega) (le_max_right _ _)))
    (fun _ => le_rfl)
    (fun x => preNativeCutProg_exec bits x)
    certP
    WPost 25
    (fun _ => by dsimp only [WPost]; omega)
    (fun x b => by
      have hmet := hMetIn x b
      have hout := hOutP (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val)
      have hWlt : 2 * inputMetric (fSol (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val)) + 20 < WPost x := by
        have h1 : inputMetric (fSol (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val)) ≤
            Cout * (BIn x + 2) ^ dout :=
          hout.trans (Nat.mul_le_mul_left Cout (Nat.pow_le_pow_left (Nat.add_le_add_right hmet 2) dout))
        dsimp only [WPost]; omega
      by_cases hval : isValidNativeCut x = true
      · have hm : nativeCutMetaOf x = [1, x.1] := by unfold nativeCutMetaOf; rw [if_pos hval]
        simpa only [fSol, innerIn, hm] using
          postCutProg_exec (W := WPost x) (v := 1) (n := x.1) (Or.inr rfl)
            (run (nativeCutInnerInOf x, List.ofFn fun i : Fin (r x) => (b i).val))
            (by simpa only [fSol, innerIn, hm] using hWlt)
      · have hm : nativeCutMetaOf x = [0, 0] := by unfold nativeCutMetaOf; rw [if_neg hval]
        simpa only [fSol, innerIn, hm] using
          postCutProg_exec (W := WPost x) (v := 0) (n := 0) (Or.inl rfl)
            (run (nativeCutInnerInOf x, List.ofFn fun i : Fin (r x) => (b i).val))
            (by simpa only [fSol, innerIn, hm] using hWlt))
    hPostPoly solTime hSolTime budget hbudget
    (spec (2 * cutExpansionConst) (1 / cutBalanceConst))
    (fun x => 1 / ((x.1 + x.2.1 + nativeMCut x + 2 : ℚ)) ^ a)
    badPub
    (by
      rintro ⟨n, m, G, w, cV, cE, κ, δ⟩ b hnb
      apply hspec
      intro hFull hn2 hw hcV hcE harc hκ hδ0 hδ1
      have hNV : NativeValidCut G w cV cE κ δ :=
        ⟨hFull.1, hFull.2, hn2, hw, hcV, hcE, harc, hκ, hδ0, hδ1⟩
      let x : NativeCutInput := ⟨n, m, G, w, cV, cE, κ, δ⟩
      have hval : isValidNativeCut x = true := by simpa [isValidNativeCut, x] using hNV
      have hr_eq : r x = bits.eval (nativeCutInputOf x) := by unfold r nativeCutBitsOf; rw [if_pos hval]
      let t : BlockConvexFlow.Word.Trial DirectedCutInput bits.eval :=
        ⟨nativeCutInputOf x, fun i => b (i.cast hr_eq.symm)⟩
      have hnb' : ¬ badSol t := by simpa [badPub, hval, t, x] using hnb
      have hbits_eq : (List.ofFn fun i : Fin (r x) => (b i).val) = (List.ofFn t.bits).map Fin.val := by
        apply List.ext_getElem (by simp [hr_eq, t]); intro i _ _; simp [t]
      obtain ⟨_, hacc⟩ := hsol t hnb'
      dsimp only [t] at hacc; rw [← hbits_eq] at hacc
      set y := run (nativeCutInnerInOf x, List.ofFn fun i : Fin (r x) => (b i).val)
      change (nativeCutInputOf x).accepts y at hacc
      set U := nativeU 1 G w cV cE κ δ
      set S := δ.den
      have hS_pos : 0 < S := δ.den_pos
      have hvp := nativeValidCut_to_validCutProp (eden := 1) G w cV cE κ δ hNV
      have hU_pos : 0 < U := by dsimp only [U, nativeU]; omega
      have hα_pos : (0 : ℝ) < (S : ℝ) / (U : ℝ) := by positivity
      have hdata : (nativeCutInputOf x).1 =
          mkCutData G hNV.2.1 w (scaledCV S cV) (scaledCE S cE) (kappaToNatPair κ) U 1 := by
        unfold nativeCutInputOf; rw [dif_pos hval]
      have hxi : nativeCutInputOf x =
          ⟨mkCutData G hNV.2.1 w (scaledCV S cV) (scaledCE S cE) (kappaToNatPair κ) U 1,
            mkCutData_valid _ _ _ _ _ _ _ hvp⟩ := Subtype.ext hdata
      rw [hxi] at hacc
      obtain ⟨hflen, hbal, hexp⟩ := hacc
      dsimp only at hflen hbal hexp
      have hm : nativeCutMetaOf x = [1, n] := by unfold nativeCutMetaOf; rw [if_pos hval]
      have hout : postCutOut (fSol (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val)) =
          ⟨n, (Output.cutSet (n := n) y : Set (Fin n))⟩ := by
        change postCutOut (nativeCutMetaOf x, y) = _
        have hfl_n : y.2.2.1.length = n := hflen
        rw [hm]; unfold postCutOut Output.cutSet
        rcases hy : y with ⟨_, _, flows, _⟩
        rw [hy] at hfl_n
        simp only [hfl_n, ↓reduceIte]
        ext1; · rfl
        simp only [heq_eq_eq]; ext v; simp [Finset.mem_filter]
      have hκ_pos : ∀ q, κ = some q → 0 < q := fun q hq => lt_of_lt_of_le zero_lt_one (hκ q hq).1
      -- Cast `hbal` and `hexp` through `mkCutData` → `Proof`'s `*'` → `Defs` scaled by `S / U`
      have hbal' : 1 / (cutBalanceConst * effKappa' w (kappaToNatPair κ)) ≤
          min (measure' (decodeMeasure' w) ((Output.cutSet (n := n) y : Finset (Fin n)) : Set (Fin n)))
              (measure' (decodeMeasure' w) ((Output.cutSet (n := n) y : Finset (Fin n)) : Set (Fin n))ᶜ) := by
        rw [mkCutData_measure_coe G w (scaledCV S cV) (scaledCE S cE) (kappaToNatPair κ) U 1 hvp (Output.cutSet y),
            mkCutData_measure_compl_coe G w (scaledCV S cV) (scaledCE S cE) (kappaToNatPair κ) U 1 hvp (Output.cutSet y),
            ← mkCutData_effKappa_eq G w (scaledCV S cV) (scaledCE S cE) (kappaToNatPair κ) U 1 hvp]
        exact hbal
      have hexp' : expansion' G (decodeMeasure' w) (decodeCap' U (scaledCV S cV)) (decodeCap' U (scaledCE S cE))
            ((Output.cutSet (n := n) y : Finset (Fin n)) : Set (Fin n)) ≤
          cutExpansionConst * Real.sqrt
            (targetGamma' G (decodeMeasure' w) (decodeCap' U (scaledCV S cV)) (decodeCap' U (scaledCE S cE))
              ((kappaToNatPair κ).map fun p => (p.1 : ℝ) / p.2) *
             capRatioMax' G (decodeMeasure' w) (decodeCap' U (scaledCV S cV)) (decodeCap' U (scaledCE S cE)) *
             ballEntropyProfile' (decodeMeasure' w)
               (shadowGraph' G (decodeCap' U (scaledCV S cV)) (decodeCap' U (scaledCE S cE)))) +
          cutExpansionConst * (((1 : ℕ) : ℝ) / (U : ℝ)) := by
        have h1 := expansion'_coe G w (scaledCV S cV) (scaledCE S cE) (kappaToNatPair κ) U 1 hvp (Output.cutSet y)
        have h2 := targetGamma'_eq G w (scaledCV S cV) (scaledCE S cE) (kappaToNatPair κ) U 1 hvp
        have h3 := capRatioMax'_eq G w (scaledCV S cV) (scaledCE S cE) (kappaToNatPair κ) U 1 hvp
        have h4 : ballEntropyProfile' (decodeMeasure' w)
            (shadowGraph' G (decodeCap' U (scaledCV S cV)) (decodeCap' U (scaledCE S cE))) =
            Math.ballEntropyProfile
              ((mkCutData G hNV.2.1 w (scaledCV S cV) (scaledCE S cE) (kappaToNatPair κ) U 1).toMeasure
                (mkCutData_valid _ _ _ _ _ _ _ hvp))
              (Math.shadowGraph
                (mkCutData G hNV.2.1 w (scaledCV S cV) (scaledCE S cE) (kappaToNatPair κ) U 1).toDigraph
                ((mkCutData G hNV.2.1 w (scaledCV S cV) (scaledCE S cE) (kappaToNatPair κ) U 1).toCapacities
                  (mkCutData_valid _ _ _ _ _ _ _ hvp))) := by
          rw [shadowGraph'_eq G w (scaledCV S cV) (scaledCE S cE) (kappaToNatPair κ) U 1 hvp,
              ← mkCutData_measure_eq G w (scaledCV S cV) (scaledCE S cE) (kappaToNatPair κ) U 1 hvp]
          exact ballEntropyProfile'_eq _ _
        rw [h1, h2, h3, h4]
        exact hexp
      refine ⟨(Output.cutSet (n := n) y : Set (Fin n)), hout, ?_, ?_⟩
      · rw [effKappa'_kappaToNatPair w κ hκ_pos] at hbal'
        have hdiv : (1 / cutBalanceConst) / (κ.elim (∑ v, (w v : ℝ)) fun q => (q : ℝ)) =
            1 / (cutBalanceConst * (κ.elim (∑ v, (w v : ℝ)) fun q => (q : ℝ))) := by ring
        rw [hdiv]; exact hbal'
      · have hdm : decodeMeasure' w = normalizeWeight w := rfl
        have hπ_pos : ∀ v, 0 < normalizeWeight w v := fun v => by
          unfold normalizeWeight
          exact div_pos (Nat.cast_pos.mpr (hNV.2.2.2.1 v))
            (Finset.sum_pos (fun u _ => Nat.cast_pos.mpr (hNV.2.2.2.1 u)) ⟨v, Finset.mem_univ v⟩)
        rw [← expansion_scaled_eq_expansion' G w hU_pos hS_pos,
            ← spectralExpansion_scaled_eq_targetGamma' G w hU_pos hS_pos cV cE κ hκ_pos,
            ← capRatio_scaled_eq_capRatioMax' G w hU_pos hS_pos,
            ← shadowGraph_scaled_eq_shadowGraph' G hU_pos hS_pos, hdm] at hexp'
        rw [expansion_scale G _ hα_pos, spectralExpansion_scale G _ hα_pos,
            capRatio_scale G _ hα_pos, shadowGraph_scale G hα_pos] at hexp'
        set α := (S : ℝ) / (U : ℝ)
        set X := spectralExpansion G (normalizeWeight w) (capVal ∘ cV) (capVal ∘ cE)
            (κ.elim ⊤ fun q => ENNReal.ofReal (q : ℝ)) *
          capRatio G (normalizeWeight w) (capVal ∘ cV) (capVal ∘ cE) *
          ballEntropy (normalizeWeight w) (shadowGraph G (capVal ∘ cV) (capVal ∘ cE))
        have hbe : ballEntropyProfile' (normalizeWeight w) (shadowGraph G (capVal ∘ cV) (capVal ∘ cE)) ≤
            2 * ballEntropy (normalizeWeight w) (shadowGraph G (capVal ∘ cV) (capVal ∘ cE)) :=
          ballEntropyProfile'_le_two_mul hπ_pos _
        have hspec_nn : 0 ≤ spectralExpansion G (normalizeWeight w) (capVal ∘ cV) (capVal ∘ cE)
            (κ.elim ⊤ fun q => ENNReal.ofReal (q : ℝ)) :=
          spectralExpansion_nonneg G (normalizeWeight w) cV cE harc _
        have hprod_nn : 0 ≤ α * spectralExpansion G (normalizeWeight w) (capVal ∘ cV) (capVal ∘ cE)
              (κ.elim ⊤ fun q => ENNReal.ofReal (q : ℝ)) *
              (α * capRatio G (normalizeWeight w) (capVal ∘ cV) (capVal ∘ cE)) :=
          mul_nonneg (mul_nonneg hα_pos.le hspec_nn)
            (mul_nonneg hα_pos.le (capRatio_nonneg _ hπ_pos _ _))
        have hX_nn : 0 ≤ X := mul_nonneg
          (mul_nonneg hspec_nn (capRatio_nonneg _ hπ_pos _ _))
          (ballEntropy_nonneg hπ_pos _)
        have hsqrt_le : Real.sqrt (α * spectralExpansion G (normalizeWeight w) (capVal ∘ cV) (capVal ∘ cE)
            (κ.elim ⊤ fun q => ENNReal.ofReal (q : ℝ)) *
            (α * capRatio G (normalizeWeight w) (capVal ∘ cV) (capVal ∘ cE)) *
            ballEntropyProfile' (normalizeWeight w) (shadowGraph G (capVal ∘ cV) (capVal ∘ cE))) ≤
            2 * (α * Real.sqrt X) := by
          have h1 : α * spectralExpansion G (normalizeWeight w) (capVal ∘ cV) (capVal ∘ cE)
              (κ.elim ⊤ fun q => ENNReal.ofReal (q : ℝ)) *
              (α * capRatio G (normalizeWeight w) (capVal ∘ cV) (capVal ∘ cE)) *
              ballEntropyProfile' (normalizeWeight w) (shadowGraph G (capVal ∘ cV) (capVal ∘ cE)) ≤
              (2 * α) ^ 2 * X := by
            have h2 := mul_le_mul_of_nonneg_left hbe hprod_nn
            have h3 : α * spectralExpansion G (normalizeWeight w) (capVal ∘ cV) (capVal ∘ cE)
                (κ.elim ⊤ fun q => ENNReal.ofReal (q : ℝ)) *
                (α * capRatio G (normalizeWeight w) (capVal ∘ cV) (capVal ∘ cE)) *
                (2 * ballEntropy (normalizeWeight w) (shadowGraph G (capVal ∘ cV) (capVal ∘ cE))) =
                2 * α ^ 2 * X := by dsimp only [X]; ring
            nlinarith [sq_nonneg α]
          calc Real.sqrt _ ≤ Real.sqrt ((2 * α) ^ 2 * X) := Real.sqrt_le_sqrt h1
            _ = Real.sqrt ((2 * α) ^ 2) * Real.sqrt X := Real.sqrt_mul (sq_nonneg _) _
            _ = 2 * (α * Real.sqrt X) := by rw [Real.sqrt_sq (by positivity)]; ring
        have hC0 : (0 : ℝ) ≤ cutExpansionConst := by norm_num [cutExpansionConst]
        have hexp2 : α * expansion G (normalizeWeight w) (capVal ∘ cV) (capVal ∘ cE)
            ((Output.cutSet (n := n) y : Finset (Fin n)) : Set (Fin n)) ≤
            2 * cutExpansionConst * (α * Real.sqrt X) +
              2 * cutExpansionConst * (((1 : ℕ) : ℝ) / (U : ℝ)) := by
          have hmul := mul_le_mul_of_nonneg_left hsqrt_le hC0
          have h1U : (0 : ℝ) ≤ ((1 : ℕ) : ℝ) / (U : ℝ) := by positivity
          nlinarith
        have h1S : (1 : ℝ) / (S : ℝ) ≤ (δ : ℝ) := one_div_den_le_rat hδ0
        have hdiv := (le_div_iff₀' hα_pos).mpr hexp2
        have hrhs : (2 * cutExpansionConst * (α * Real.sqrt X) +
            2 * cutExpansionConst * (((1 : ℕ) : ℝ) / (U : ℝ))) / α =
            2 * cutExpansionConst * Real.sqrt X + 2 * cutExpansionConst * ((1 : ℝ) / (S : ℝ)) := by
          have hS0 : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hS_pos)
          have hU0 : (U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hU_pos)
          dsimp only [α]; push_cast; field_simp
        rw [hrhs] at hdiv
        exact hdiv.trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left h1S (by linarith : (0 : ℝ) ≤ 2 * cutExpansionConst))))
    (fun x => by
      by_cases hval : isValidNativeCut x = true
      · have hr_eq : r x = bits.eval (nativeCutInputOf x) := by unfold r nativeCutBitsOf; rw [if_pos hval]
        have hcard : (Finset.univ.filter (fun b : Fin (r x) → Fin 2 => badPub x b)).card =
            (Finset.univ.filter (fun b : Fin (bits.eval (nativeCutInputOf x)) → Fin 2 => badSol ⟨nativeCutInputOf x, b⟩)).card := by
          refine Finset.card_bij (fun b _ => fun i => b (i.cast hr_eq.symm)) ?_ ?_ ?_
          · intro b hb; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simpa [badPub, hval] using (Finset.mem_filter.mp hb).2
          · intro b1 _ b2 _ heq; funext j; simpa using congrFun heq (j.cast hr_eq)
          · intro b hb; refine ⟨fun j => b (j.cast hr_eq), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, funext fun i => by simp⟩
            simpa [badPub, hval] using (Finset.mem_filter.mp hb).2
        have hfp : ((Finset.univ.filter (fun b : Fin (r x) → Fin 2 => badPub x b)).card : ℚ) / 2 ^ r x =
            BlockConvexFlow.Word.failureProbability badSol (nativeCutInputOf x) := by
          rw [hcard, hr_eq]; rfl
        rw [hfp]
        refine (hfail (nativeCutInputOf x)).trans ?_
        rcases x with ⟨n, m, G, w, cV, cE, κ, δ⟩
        set x : NativeCutInput := ⟨n, m, G, w, cV, cE, κ, δ⟩
        have hgeM : nativeMCut x ≤ nativeU 1 G w cV cE κ δ := nativeU_ge_M_cut x
        have hNV : NativeValidCut G w cV cE κ δ := by simpa [isValidNativeCut, x] using hval
        have hdata : (nativeCutInputOf x).1 =
            mkCutData G hNV.2.1 w (scaledCV δ.den cV) (scaledCE δ.den cE) (kappaToNatPair κ)
              (nativeU 1 G w cV cE κ δ) 1 := by
          unfold nativeCutInputOf; rw [dif_pos hval]
        have hR_ge : (n + m + nativeMCut x + 2 : ℚ) ≤ (PublicInput.R (nativeCutInputOf x) : ℚ) := by
          change _ ≤ ((nativeCutInputOf x).1.R : ℚ)
          rw [hdata]; unfold DirectedCutData.R; simp [mkCutData]
          exact_mod_cast (by omega : n + m + nativeMCut x + 2 ≤ 2 * (2 + n + m + nativeU 1 G w cV cE κ δ))
        have hpos : (0 : ℚ) < ((n + m + nativeMCut x + 2 : ℚ)) ^ a := by positivity
        exact one_div_le_one_div_of_le hpos (pow_le_pow_left₀ (by positivity) hR_ge a)
      · have hemp : Finset.univ.filter (fun b : Fin (r x) → Fin 2 => badPub x b) = ∅ := by
          ext b; simp [badPub, hval]
        rw [hemp]; simp; positivity)
  refine ⟨Cmc * K0, dTot, ?_⟩
  have htime_eq : (fun x : NativeCutInput => Cmc * budget x) =
      (fun x : NativeCutInput =>
        let ⟨n, m, _, w, cV, cE, κ, δ⟩ := x
        let M := max (max (sSup (Set.range w)) (sSup (Set.range fun v => (cV v).getD 0)))
          (max (sSup (Set.range fun e => (cE e).getD 0))
            (max (κ.elim 0 fun q => max q.num.natAbs q.den) δ.den))
        Cmc * K0 * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot) := by
    funext ⟨n, m, G, w, cV, cE, κ, δ⟩; dsimp only [budget, nativeMCut]; ring
  have hprob_eq : (fun x : NativeCutInput => 1 - ((1 / ((x.1 + x.2.1 + nativeMCut x + 2 : ℚ)) ^ a : ℚ) : ℝ)) =
      (fun x : NativeCutInput =>
        let ⟨n, m, _, w, cV, cE, κ, δ⟩ := x
        let M := max (max (sSup (Set.range w)) (sSup (Set.range fun v => (cV v).getD 0)))
          (max (sSup (Set.range fun e => (cE e).getD 0))
            (max (κ.elim 0 fun q => max q.num.natAbs q.den) δ.den))
        1 - 1 / ((n + m + M + 2 : ℝ)) ^ a) := by
    funext ⟨n, m, G, w, cV, cE, κ, δ⟩; dsimp only [nativeMCut]; push_cast; rfl
  rw [← htime_eq, ← hprob_eq]
  exact hMC

/-! ## 5. Top-level bridge 2: `optimizeBridge` -/

set_option maxHeartbeats 800000 in
theorem optimizeBridge
    (spec : ℝ → IOSpec NativeOptInput (Σ n k, ℚ × (Fin n → Fin k → ℚ)))
    (hspec : ∀ C x output,
      (let (⟨n, _, G, w, cV, cE, κ, δ⟩, ε) := x
       G.IsFull → 2 ≤ n → (∀ v, 0 < w v) →
       (∀ v k, cV v = some k → 0 < k) → (∀ e k, cE e = some k → 0 < k) →
       (∀ e, (cE e).isSome ∨ (cV (G.endpoints e).2).isSome) →
       (∀ q, κ = some q → 1 ≤ q ∧ ∀ v, normalizeWeight w v ≤ (q : ℝ) / (1 + (q : ℝ))) →
       0 < δ → δ ≤ 1 → 0 < ε → ε ≤ 1 →
       ∃ (k : ℕ) (γ : ℚ) (fTilde : Fin n → Fin k → ℚ),
         output = ⟨n, k, γ, fTilde⟩ ∧ 1 ≤ k ∧
         let π := normalizeWeight w
         let cV' := capVal ∘ cV
         let cE' := capVal ∘ cE
         let κ' : ℝ≥0∞ := κ.elim ⊤ fun q => ENNReal.ofReal (q : ℝ)
         let κEff : ℝ := κ.elim (∑ v, (w v : ℝ)) fun q => (q : ℝ)
         let fR : Fin n → Fin k → ℝ := fun v j => (fTilde v j : ℝ)
         let f := normalizeEmbed π fR
         IsCentred π fR ∧ 0 < normSq π fR ∧
         IsBalanced π (ENNReal.ofReal (C * κEff / (ε : ℝ))) f ∧
         embedCost G cV' cE' f ≤ (γ : ℝ) ∧
         (γ : ℝ) ≤ (1 + (ε : ℝ)) * spectralExpansion G π cV' cE' κ' + (δ : ℝ)) →
      (spec C).valid x output) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℕ, ∃ K d,
      (tdWordRAM.withChannel [.less, .add, .sub, .mul, .div]).SolvableMonteCarlo
        uniformWordStream (spec C)
        (fun (x, ε) =>
          let M := max (max (max (sSup (Set.range x.2.2.2.1)) (sSup (Set.range fun v => (x.2.2.2.2.1 v).getD 0)))
            (max (sSup (Set.range fun e => (x.2.2.2.2.2.1 e).getD 0))
              (max (x.2.2.2.2.2.2.1.elim 0 fun q => max q.num.natAbs q.den) x.2.2.2.2.2.2.2.den))) ε.den
          K * (x.1 + x.2.1 + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 * (Nat.log 2 (x.1 + x.2.1 + M + 2) + 1) ^ d)
        (fun (x, ε) =>
          let M := max (max (max (sSup (Set.range x.2.2.2.1)) (sSup (Set.range fun v => (x.2.2.2.2.1 v).getD 0)))
            (max (sSup (Set.range fun e => (x.2.2.2.2.2.1 e).getD 0))
              (max (x.2.2.2.2.2.2.1.elim 0 fun q => max q.num.natAbs q.den) x.2.2.2.2.2.2.2.den))) ε.den
          1 - 1 / ((x.1 + x.2.1 + M + 2 : ℝ)) ^ a) := by
  classical
  refine ⟨512, by norm_num, fun a => ?_⟩
  obtain ⟨time, bits, badSol, run, pSol, solBudget, ⟨cert⟩, hle, hfail, hsol, hhalt⟩ := Word.tSpectralSolve a
  obtain ⟨Cw, dw, certPad⟩ := Certificate.padOutput cert
  let certP := Certificate.prependOptMeta certPad
  let r : NativeOptInput → ℕ := nativeOptBitsOf bits
  let innerIn : NativeOptInput → List ℕ × List ℕ := fun x => (nativeOptMetaOf x, nativeOptInnerInOf x)
  let fSol : (List ℕ × List ℕ) × List ℕ → List ℕ × PaddedInnerOut :=
    fun z => (padOptMeta z.1.1, PaddedInnerOut.mk (run (z.1.2, z.2)))
  obtain ⟨Cout, dout, hOutP⟩ := cert_output_poly certP
  obtain ⟨Cpre, dpre, hPreP⟩ := WPreNativeOpt_poly bits
  have hMetIn : ∀ x (b : Fin (r x) → Fin 2),
      inputMetric (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val) ≤
        (Cpre + 2 * (80 + 12 * bits.degree) + 4) * (inputMetric x + 2) ^ (dpre + 1) := by
    intro x b
    obtain ⟨st, k, hex, hk, _, hout⟩ := preNativeOptProg_exec bits x
    have hPreOut := hex.outStream_le
    have hPreVal : ∀ v ∈ st.outStream, v < WPreNativeOpt bits x := hex.outputBound (by simp)
    rw [hout] at hPreOut hPreVal
    have hEncPre : Code.encode (Value := ℕ) (r x, innerIn x) = [r x] ++ Code.encode (Value := ℕ) (innerIn x) := rfl
    have hInLen : (Code.encode (Value := ℕ) (innerIn x)).length ≤ k := by
      rw [hEncPre, List.length_append, List.length_singleton] at hPreOut
      simp only [List.length_nil, Nat.zero_add] at hPreOut; omega
    have hInVal : ∀ v ∈ Code.encode (Value := ℕ) (innerIn x), v < WPreNativeOpt bits x := fun v hv =>
      hPreVal v (by rw [hEncPre]; exact List.mem_append_right _ hv)
    have hRlt : r x < WPreNativeOpt bits x := hPreVal (r x) (by rw [hEncPre]; simp)
    have hWle := hPreP x
    have hlog_le : TDMachine.logInputSize x ≤ inputMetric x + 1 := by
      change Nat.log 2 (inputMetric x) + 1 ≤ _; have := Nat.log_le_self 2 (inputMetric x); omega
    have hlen_le := length_le_inputMetric x
    have hk_le : k ≤ 2 * (80 + 12 * bits.degree) * (inputMetric x + 2) := by
      have : (Code.encode (Value := ℕ) x).length +
          (if nativeOptBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1 ≤ 2 * (inputMetric x + 2) := by
        split_ifs <;> omega
      exact hk.trans (by
        calc (80 + 12 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
              (if nativeOptBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1)
            ≤ (80 + 12 * bits.degree) * (2 * (inputMetric x + 2)) := Nat.mul_le_mul_left _ this
          _ = 2 * (80 + 12 * bits.degree) * (inputMetric x + 2) := by ring)
    have hpow1 : (inputMetric x + 2) ^ dpre ≤ (inputMetric x + 2) ^ (dpre + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
    have hlin1 : inputMetric x + 2 ≤ (inputMetric x + 2) ^ (dpre + 1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < inputMetric x + 2 by omega) (show 1 ≤ dpre + 1 by omega)
    have hp0 : 1 ≤ (inputMetric x + 2) ^ (dpre + 1) := Nat.pow_pos (by omega)
    have hW1 : WPreNativeOpt bits x ≤ Cpre * (inputMetric x + 2) ^ (dpre + 1) :=
      hWle.trans (Nat.mul_le_mul_left Cpre hpow1)
    have hk1 : k ≤ 2 * (80 + 12 * bits.degree) * (inputMetric x + 2) ^ (dpre + 1) :=
      hk_le.trans (Nat.mul_le_mul_left _ hlin1)
    have hdist : (Cpre + 2 * (80 + 12 * bits.degree) + 4) * (inputMetric x + 2) ^ (dpre + 1) =
        Cpre * (inputMetric x + 2) ^ (dpre + 1) +
        2 * (80 + 12 * bits.degree) * (inputMetric x + 2) ^ (dpre + 1) +
        4 * (inputMetric x + 2) ^ (dpre + 1) := by ring
    refine inputMetric_le_of_bounds _ ?_ ?_
    · change (Code.encode (Value := ℕ) (innerIn x) ++ Code.encode (Value := ℕ) (List.ofFn fun i : Fin (r x) => (b i).val)).length ≤ _
      rw [List.length_append, code_list_nat]; simp only [List.length_cons, List.length_ofFn]; omega
    · intro v hv
      change v ∈ Code.encode (Value := ℕ) (innerIn x) ++ Code.encode (Value := ℕ) (List.ofFn fun i : Fin (r x) => (b i).val) at hv
      rw [List.mem_append, code_list_nat] at hv
      rcases hv with hv | hv
      · exact (hInVal v hv).le.trans (by omega)
      · simp only [List.mem_cons, List.length_ofFn, List.mem_ofFn] at hv
        rcases hv with rfl | ⟨i, rfl⟩
        · omega
        · have := (b i).isLt; omega
  let C1 := Cpre + 2 * (80 + 12 * bits.degree) + 4
  let d1 := dpre + 1
  let BIn : NativeOptInput → ℕ := fun x => C1 * (inputMetric x + 2) ^ d1
  let WPost : NativeOptInput → ℕ := fun x => (Cout * (BIn x + 2) ^ dout + 2) ^ 4 + 100
  have hPostPoly : ∃ C d : ℕ, ∀ x : NativeOptInput, WPreNativeOpt bits x + WPost x + r x ≤ C * (inputMetric x + 2) ^ d := by
    let C2 := Cout * (C1 + 2) ^ dout + 2
    refine ⟨2 * Cpre + C2 ^ 4 + 120, max dpre (4 * (d1 * dout)), fun x => ?_⟩
    have hpow1 : 1 ≤ (inputMetric x + 2) ^ d1 := Nat.pow_pos (by omega)
    have hB2 : BIn x + 2 ≤ (C1 + 2) * (inputMetric x + 2) ^ d1 := by
      dsimp only [BIn, C1, d1]
      calc C1 * (inputMetric x + 2) ^ d1 + 2
          ≤ C1 * (inputMetric x + 2) ^ d1 + 2 * (inputMetric x + 2) ^ d1 :=
            Nat.add_le_add_left (Nat.le_mul_of_pos_right 2 hpow1) _
        _ = (C1 + 2) * (inputMetric x + 2) ^ d1 := by ring
    have hWBase : Cout * (BIn x + 2) ^ dout + 2 ≤ C2 * (inputMetric x + 2) ^ (d1 * dout) := by
      have hp0' : 1 ≤ (inputMetric x + 2) ^ (d1 * dout) := Nat.pow_pos (by omega)
      have h1 : Cout * (BIn x + 2) ^ dout ≤ Cout * (C1 + 2) ^ dout * (inputMetric x + 2) ^ (d1 * dout) := by
        calc Cout * (BIn x + 2) ^ dout
            ≤ Cout * ((C1 + 2) * (inputMetric x + 2) ^ d1) ^ dout :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB2 dout)
          _ = Cout * (C1 + 2) ^ dout * (inputMetric x + 2) ^ (d1 * dout) := by rw [mul_pow, ← pow_mul, mul_assoc]
      dsimp only [C2]
      calc Cout * (BIn x + 2) ^ dout + 2
          ≤ Cout * (C1 + 2) ^ dout * (inputMetric x + 2) ^ (d1 * dout) + 2 * (inputMetric x + 2) ^ (d1 * dout) :=
            Nat.add_le_add h1 (Nat.le_mul_of_pos_right 2 hp0')
        _ = (Cout * (C1 + 2) ^ dout + 2) * (inputMetric x + 2) ^ (d1 * dout) := by ring
    have hW4 : (Cout * (BIn x + 2) ^ dout + 2) ^ 4 ≤ C2 ^ 4 * (inputMetric x + 2) ^ (4 * (d1 * dout)) := by
      calc (Cout * (BIn x + 2) ^ dout + 2) ^ 4
          ≤ (C2 * (inputMetric x + 2) ^ (d1 * dout)) ^ 4 := Nat.pow_le_pow_left hWBase 4
        _ = C2 ^ 4 * (inputMetric x + 2) ^ (4 * (d1 * dout)) := by rw [mul_pow, ← pow_mul, mul_comm (d1 * dout) 4]
    have hp1 : (inputMetric x + 2) ^ dpre ≤ (inputMetric x + 2) ^ max dpre (4 * (d1 * dout)) :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hp2 : (inputMetric x + 2) ^ (4 * (d1 * dout)) ≤ (inputMetric x + 2) ^ max dpre (4 * (d1 * dout)) :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have hp0 : 1 ≤ (inputMetric x + 2) ^ max dpre (4 * (d1 * dout)) := Nat.pow_pos (by omega)
    have h1 := (hPreP x).trans (Nat.mul_le_mul_left Cpre hp1)
    have h2 := hW4.trans (Nat.mul_le_mul_left (C2 ^ 4) hp2)
    have hr_le_W : r x ≤ WPreNativeOpt bits x := by
      obtain ⟨st, _, hex, _, _, hout⟩ := preNativeOptProg_exec bits x
      have hlt := hex.outputBound (by simp) (r x) (by rw [hout]; change r x ∈ [r x] ++ _; simp)
      omega
    have hR : (2 * Cpre + C2 ^ 4 + 120) * (inputMetric x + 2) ^ max dpre (4 * (d1 * dout)) =
        2 * (Cpre * (inputMetric x + 2) ^ max dpre (4 * (d1 * dout))) +
        C2 ^ 4 * (inputMetric x + 2) ^ max dpre (4 * (d1 * dout)) +
        120 * (inputMetric x + 2) ^ max dpre (4 * (d1 * dout)) := by ring
    dsimp only [WPost]; omega
  let ClogBig := Cw * ((C1 + 2) * 30 ^ d1) ^ dw + 3
  let DlogBig := 2 * d1 * dw
  let FLog := 3 * (Nat.log 2 (ClogBig + 1) + DlogBig + 1) + 4
  let dBase := max (max time.degree bits.degree) 1
  let dTot := dBase + 1
  let zEmpty : List ℕ × List ℕ := (Code.encode (Value := ℕ) DirectedSpectralData.emptyData.sections, [])
  let cInv := (3 * Nat.log 2 (Cw * (inputMetric zEmpty + 2) ^ dw + 3) + 4) * solBudget zEmpty
  let solTime : NativeOptInput → ℕ := fun x =>
    FLog * (Nat.log 2 (x.1.1 + x.1.2.1 + nativeMOpt x + 2) + 1) * time.eval (nativeOptInputOf x) +
      cInv + 4 * (nativeOptMetaOf x).length + 6 * Nat.log 2 ((nativeOptMetaOf x).getD 3 0) + 40
  have hSolTime : ∀ x (b : Fin (r x) → Fin 2),
      (fun z : (List ℕ × List ℕ) × List ℕ =>
        (3 * Nat.log 2 (Cw * (inputMetric (z.1.2, z.2) + 2) ^ dw + 3) + 4) * solBudget (z.1.2, z.2) +
          4 * z.1.1.length + 6 * Nat.log 2 (z.1.1.getD 3 0) + 30)
        (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val) ≤ solTime x := by
    intro x b
    dsimp only [innerIn, solTime]
    by_cases hval : isValidNativeOpt x = true
    · have hr_eq : r x = bits.eval (nativeOptInputOf x) := by unfold r nativeOptBitsOf; rw [if_pos hval]
      let t : BlockConvexFlow.Word.Trial SpectralSolveInput bits.eval :=
        ⟨nativeOptInputOf x, fun i => b (i.cast hr_eq.symm)⟩
      have hbits_eq : (List.ofFn fun i : Fin (r x) => (b i).val) = (List.ofFn t.bits).map Fin.val := by
        apply List.ext_getElem (by simp [hr_eq, t]); intro i _ _
        simp only [t, List.getElem_map, List.getElem_ofFn]; rfl
      have h1 := hhalt t; dsimp only [t] at h1; rw [← hbits_eq] at h1
      have hmet_sub : inputMetric (nativeOptInnerInOf x, List.ofFn fun i : Fin (r x) => (b i).val) ≤
          inputMetric ((nativeOptMetaOf x, nativeOptInnerInOf x), List.ofFn fun i : Fin (r x) => (b i).val) := by
        have henc : Code.encode (Value := ℕ) ((nativeOptMetaOf x, nativeOptInnerInOf x), List.ofFn fun i : Fin (r x) => (b i).val) =
            Code.encode (Value := ℕ) (nativeOptMetaOf x) ++
              Code.encode (Value := ℕ) (nativeOptInnerInOf x, List.ofFn fun i : Fin (r x) => (b i).val) := by
          change (Code.encode (Value := ℕ) (nativeOptMetaOf x) ++ Code.encode (Value := ℕ) (nativeOptInnerInOf x)) ++ _ = _
          exact List.append_assoc _ _ _
        refine inputMetric_le_of_bounds _ ?_ ?_
        · have hl := length_le_inputMetric ((nativeOptMetaOf x, nativeOptInnerInOf x), List.ofFn fun i : Fin (r x) => (b i).val)
          rw [henc, List.length_append] at hl; omega
        · intro v hv
          apply le_inputMetric ((nativeOptMetaOf x, nativeOptInnerInOf x), List.ofFn fun i : Fin (r x) => (b i).val)
          rw [henc]; exact List.mem_append_right _ hv
      set S := x.1.1 + x.1.2.1 + nativeMOpt x + 2
      have hS2 : 2 ≤ S := by omega
      have hmx : inputMetric x ≤ 20 * S := validNativeOpt_inputMetric_le x hval
      have hSsq : 2 ≤ S ^ 2 := by rw [sq]; nlinarith
      have hmx2 : inputMetric x + 2 ≤ 30 * S ^ 2 := by
        have : S ≤ S ^ 2 := by rw [sq]; nlinarith
        omega
      have hB_le : BIn x + 2 ≤ (C1 + 2) * 30 ^ d1 * S ^ (2 * d1) := by
        have hp1 : 1 ≤ (30 * S ^ 2) ^ d1 := Nat.pow_pos (by omega)
        calc BIn x + 2 = C1 * (inputMetric x + 2) ^ d1 + 2 := rfl
          _ ≤ C1 * (30 * S ^ 2) ^ d1 + 2 * (30 * S ^ 2) ^ d1 :=
              Nat.add_le_add (Nat.mul_le_mul_left C1 (Nat.pow_le_pow_left hmx2 d1))
                (Nat.le_mul_of_pos_right 2 hp1)
          _ = (C1 + 2) * (30 * S ^ 2) ^ d1 := by ring
          _ = (C1 + 2) * (30 ^ d1 * (S ^ 2) ^ d1) := by rw [mul_pow]
          _ = (C1 + 2) * 30 ^ d1 * S ^ (2 * d1) := by rw [← pow_mul, mul_assoc]
      have harg_le : Cw * (inputMetric (nativeOptInnerInOf x, List.ofFn fun i : Fin (r x) => (b i).val) + 2) ^ dw + 3 ≤
          ClogBig * S ^ DlogBig := by
        have hmet_B : inputMetric (nativeOptInnerInOf x, List.ofFn fun i : Fin (r x) => (b i).val) + 2 ≤ BIn x + 2 :=
          Nat.add_le_add_right (hmet_sub.trans (hMetIn x b)) 2
        have hpD : 1 ≤ S ^ DlogBig := Nat.pow_pos (by omega)
        calc Cw * (inputMetric (nativeOptInnerInOf x, List.ofFn fun i : Fin (r x) => (b i).val) + 2) ^ dw + 3
            ≤ Cw * ((C1 + 2) * 30 ^ d1 * S ^ (2 * d1)) ^ dw + 3 * S ^ DlogBig :=
              Nat.add_le_add
                (Nat.mul_le_mul_left Cw (Nat.pow_le_pow_left (hmet_B.trans hB_le) dw))
                (Nat.le_mul_of_pos_right 3 hpD)
          _ = Cw * (((C1 + 2) * 30 ^ d1) ^ dw * (S ^ (2 * d1)) ^ dw) + 3 * S ^ DlogBig := by rw [mul_pow]
          _ = Cw * ((C1 + 2) * 30 ^ d1) ^ dw * S ^ DlogBig + 3 * S ^ DlogBig := by
              rw [← pow_mul, ← mul_assoc]
          _ = ClogBig * S ^ DlogBig := by dsimp only [ClogBig]; ring
      have hlog_le : 3 * Nat.log 2 (Cw * (inputMetric (nativeOptInnerInOf x, List.ofFn fun i : Fin (r x) => (b i).val) + 2) ^ dw + 3) + 4 ≤
          FLog * (Nat.log 2 S + 1) := by
        have hlg := (Nat.log_mono_right harg_le).trans (log2_mul_pow_le ClogBig DlogBig S hS2)
        have h1 : 4 ≤ 4 * (Nat.log 2 S + 1) := by omega
        have hR : FLog * (Nat.log 2 S + 1) =
            3 * ((Nat.log 2 (ClogBig + 1) + DlogBig + 1) * (Nat.log 2 S + 1)) + 4 * (Nat.log 2 S + 1) := by
          dsimp only [FLog]; ring
        omega
      have hmul_le : (3 * Nat.log 2 (Cw * (inputMetric (nativeOptInnerInOf x, List.ofFn fun i : Fin (r x) => (b i).val) + 2) ^ dw + 3) + 4) *
          solBudget (nativeOptInnerInOf x, List.ofFn fun i : Fin (r x) => (b i).val) ≤
          FLog * (Nat.log 2 S + 1) * time.eval (nativeOptInputOf x) :=
        Nat.mul_le_mul hlog_le (by change solBudget (Code.encode (Value := ℕ) (PublicInput.encode (nativeOptInputOf x)), _) ≤ _; exact h1)
      omega
    · have hr0 : r x = 0 := by unfold r nativeOptBitsOf; rw [if_neg hval]
      have hbl : (List.ofFn fun i : Fin (r x) => (b i).val) = [] := by
        apply List.eq_nil_of_length_eq_zero; simp [hr0]
      have hin0 : nativeOptInnerInOf x = Code.encode (Value := ℕ) DirectedSpectralData.emptyData.sections := by
        unfold nativeOptInnerInOf nativeOptInputOf; rw [dif_neg hval]
      rw [hin0, hbl]
      change (3 * Nat.log 2 (Cw * (inputMetric zEmpty + 2) ^ dw + 3) + 4) * solBudget zEmpty +
        4 * (nativeOptMetaOf x).length + 6 * Nat.log 2 ((nativeOptMetaOf x).getD 3 0) + 30 ≤ _
      dsimp only [cInv]; omega
  let K0 : ℕ := 128 * (FLog * time.factor + bits.factor + 1) * 18 ^ dTot +
    FLog * time.eval (⟨DirectedSpectralData.emptyData, DirectedSpectralData.emptyData_valid⟩ : SpectralSolveInput) + cInv + 250
  let budget : NativeOptInput → ℕ := fun x =>
    K0 * (x.1.1 + x.1.2.1 + 1) * (⌊x.2⁻¹⌋₊ + 1) ^ 7 * (Nat.log 2 (x.1.1 + x.1.2.1 + nativeMOpt x + 2) + 1) ^ dTot
  have hbudget : ∀ x : NativeOptInput,
      solTime x + (Code.encode (Value := ℕ) x).length + r x +
        (if r x = 0 then 0 else TDMachine.logInputSize x) + 1 ≤ budget x := by
    intro x
    rcases x with ⟨⟨n, m, G, w, cV, cE, κ, δ⟩, ε⟩
    set c : NativeCutInput := ⟨n, m, G, w, cV, cE, κ, δ⟩
    set x : NativeOptInput := (c, ε)
    set M := nativeMOpt x
    have hlen_x := code_nativeOptInput_length_le x
    have hmeta_len : (nativeOptMetaOf x).length ≤ 4 := by unfold nativeOptMetaOf; split_ifs <;> simp
    have hpow_pos : 1 ≤ (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := Nat.pow_pos (by omega)
    have hq7_pos : 1 ≤ (⌊ε⁻¹⌋₊ + 1) ^ 7 := Nat.pow_pos (Nat.succ_pos _)
    have hsz_ge1 : 1 ≤ (n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 := Nat.mul_pos (by omega) hq7_pos
    have hlen_b : (Code.encode (Value := ℕ) x).length ≤
        23 * (n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
      have h1 : (Code.encode (Value := ℕ) x).length ≤ 23 * (n + m + 1) := by dsimp only [x, c] at hlen_x ⊢; omega
      calc (Code.encode (Value := ℕ) x).length ≤ 23 * (n + m + 1) := h1
        _ ≤ 23 * (n + m + 1) * ((⌊ε⁻¹⌋₊ + 1) ^ 7 * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot) :=
            Nat.le_mul_of_pos_right _ (Nat.mul_pos hq7_pos hpow_pos)
        _ = 23 * (n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by ring
    by_cases hval : isValidNativeOpt x = true
    · have hVO : NativeValidOpt x := by simpa [isValidNativeOpt] using hval
      set U := nativeU ε.den G w cV cE κ δ
      set epsI := nativeEps U ε
      have hU_le : U ≤ 2 * M + 2 := nativeU_le_M_opt x
      have hU2 : 2 * ε.den ≤ U := by dsimp only [U, nativeU]; omega
      have heBnd := nativeEps_bounds hVO.2.1 hVO.2.2 hU2
      have hdata : (nativeOptInputOf x).1 =
          (mkCutData G hVO.1.2.1 w (scaledCV δ.den cV) (scaledCE δ.den cE) (kappaToNatPair κ) U 1).toSpectralData epsI := by
        unfold nativeOptInputOf; rw [dif_pos hval]
      have hR_le : PublicInput.R (nativeOptInputOf x) ≤ 6 * (n + m + M + 2) := by
        change (nativeOptInputOf x).1.R ≤ _; rw [hdata]; unfold DirectedSpectralData.R
        simp [DirectedCutData.toSpectralData, mkCutData]; omega
      have hlogS_le : BlockConvexFlow.Word.logScale (nativeOptInputOf x) ≤ 18 * (Nat.log 2 (n + m + M + 2) + 1) := by
        unfold BlockConvexFlow.Word.logScale
        have hlt : n + m + M + 2 < 2 ^ (Nat.log 2 (n + m + M + 2) + 1) := Nat.lt_pow_succ_log_self (by decide) _
        have hRpow : PublicInput.R (nativeOptInputOf x) ≤ 2 ^ (Nat.log 2 (n + m + M + 2) + 4) := by
          calc PublicInput.R (nativeOptInputOf x) ≤ 6 * (n + m + M + 2) := hR_le
            _ ≤ 8 * 2 ^ (Nat.log 2 (n + m + M + 2) + 1) := by omega
            _ = 2 ^ (Nat.log 2 (n + m + M + 2) + 4) := by
                rw [show (8 : ℕ) = 2 ^ 3 by decide, ← Nat.pow_add]; congr 1; omega
        have hcl := (Nat.clog_le_iff_le_pow (by decide)).mpr hRpow
        omega
      have hsz_le : PublicInput.size (nativeOptInputOf x) ≤ 128 * (n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 := by
        change ((nativeOptInputOf x).1.n + (nativeOptInputOf x).1.m + 1) *
            ((nativeOptInputOf x).1.U / (nativeOptInputOf x).1.eps + 1) ^ 7 ≤ _
        rw [hdata]
        change (n + m + 1) * (U / epsI + 1) ^ 7 ≤ _
        have hq7 : (U / epsI + 1) ^ 7 ≤ 128 * (⌊ε⁻¹⌋₊ + 1) ^ 7 := by
          calc (U / epsI + 1) ^ 7 ≤ (2 * (⌊ε⁻¹⌋₊ + 1)) ^ 7 := Nat.pow_le_pow_left heBnd.2.2.2.2 7
            _ = 2 ^ 7 * (⌊ε⁻¹⌋₊ + 1) ^ 7 := Nat.mul_pow _ _ _
            _ = 128 * (⌊ε⁻¹⌋₊ + 1) ^ 7 := by norm_num
        calc (n + m + 1) * (U / epsI + 1) ^ 7
            ≤ (n + m + 1) * (128 * (⌊ε⁻¹⌋₊ + 1) ^ 7) := Nat.mul_le_mul_left _ hq7
          _ = 128 * (n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 := by ring
      have heval_le : ∀ (B : Budget), B.degree ≤ dBase →
          B.eval (nativeOptInputOf x) ≤ 128 * B.factor * 18 ^ dBase * (n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 *
            (Nat.log 2 (n + m + M + 2) + 1) ^ dBase := by
        intro B hBd
        unfold Budget.eval
        have hpowB : (BlockConvexFlow.Word.logScale (nativeOptInputOf x)) ^ B.degree ≤
            18 ^ dBase * (Nat.log 2 (n + m + M + 2) + 1) ^ dBase := by
          calc _ ≤ (18 * (Nat.log 2 (n + m + M + 2) + 1)) ^ B.degree := Nat.pow_le_pow_left hlogS_le _
            _ ≤ (18 * (Nat.log 2 (n + m + M + 2) + 1)) ^ dBase := Nat.pow_le_pow_right (by omega) hBd
            _ = 18 ^ dBase * (Nat.log 2 (n + m + M + 2) + 1) ^ dBase := Nat.mul_pow _ _ _
        calc B.factor * PublicInput.size (nativeOptInputOf x) * (BlockConvexFlow.Word.logScale (nativeOptInputOf x)) ^ B.degree
            ≤ B.factor * (128 * (n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7) *
                (18 ^ dBase * (Nat.log 2 (n + m + M + 2) + 1) ^ dBase) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hsz_le) hpowB
          _ = 128 * B.factor * 18 ^ dBase * (n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 *
                (Nat.log 2 (n + m + M + 2) + 1) ^ dBase := by ring
      have h18_le : 18 ^ dBase ≤ 18 ^ dTot := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
      have htime_b : FLog * (Nat.log 2 (n + m + M + 2) + 1) * time.eval (nativeOptInputOf x) ≤
          128 * FLog * time.factor * 18 ^ dTot * (n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 *
            (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
        have ht0 := heval_le time (le_trans (le_max_left _ _) (le_max_left _ _))
        calc FLog * (Nat.log 2 (n + m + M + 2) + 1) * time.eval (nativeOptInputOf x)
            ≤ FLog * (Nat.log 2 (n + m + M + 2) + 1) *
                (128 * time.factor * 18 ^ dBase * (n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 *
                  (Nat.log 2 (n + m + M + 2) + 1) ^ dBase) := Nat.mul_le_mul_left _ ht0
          _ = 128 * FLog * time.factor * 18 ^ dBase * (n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 *
                ((Nat.log 2 (n + m + M + 2) + 1) ^ dBase * (Nat.log 2 (n + m + M + 2) + 1)) := by ring
          _ = 128 * FLog * time.factor * 18 ^ dBase * (n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 *
                (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by rw [← pow_succ]
          _ ≤ 128 * FLog * time.factor * 18 ^ dTot * (n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 *
                (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
              have h1 := Nat.mul_le_mul_left (128 * FLog * time.factor) h18_le
              have h2 := Nat.mul_le_mul_right ((n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot) h1
              calc _ = 128 * FLog * time.factor * 18 ^ dBase * ((n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot) := by ring
                _ ≤ _ := h2
                _ = _ := by ring
      have hbits_b : bits.eval (nativeOptInputOf x) ≤
          128 * bits.factor * 18 ^ dTot * (n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 *
            (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
        have hb0 := heval_le bits (le_trans (le_max_right _ _) (le_max_left _ _))
        have hlg_le : (Nat.log 2 (n + m + M + 2) + 1) ^ dBase ≤ (Nat.log 2 (n + m + M + 2) + 1) ^ dTot :=
          Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
        calc bits.eval (nativeOptInputOf x)
            ≤ 128 * bits.factor * 18 ^ dBase * (n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 * (Nat.log 2 (n + m + M + 2) + 1) ^ dBase := hb0
          _ ≤ 128 * bits.factor * 18 ^ dTot * (n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h18_le))) hlg_le
      have hr_le : r x ≤ bits.eval (nativeOptInputOf x) := by unfold r nativeOptBitsOf; rw [if_pos hval]
      have hmet_x : inputMetric x ≤ 8 * (n + m + M + 2) ^ 2 := by
        have h1 := validNativeOpt_inputMetric_le x hval
        have h3 : 3 ≤ n + m + M + 2 := by have := hVO.1.2.2.1; omega
        have h2 : 20 * (n + m + M + 2) ≤ 8 * (n + m + M + 2) ^ 2 := by
          calc 20 * (n + m + M + 2) ≤ 8 * (n + m + M + 2) * (n + m + M + 2) := Nat.mul_le_mul_right _ (by omega)
            _ = 8 * (n + m + M + 2) ^ 2 := by ring
        exact h1.trans h2
      have hlogIn_le := logInputSize_le_of_sq x (n + m + M + 2) (by omega) hmet_x
      have hlogU_le : Nat.log 2 ((nativeOptMetaOf x).getD 3 0) ≤ 3 * (Nat.log 2 (n + m + M + 2) + 1) := by
        have hget : (nativeOptMetaOf x).getD 3 0 = U := by unfold nativeOptMetaOf; rw [if_pos hval]; rfl
        rw [hget]
        have := log2_le_of_mul_three (A := U) (B := n + m + M + 2) (by omega) (by omega)
        omega
      have hlin : Nat.log 2 (n + m + M + 2) + 1 ≤ (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
        simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < Nat.log 2 (n + m + M + 2) + 1 by omega)
          (show 1 ≤ dTot by omega)
      have hlogs_pow : (if r x = 0 then 0 else TDMachine.logInputSize x) + 6 * Nat.log 2 ((nativeOptMetaOf x).getD 3 0) ≤
          24 * (n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
        have h1 : 24 * (Nat.log 2 (n + m + M + 2) + 1) ≤
            24 * (n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
          calc 24 * (Nat.log 2 (n + m + M + 2) + 1)
              ≤ 24 * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := Nat.mul_le_mul_left 24 hlin
            _ ≤ 24 * ((n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
                rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 24 (Nat.le_mul_of_pos_left _ hsz_ge1)
            _ = 24 * (n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by ring
        split_ifs <;> omega
      have hconst_b : cInv + 4 * (nativeOptMetaOf x).length + 41 ≤
          (cInv + 150) * (n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
        have h1 : cInv + 4 * (nativeOptMetaOf x).length + 41 ≤ cInv + 150 := by omega
        calc cInv + 4 * (nativeOptMetaOf x).length + 41 ≤ cInv + 150 := h1
          _ ≤ (cInv + 150) * ((n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot) :=
              Nat.le_mul_of_pos_right _ (Nat.mul_pos hsz_ge1 hpow_pos)
          _ = (cInv + 150) * (n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by ring
      have hK_split : budget x =
          128 * FLog * time.factor * 18 ^ dTot * (n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot +
          128 * bits.factor * 18 ^ dTot * (n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot +
          (128 * 18 ^ dTot + FLog * time.eval (⟨DirectedSpectralData.emptyData, DirectedSpectralData.emptyData_valid⟩ : SpectralSolveInput)) *
            (n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot +
          23 * (n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot +
          24 * (n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot +
          (cInv + 150) * (n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot +
          53 * (n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
        dsimp only [budget, K0, x, c, M]; ring
      dsimp only [solTime]
      change FLog * (Nat.log 2 (n + m + M + 2) + 1) * time.eval (nativeOptInputOf x) + cInv +
          4 * (nativeOptMetaOf x).length + 6 * Nat.log 2 ((nativeOptMetaOf x).getD 3 0) + 40 +
          (Code.encode (Value := ℕ) x).length + r x + (if r x = 0 then 0 else TDMachine.logInputSize x) + 1 ≤ budget x
      omega
    · have hr0 : r x = 0 := by unfold r nativeOptBitsOf; rw [if_neg hval]
      have hxi0 : nativeOptInputOf x = ⟨DirectedSpectralData.emptyData, DirectedSpectralData.emptyData_valid⟩ := by
        apply Subtype.ext; unfold nativeOptInputOf; rw [dif_neg hval]
      have hget0 : (nativeOptMetaOf x).getD 3 0 = 0 := by unfold nativeOptMetaOf; rw [if_neg hval]; rfl
      dsimp only [solTime]; rw [hr0, hxi0, hget0]; simp only [↓reduceIte, Nat.add_zero, Nat.log_zero_right, Nat.mul_zero]
      have hlin : Nat.log 2 (n + m + M + 2) + 1 ≤ (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
        simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < Nat.log 2 (n + m + M + 2) + 1 by omega)
          (show 1 ≤ dTot by omega)
      have hT0 : FLog * (Nat.log 2 (n + m + M + 2) + 1) *
            time.eval (⟨DirectedSpectralData.emptyData, DirectedSpectralData.emptyData_valid⟩ : SpectralSolveInput) ≤
          FLog * time.eval (⟨DirectedSpectralData.emptyData, DirectedSpectralData.emptyData_valid⟩ : SpectralSolveInput) *
            (n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
        calc FLog * (Nat.log 2 (n + m + M + 2) + 1) *
              time.eval (⟨DirectedSpectralData.emptyData, DirectedSpectralData.emptyData_valid⟩ : SpectralSolveInput)
            = FLog * time.eval (⟨DirectedSpectralData.emptyData, DirectedSpectralData.emptyData_valid⟩ : SpectralSolveInput) *
                (Nat.log 2 (n + m + M + 2) + 1) := by ring
          _ ≤ FLog * time.eval (⟨DirectedSpectralData.emptyData, DirectedSpectralData.emptyData_valid⟩ : SpectralSolveInput) *
                ((n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot) := by
              refine Nat.mul_le_mul_left _ (hlin.trans (Nat.le_mul_of_pos_left _ hsz_ge1))
          _ = _ := by ring
      have hconst_b : cInv + 4 * (nativeOptMetaOf x).length + 41 ≤
          (cInv + 150) * (n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
        have h1 : cInv + 4 * (nativeOptMetaOf x).length + 41 ≤ cInv + 150 := by omega
        calc cInv + 4 * (nativeOptMetaOf x).length + 41 ≤ cInv + 150 := h1
          _ ≤ (cInv + 150) * ((n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot) :=
              Nat.le_mul_of_pos_right _ (Nat.mul_pos hsz_ge1 hpow_pos)
          _ = _ := by ring
      have hK_split : budget x =
          128 * (FLog * time.factor + bits.factor + 1) * 18 ^ dTot * (n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 *
            (Nat.log 2 (n + m + M + 2) + 1) ^ dTot +
          FLog * time.eval (⟨DirectedSpectralData.emptyData, DirectedSpectralData.emptyData_valid⟩ : SpectralSolveInput) *
            (n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot +
          23 * (n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot +
          (cInv + 150) * (n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot +
          77 * (n + m + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
        dsimp only [budget, K0, x, c, M]; ring
      change FLog * (Nat.log 2 (n + m + M + 2) + 1) *
          time.eval (⟨DirectedSpectralData.emptyData, DirectedSpectralData.emptyData_valid⟩ : SpectralSolveInput) +
          cInv + 4 * (nativeOptMetaOf x).length + 40 + (Code.encode (Value := ℕ) x).length + 1 ≤ budget x
      omega
  let badPub : ∀ x : NativeOptInput, (Fin (r x) → Fin 2) → Prop := fun x b =>
    if hval : isValidNativeOpt x = true then
      have hr_eq : r x = bits.eval (nativeOptInputOf x) := by unfold r nativeOptBitsOf; rw [if_pos hval]
      badSol ⟨nativeOptInputOf x, fun i => b (i.cast hr_eq.symm)⟩
    else False
  obtain ⟨Cmc, hMC⟩ := solvableMonteCarlo_of_certificate
    (pre := preNativeOptProg bits) (post := postNativeOptProg)
    (preNativeOptProg_wf bits) postNativeOptProg_wf
    r innerIn fSol postNativeOptOut
    (WPreNativeOpt bits)
    (fun x => (80 + 12 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
      (if r x = 0 then 0 else TDMachine.logInputSize x) + 1))
    (80 + 12 * bits.degree)
    (fun x => le_trans (by omega : 1 ≤ 200) (le_trans (by omega) (le_max_right _ _)))
    (fun _ => le_rfl)
    (fun x => preNativeOptProg_exec bits x)
    certP
    WPost 160
    (fun _ => by dsimp only [WPost]; omega)
    (fun x b => by
      have hmet := hMetIn x b
      have hout := hOutP (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val)
      have hWlt : (inputMetric (fSol (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val)) + 2) ^ 4 + 40 < WPost x := by
        have h1 : inputMetric (fSol (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val)) ≤
            Cout * (BIn x + 2) ^ dout :=
          hout.trans (Nat.mul_le_mul_left Cout (Nat.pow_le_pow_left (Nat.add_le_add_right hmet 2) dout))
        have h4 := Nat.pow_le_pow_left (Nat.add_le_add_right h1 2) 4
        dsimp only [WPost]; omega
      have hW2 : (inputMetric (padOptMeta (nativeOptMetaOf x), run (nativeOptInnerInOf x, List.ofFn fun i : Fin (r x) => (b i).val)) + 2) ^ 2 + 20 < WPost x := by
        have h1 : inputMetric (padOptMeta (nativeOptMetaOf x), run (nativeOptInnerInOf x, List.ofFn fun i : Fin (r x) => (b i).val)) ≤
            inputMetric (fSol (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val)) :=
          inputMetric_le_padded (padOptMeta (nativeOptMetaOf x)) (run (nativeOptInnerInOf x, List.ofFn fun i : Fin (r x) => (b i).val))
        have h2 := Nat.pow_le_pow_left (Nat.add_le_add_right h1 2) 4
        have h24 : (inputMetric (padOptMeta (nativeOptMetaOf x), run (nativeOptInnerInOf x, List.ofFn fun i : Fin (r x) => (b i).val)) + 2) ^ 2 ≤
            (inputMetric (padOptMeta (nativeOptMetaOf x), run (nativeOptInnerInOf x, List.ofFn fun i : Fin (r x) => (b i).val)) + 2) ^ 4 :=
          Nat.pow_le_pow_right (by omega) (by decide)
        omega
      by_cases hval : isValidNativeOpt x = true
      · have hmd : padOptMeta (nativeOptMetaOf x) = 1 :: x.1.1 :: x.1.2.2.2.2.2.2.2.den ::
            padWord (nativeU x.2.den x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2.1
              x.1.2.2.2.2.2.2.1 x.1.2.2.2.2.2.2.2) := by
          unfold nativeOptMetaOf; rw [if_pos hval]; rfl
        exact postNativeOptProg_exec (W := WPost x) (padOptMeta (nativeOptMetaOf x))
          (run (nativeOptInnerInOf x, List.ofFn fun i : Fin (r x) => (b i).val))
          (Or.inr ⟨x.1.1, x.1.2.2.2.2.2.2.2.den,
            nativeU x.2.den x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2.1
              x.1.2.2.2.2.2.2.1 x.1.2.2.2.2.2.2.2, hmd⟩) hW2
      · have hmd : padOptMeta (nativeOptMetaOf x) = [0, 0] := by
          unfold nativeOptMetaOf; rw [if_neg hval]; rfl
        exact postNativeOptProg_exec (W := WPost x) (padOptMeta (nativeOptMetaOf x))
          (run (nativeOptInnerInOf x, List.ofFn fun i : Fin (r x) => (b i).val))
          (Or.inl hmd) hW2)
    hPostPoly solTime hSolTime budget hbudget
    (spec 512)
    (fun x => 1 / ((x.1.1 + x.1.2.1 + nativeMOpt x + 2 : ℚ)) ^ a)
    badPub
    (by
      rintro ⟨⟨n, m, G, w, cV, cE, κ, δ⟩, ε⟩ b hnb
      apply hspec
      intro hFull hn2 hw hcV hcE harc hκ hδ0 hδ1 hε0 hε1
      have hNV : NativeValidCut G w cV cE κ δ :=
        ⟨hFull.1, hFull.2, hn2, hw, hcV, hcE, harc, hκ, hδ0, hδ1⟩
      let c : NativeCutInput := ⟨n, m, G, w, cV, cE, κ, δ⟩
      let x : NativeOptInput := (c, ε)
      have hVO : NativeValidOpt x := ⟨hNV, hε0, hε1⟩
      have hval : isValidNativeOpt x = true := by simpa [isValidNativeOpt] using hVO
      have hr_eq : r x = bits.eval (nativeOptInputOf x) := by unfold r nativeOptBitsOf; rw [if_pos hval]
      let t : BlockConvexFlow.Word.Trial SpectralSolveInput bits.eval :=
        ⟨nativeOptInputOf x, fun i => b (i.cast hr_eq.symm)⟩
      have hnb' : ¬ badSol t := by simpa [badPub, hval, t, x, c] using hnb
      have hbits_eq : (List.ofFn fun i : Fin (r x) => (b i).val) = (List.ofFn t.bits).map Fin.val := by
        apply List.ext_getElem (by simp [hr_eq, t]); intro i _ _; simp [t]
      obtain ⟨_, hacc⟩ := hsol t hnb'
      dsimp only [t] at hacc; rw [← hbits_eq] at hacc
      set y := run (nativeOptInnerInOf x, List.ofFn fun i : Fin (r x) => (b i).val)
      change (nativeOptInputOf x).accepts y at hacc
      set U := nativeU ε.den G w cV cE κ δ
      set S := δ.den
      set epsI := nativeEps U ε
      have hS_pos : 0 < S := δ.den_pos
      have hvp := nativeValidCut_to_validCutProp (eden := ε.den) G w cV cE κ δ hNV
      have hU_pos : 0 < U := by dsimp only [U, nativeU]; omega
      have hU2 : 2 * ε.den ≤ U := by dsimp only [U, nativeU]; omega
      have heBnd := nativeEps_bounds hε0 hε1 hU2
      have hα_pos : (0 : ℝ) < (S : ℝ) / (U : ℝ) := by positivity
      have hκ_pos : ∀ q, κ = some q → 0 < q := fun q hq => lt_of_lt_of_le zero_lt_one (hκ q hq).1
      have hdata : (nativeOptInputOf x).1 =
          (mkCutData G hNV.2.1 w (scaledCV S cV) (scaledCE S cE) (kappaToNatPair κ) U 1).toSpectralData epsI := by
        unfold nativeOptInputOf; rw [dif_pos hval]
      have hxi : nativeOptInputOf x =
          ⟨(mkCutData G hNV.2.1 w (scaledCV S cV) (scaledCE S cE) (kappaToNatPair κ) U 1).toSpectralData epsI,
            (mkCutData_valid _ _ _ _ _ _ _ hvp).toSpectralData_valid heBnd.1 heBnd.2.1⟩ := Subtype.ext hdata
      rw [hxi] at hacc
      obtain ⟨hDpos, hfl2, hk1, hplen, hcent, hnsq, hbal, hcost, hup⟩ := hacc
      dsimp only at hDpos hfl2 hk1 hplen hcent hnsq hbal hcost hup
      have hmd : padOptMeta (nativeOptMetaOf x) = 1 :: n :: S :: padWord U := by
        unfold nativeOptMetaOf; rw [if_pos hval]; rfl
      let dSafe := if y.2.1 = 0 then 1 else y.2.1
      let gH := y.2.2.1.getD 0 (0, 0)
      let k := (y.2.2.1.getD 1 (0, 0)).1
      let γQ : ℚ := (((gH.1 * U : ℕ) : ℤ) - ((gH.2 * U : ℕ) : ℤ)) / ((dSafe * S : ℕ) : ℤ)
      let fQ : Fin n → Fin k → ℚ := fun v j =>
        let p := y.2.2.2.getD (v.val * k + j.val) (0, 0)
        ((p.1 : ℤ) - (p.2 : ℤ)) / (dSafe : ℤ)
      have hout : postNativeOptOut (fSol (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val)) = ⟨n, k, γQ, fQ⟩ := by
        change postNativeOptOut (padOptMeta (nativeOptMetaOf x), PaddedInnerOut.mk y) = _
        rw [hmd]
        have haux : ∀ y' : BlockConvexFlow.Word.Output,
            2 ≤ y'.2.2.1.length → 1 ≤ (y'.2.2.1.getD 1 (0, 0)).1 →
            y'.2.2.2.length = n * (y'.2.2.1.getD 1 (0, 0)).1 →
            postNativeOptOut (1 :: n :: S :: padWord U, PaddedInnerOut.mk y') =
              ⟨n, (y'.2.2.1.getD 1 (0, 0)).1,
                ((((y'.2.2.1.getD 0 (0, 0)).1 * U : ℕ) : ℤ) - (((y'.2.2.1.getD 0 (0, 0)).2 * U : ℕ) : ℤ)) /
                  (((if y'.2.1 = 0 then (1 : ℕ) else y'.2.1) * S : ℕ) : ℤ),
                fun v j =>
                  let p := y'.2.2.2.getD (v.val * (y'.2.2.1.getD 1 (0, 0)).1 + j.val) (0, 0)
                  ((p.1 : ℤ) - (p.2 : ℤ)) / (((if y'.2.1 = 0 then 1 else y'.2.1) : ℕ) : ℤ)⟩ := by
          rintro ⟨_, D, flows, prices⟩ h1 h2 h3
          dsimp only at h1 h2 h3
          unfold postNativeOptOut padWord
          simp only [Nat.ne_of_gt hS_pos, ↓reduceIte, h1, h2, h3, and_self]
        exact haux y hfl2 hk1 hplen
      have hDne : y.2.1 ≠ 0 := Nat.ne_of_gt hDpos
      have hγ_real : (γQ : ℝ) = Output.gammaHat y * ((U : ℝ) / (S : ℝ)) := by
        dsimp only [γQ, Output.gammaHat, readNumber, dSafe, gH]
        rw [if_neg hDne]
        have hS0 : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hS_pos)
        have hD0 : (y.2.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hDne
        push_cast; field_simp
      have hfR_eq : (fun v j => (fQ v j : ℝ)) = Output.embedding (n := n) (k := k) y := by
        funext v j; dsimp only [fQ, Output.embedding, readNumber, dSafe]
        rw [if_neg hDne]; push_cast; rfl
      have hfR_pt : ∀ v j, (fQ v j : ℝ) = Output.embedding (n := n) (k := k) y v j :=
        fun v j => congrFun (congrFun hfR_eq v) j
      have hpiS : (((mkCutData G hNV.2.1 w (scaledCV S cV) (scaledCE S cE) (kappaToNatPair κ) U 1).toSpectralData epsI).toMeasure
          ((mkCutData_valid _ _ _ _ _ _ _ hvp).toSpectralData_valid heBnd.1 heBnd.2.1)).weight = normalizeWeight w := by
        funext v
        unfold DirectedSpectralData.toMeasure DirectedSpectralData.piTotal DirectedCutData.toSpectralData
          mkCutData normalizeWeight
        push_cast; rfl
      have hcent' : IsCentred (normalizeWeight w) (fun v j => (fQ v j : ℝ)) := by
        rw [hfR_eq]; intro j
        have := hcent j
        rw [hpiS] at this; exact this
      have hnsq' : 0 < normSq (normalizeWeight w) (fun v j => (fQ v j : ℝ)) := by
        rw [hfR_eq]
        unfold normSq
        have := hnsq
        unfold Math.normSq Math.vecNormSq at this
        rw [hpiS] at this; exact this
      have hnorm_eq : normalizeEmbed (normalizeWeight w) (fun v j => (fQ v j : ℝ)) =
          Word.normalizeEmbed (((mkCutData G hNV.2.1 w (scaledCV S cV) (scaledCE S cE) (kappaToNatPair κ) U 1).toSpectralData epsI).toMeasure
            ((mkCutData_valid _ _ _ _ _ _ _ hvp).toSpectralData_valid heBnd.1 heBnd.2.1)) (Output.embedding (n := n) (k := k) y) := by
        funext v j
        simp only [normalizeEmbed, Word.normalizeEmbed, hfR_pt, Math.normSq, Math.vecNormSq, normSq, hpiS]; rfl
      have hbal' : IsBalanced (normalizeWeight w)
          (ENNReal.ofReal (512 * (κ.elim (∑ v, (w v : ℝ)) fun q => (q : ℝ)) / (ε : ℝ)))
          (normalizeEmbed (normalizeWeight w) (fun v j => (fQ v j : ℝ))) := by
        rw [hnorm_eq]
        have heff := mkCutData_effKappa_eq G w (scaledCV S cV) (scaledCE S cE) (kappaToNatPair κ) U 1 hvp
        rw [effKappa'_kappaToNatPair w κ hκ_pos] at heff
        have hke_pos := effKappa_pos w hn2 hw κ (fun q hq => (hκ q hq).1)
        have hεR_pos : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε0
        have hepsR_pos : (0 : ℝ) < (epsI : ℝ) / (U : ℝ) := div_pos (Nat.cast_pos.mpr heBnd.1) (Nat.cast_pos.mpr hU_pos)
        have hle_bal : 8 * (κ.elim (∑ v, (w v : ℝ)) fun q => (q : ℝ)) / (((epsI : ℝ) / U) / 32) ≤
            512 * (κ.elim (∑ v, (w v : ℝ)) fun q => (q : ℝ)) / (ε : ℝ) := by
          have h1 : 8 * (κ.elim (∑ v, (w v : ℝ)) fun q => (q : ℝ)) / (((epsI : ℝ) / U) / 32) =
              256 * (κ.elim (∑ v, (w v : ℝ)) fun q => (q : ℝ)) / ((epsI : ℝ) / U) := by ring
          have h2 : 256 * (κ.elim (∑ v, (w v : ℝ)) fun q => (q : ℝ)) / ((epsI : ℝ) / U) ≤
              256 * (κ.elim (∑ v, (w v : ℝ)) fun q => (q : ℝ)) / ((ε : ℝ) / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) heBnd.2.2.2.1
          have h3 : 256 * (κ.elim (∑ v, (w v : ℝ)) fun q => (q : ℝ)) / ((ε : ℝ) / 2) =
              512 * (κ.elim (∑ v, (w v : ℝ)) fun q => (q : ℝ)) / (ε : ℝ) := by ring
          linarith
        have h512_nn : (0 : ℝ) ≤ 512 * (κ.elim (∑ v, (w v : ℝ)) fun q => (q : ℝ)) / (ε : ℝ) := by positivity
        rw [isBalanced_iff_ofReal _ h512_nn]
        refine ⟨?_, ?_, ?_⟩
        · intro j; have := hbal.1.1 j
          rw [hpiS] at this; exact this
        · have := hbal.1.2
          unfold Math.normSq Math.vecNormSq at this
          rw [hpiS] at this; exact this
        · intro v
          have hv := hbal.2 v
          have hε_eq : ((mkCutData G hNV.2.1 w (scaledCV S cV) (scaledCE S cE) (kappaToNatPair κ) U 1).toSpectralData epsI).ε =
              (epsI : ℝ) / (U : ℝ) := rfl
          have heff_sd : ((mkCutData G hNV.2.1 w (scaledCV S cV) (scaledCE S cE) (kappaToNatPair κ) U 1).toSpectralData epsI).effKappa =
              (mkCutData G hNV.2.1 w (scaledCV S cV) (scaledCE S cE) (kappaToNatPair κ) U 1).effKappa := rfl
          rw [hε_eq, heff_sd, heff] at hv
          exact hv.trans hle_bal
      have hcost_scaled :
          embedCost G (scaleCap ((S : ℝ) / U) ∘ capVal ∘ cV) (scaleCap ((S : ℝ) / U) ∘ capVal ∘ cE)
            (normalizeEmbed (normalizeWeight w) (fun v j => (fQ v j : ℝ))) ≤ Output.gammaHat y := by
        rw [embedCost_scaled_eq_embedCost' G hU_pos hS_pos,
            embedCost'_eq G w (scaledCV S cV) (scaledCE S cE) (kappaToNatPair κ) U 1 hvp, hnorm_eq]
        exact hcost
      have hup_scaled :
          Output.gammaHat y ≤ (1 + (epsI : ℝ) / (U : ℝ)) *
            spectralExpansion G (normalizeWeight w) (scaleCap ((S : ℝ) / U) ∘ capVal ∘ cV)
              (scaleCap ((S : ℝ) / U) ∘ capVal ∘ cE) (κ.elim ⊤ fun q => ENNReal.ofReal (q : ℝ)) +
            ((1 : ℕ) : ℝ) / (U : ℝ) := by
        rw [spectralExpansion_scaled_eq_targetGamma' G w hU_pos hS_pos cV cE κ hκ_pos,
            targetGamma'_eq G w (scaledCV S cV) (scaledCE S cE) (kappaToNatPair κ) U 1 hvp]
        exact hup
      rw [embedCost_scale G hα_pos] at hcost_scaled
      rw [spectralExpansion_scale G _ hα_pos] at hup_scaled
      have hinv_eq : (U : ℝ) / (S : ℝ) = ((S : ℝ) / (U : ℝ))⁻¹ := (inv_div _ _).symm
      have hcost_final : embedCost G (capVal ∘ cV) (capVal ∘ cE)
          (normalizeEmbed (normalizeWeight w) (fun v j => (fQ v j : ℝ))) ≤ (γQ : ℝ) := by
        rw [hγ_real, hinv_eq, ← div_eq_mul_inv]
        exact (le_div_iff₀' hα_pos).mpr hcost_scaled
      have hup_final : (γQ : ℝ) ≤ (1 + (ε : ℝ)) *
          spectralExpansion G (normalizeWeight w) (capVal ∘ cV) (capVal ∘ cE)
            (κ.elim ⊤ fun q => ENNReal.ofReal (q : ℝ)) + (δ : ℝ) := by
        rw [hγ_real]
        have hUS_pos : (0 : ℝ) < (U : ℝ) / (S : ℝ) := by positivity
        have hmul := mul_le_mul_of_nonneg_right hup_scaled hUS_pos.le
        have hS0 : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hS_pos)
        have hU0 : (U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hU_pos)
        have hsimp : ((1 + (epsI : ℝ) / (U : ℝ)) * ((S : ℝ) / (U : ℝ) *
            spectralExpansion G (normalizeWeight w) (capVal ∘ cV) (capVal ∘ cE)
              (κ.elim ⊤ fun q => ENNReal.ofReal (q : ℝ))) + ((1 : ℕ) : ℝ) / (U : ℝ)) * ((U : ℝ) / (S : ℝ)) =
            (1 + (epsI : ℝ) / (U : ℝ)) *
              spectralExpansion G (normalizeWeight w) (capVal ∘ cV) (capVal ∘ cE)
                (κ.elim ⊤ fun q => ENNReal.ofReal (q : ℝ)) + (1 : ℝ) / (S : ℝ) := by
          push_cast; field_simp
        rw [hsimp] at hmul
        have hγ_nn := spectralExpansion_nonneg G (normalizeWeight w) cV cE harc
          (κ.elim ⊤ fun q => ENNReal.ofReal (q : ℝ))
        have h1S : (1 : ℝ) / (S : ℝ) ≤ (δ : ℝ) := one_div_den_le_rat hδ0
        have heps_le : 1 + (epsI : ℝ) / (U : ℝ) ≤ 1 + (ε : ℝ) := by linarith [heBnd.2.2.1]
        exact hmul.trans (add_le_add (mul_le_mul_of_nonneg_right heps_le hγ_nn) h1S)
      exact ⟨k, γQ, fQ, hout, hk1, hcent', hnsq', hbal', hcost_final, hup_final⟩)
    (fun x => by
      by_cases hval : isValidNativeOpt x = true
      · have hr_eq : r x = bits.eval (nativeOptInputOf x) := by unfold r nativeOptBitsOf; rw [if_pos hval]
        have hcard : (Finset.univ.filter (fun b : Fin (r x) → Fin 2 => badPub x b)).card =
            (Finset.univ.filter (fun b : Fin (bits.eval (nativeOptInputOf x)) → Fin 2 => badSol ⟨nativeOptInputOf x, b⟩)).card := by
          refine Finset.card_bij (fun b _ => fun i => b (i.cast hr_eq.symm)) ?_ ?_ ?_
          · intro b hb; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simpa [badPub, hval] using (Finset.mem_filter.mp hb).2
          · intro b1 _ b2 _ heq; funext j; simpa using congrFun heq (j.cast hr_eq)
          · intro b hb; refine ⟨fun j => b (j.cast hr_eq), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, funext fun i => by simp⟩
            simpa [badPub, hval] using (Finset.mem_filter.mp hb).2
        have hfp : ((Finset.univ.filter (fun b : Fin (r x) → Fin 2 => badPub x b)).card : ℚ) / 2 ^ r x =
            BlockConvexFlow.Word.failureProbability badSol (nativeOptInputOf x) := by
          rw [hcard, hr_eq]; rfl
        rw [hfp]
        refine (hfail (nativeOptInputOf x)).trans ?_
        rcases x with ⟨⟨n, m, G, w, cV, cE, κ, δ⟩, ε⟩
        set c : NativeCutInput := ⟨n, m, G, w, cV, cE, κ, δ⟩
        set x : NativeOptInput := (c, ε)
        have hgeM : nativeMOpt x ≤ nativeU ε.den G w cV cE κ δ := nativeU_ge_M_opt x
        have hVO : NativeValidOpt x := by simpa [isValidNativeOpt] using hval
        set U := nativeU ε.den G w cV cE κ δ
        have hdata : (nativeOptInputOf x).1 =
            (mkCutData G hVO.1.2.1 w (scaledCV δ.den cV) (scaledCE δ.den cE) (kappaToNatPair κ) U 1).toSpectralData
              (nativeEps U ε) := by
          unfold nativeOptInputOf; rw [dif_pos hval]
        have hR_ge : (n + m + nativeMOpt x + 2 : ℚ) ≤ (PublicInput.R (nativeOptInputOf x) : ℚ) := by
          change _ ≤ ((nativeOptInputOf x).1.R : ℚ)
          rw [hdata]; unfold DirectedSpectralData.R; simp [DirectedCutData.toSpectralData, mkCutData]
          exact_mod_cast (by omega : n + m + nativeMOpt x + 2 ≤ 2 * (2 + n + m + U))
        have hpos : (0 : ℚ) < ((n + m + nativeMOpt x + 2 : ℚ)) ^ a := by positivity
        exact one_div_le_one_div_of_le hpos (pow_le_pow_left₀ (by positivity) hR_ge a)
      · have hemp : Finset.univ.filter (fun b : Fin (r x) → Fin 2 => badPub x b) = ∅ := by
          ext b; simp [badPub, hval]
        rw [hemp]; simp; positivity)
  refine ⟨Cmc * K0, dTot, ?_⟩
  have hM_assoc : ∀ (x : NativeCutInput) (ε : ℚ),
      nativeMOpt (x, ε) =
        max (max (max (sSup (Set.range x.2.2.2.1)) (sSup (Set.range fun v => (x.2.2.2.2.1 v).getD 0)))
          (max (sSup (Set.range fun e => (x.2.2.2.2.2.1 e).getD 0))
            (max (x.2.2.2.2.2.2.1.elim 0 fun q => max q.num.natAbs q.den) x.2.2.2.2.2.2.2.den))) ε.den := by
    rintro ⟨n, m, G, w, cV, cE, κ, δ⟩ ε
    dsimp only [nativeMOpt]; simp only [max_assoc]
  have htime_eq : (fun x : NativeOptInput => Cmc * budget x) =
      (fun (x, ε) =>
        let M := max (max (max (sSup (Set.range x.2.2.2.1)) (sSup (Set.range fun v => (x.2.2.2.2.1 v).getD 0)))
          (max (sSup (Set.range fun e => (x.2.2.2.2.2.1 e).getD 0))
            (max (x.2.2.2.2.2.2.1.elim 0 fun q => max q.num.natAbs q.den) x.2.2.2.2.2.2.2.den))) ε.den
        Cmc * K0 * (x.1 + x.2.1 + 1) * (⌊ε⁻¹⌋₊ + 1) ^ 7 * (Nat.log 2 (x.1 + x.2.1 + M + 2) + 1) ^ dTot) := by
    funext ⟨x, ε⟩; dsimp only [budget]; rw [hM_assoc x ε]; ring
  have hprob_eq : (fun x : NativeOptInput => 1 - ((1 / ((x.1.1 + x.1.2.1 + nativeMOpt x + 2 : ℚ)) ^ a : ℚ) : ℝ)) =
      (fun (x, ε) =>
        let M := max (max (max (sSup (Set.range x.2.2.2.1)) (sSup (Set.range fun v => (x.2.2.2.2.1 v).getD 0)))
          (max (sSup (Set.range fun e => (x.2.2.2.2.2.1 e).getD 0))
            (max (x.2.2.2.2.2.2.1.elim 0 fun q => max q.num.natAbs q.den) x.2.2.2.2.2.2.2.den))) ε.den
        1 - 1 / ((x.1 + x.2.1 + M + 2 : ℝ)) ^ a) := by
    funext ⟨x, ε⟩; dsimp only; rw [hM_assoc x ε]; push_cast; rfl
  rw [← htime_eq, ← hprob_eq]
  exact hMC

end Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked
