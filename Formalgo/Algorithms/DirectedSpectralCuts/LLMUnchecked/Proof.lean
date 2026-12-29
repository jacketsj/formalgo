import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.PreCodec
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.WordApplications

set_option linter.all false

/-! # Unchecked proof bridge for `Formalgo.Algorithms.DirectedSpectralCuts`

LLM-generated; not checked by a human.

Connects `tSpectralSolve` and `tDirectedSpectralCut*` (via `preOptProg`, `preCutProg`,
`Certificate.prependList`, `postOptProg`, `postCutProg`, and
`MachineKit.ChannelWord.solvableMonteCarlo_of_certificate`) to all 8 top-level theorems in
`Formalgo.Algorithms.DirectedSpectralCuts.Statement`.
-/

set_option linter.style.longLine false
set_option synthInstance.maxSize 512

namespace Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked

open Formalgo Formalgo.Lib.IR Formalgo.Lib.IR.ChannelCompile
open MachineKit.Portable MachineKit.ChannelWord
open Formalgo.Algorithms.Flow.LLMUnchecked.StreamCodecs
open Formalgo.Algorithms.Flow.LLMUnchecked.ChannelHelpers
open Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Word
open Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Codec
open Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.PreCodec

/-! ## 1. Local copies of `DirectedSpectralCuts.Statement` definitions (definitionally identical) -/

abbrev Cap' := Option ℝ

namespace Cap'
def toReal (c : Cap') : ℝ := c.getD 0
def leReal (x : ℝ) : Cap' → Prop | none => True | some r => x ≤ r
def min : Cap' → Cap' → Cap' | none, b => b | a, none => a | some x, some y => some (Min.min x y)
def lt : Cap' → Cap' → Prop | some x, some y => x < y | some _, none => True | none, _ => False
open Classical in
noncomputable def sum {ι : Type*} (s : Finset ι) (f : ι → Cap') : Cap' :=
  if ∀ i ∈ s, (f i).isSome then some (∑ i ∈ s, (f i).toReal) else none
end Cap'

noncomputable def measure' {n : ℕ} (π : Fin n → ℝ) (S : Set (Fin n)) : ℝ :=
  open Classical in ∑ v : Fin n, if v ∈ S then π v else 0

noncomputable def cutCost' {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (cV : Fin n → Cap') (cE : G.edgeSet → Cap') (S : Set (Fin n)) : ℝ :=
  open Classical in
  ∑ v ∈ Finset.univ.filter (· ∉ S),
    (Cap'.min (cV v)
      (Cap'.sum ((Finset.univ : Finset G.edgeSet).filter fun e =>
        (G.endpoints e).1 ∈ S ∧ (G.endpoints e).2 = v) cE)).toReal

noncomputable def expansion' {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m)) (π : Fin n → ℝ)
    (cV : Fin n → Cap') (cE : G.edgeSet → Cap') (S : Set (Fin n)) : ℝ :=
  min (cutCost' G cV cE S) (cutCost' G cV cE Sᶜ) / min (measure' π S) (measure' π Sᶜ)

noncomputable def balancedExpansion' (α : ℝ) {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (π : Fin n → ℝ) (cV : Fin n → Cap') (cE : G.edgeSet → Cap') : ℝ :=
  sInf { r : ℝ | ∃ S : Set (Fin n), α ≤ measure' π S ∧ α ≤ measure' π Sᶜ ∧
    r = expansion' G π cV cE S }

def outBoundary' {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m)) (S : Set (Fin n)) : Set (Fin n) :=
  {v | v ∉ S ∧ ∃ e : G.edgeSet, (G.endpoints e).1 ∈ S ∧ (G.endpoints e).2 = v}

noncomputable def directedVertexExpansion' {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (π : Fin n → ℝ) (S : Set (Fin n)) : ℝ :=
  min (measure' π (outBoundary' G S)) (measure' π (outBoundary' G Sᶜ)) /
    min (measure' π S) (measure' π Sᶜ)

noncomputable def weightedDeg' {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (ω : G.edgeSet → ℝ) (v : Fin n) : ℝ :=
  open Classical in
  (∑ e : G.edgeSet, if (G.endpoints e).2 = v then ω e else 0) +
    (∑ e : G.edgeSet, if (G.endpoints e).1 = v then ω e else 0)

noncomputable def weightedVol' {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (ω : G.edgeSet → ℝ) (S : Set (Fin n)) : ℝ :=
  open Classical in ∑ v : Fin n, if v ∈ S then weightedDeg' G ω v else 0

noncomputable def directedEdgeConductance' {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (ω : G.edgeSet → ℝ) (S : Set (Fin n)) : ℝ :=
  open Classical in
  min (∑ e : G.edgeSet, if (G.endpoints e).1 ∈ S ∧ (G.endpoints e).2 ∉ S then ω e else 0)
      (∑ e : G.edgeSet, if (G.endpoints e).1 ∉ S ∧ (G.endpoints e).2 ∈ S then ω e else 0) /
    min (weightedVol' G ω S) (weightedVol' G ω Sᶜ)

noncomputable def capRatioMax' {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m)) (π : Fin n → ℝ)
    (cV : Fin n → Cap') (cE : G.edgeSet → Cap') : ℝ :=
  open Classical in
  if h : 0 < n then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun v : Fin n =>
      (Cap'.min (cV v)
        (Cap'.sum ((Finset.univ : Finset G.edgeSet).filter fun e => (G.endpoints e).2 = v) cE)).toReal /
        π v
  else 0

open Classical in
def shadowGraph' {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (cV : Fin n → Cap') (cE : G.edgeSet → Cap') : SimpleGraph (Fin n) where
  Adj u v :=
    u ≠ v ∧
    ((∃ e : G.edgeSet, (G.endpoints e).1 = u ∧ (G.endpoints e).2 = v ∧
        Cap'.lt (cV v) (Cap'.sum ((Finset.univ : Finset G.edgeSet).filter fun e' => (G.endpoints e').2 = v) cE)) ∨
     (∃ e : G.edgeSet, (G.endpoints e).1 = v ∧ (G.endpoints e).2 = u ∧
        Cap'.lt (cV u) (Cap'.sum ((Finset.univ : Finset G.edgeSet).filter fun e' => (G.endpoints e').2 = u) cE)))
  symm := ⟨by rintro u v ⟨hne, h⟩; exact ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨by rintro v ⟨hne, _⟩; exact hne rfl⟩

def ball' {n : ℕ} (Γ : SimpleGraph (Fin n)) (v : Fin n) (r : ℕ) : Set (Fin n) :=
  (fun S => S ∪ {u | ∃ w ∈ S, Γ.Adj w u})^[r] {v}

noncomputable def ballEntropyProfile' {n : ℕ} (π : Fin n → ℝ)
    (Γ : SimpleGraph (Fin n)) : ℝ :=
  sInf { x : ℝ | ∃ r : ℕ, 1 ≤ r ∧
    x = ((∑ v : Fin n, π v * Real.log (measure' π (ball' Γ v r) / π v)) +
          (1 / 2 + Real.log 2) * (r : ℝ)) /
        (∑ i ∈ Finset.Icc 1 r, (1 : ℝ) / (i : ℝ)) }

def IsCirculation' {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (cV : Fin n → Cap') (cE : G.edgeSet → Cap') (x : G.edgeSet → ℝ) : Prop :=
  open Classical in
  (∀ e, 0 ≤ x e) ∧
  (∀ e, Cap'.leReal (x e) (cE e)) ∧
  (∀ v, (∑ e : G.edgeSet, if (G.endpoints e).2 = v then x e else 0) =
        (∑ e : G.edgeSet, if (G.endpoints e).1 = v then x e else 0)) ∧
  (∀ v, Cap'.leReal (∑ e : G.edgeSet, if (G.endpoints e).2 = v then x e else 0) (cV v))

def vecNormSq' {k : ℕ} (u : Fin k → ℝ) : ℝ := ∑ j : Fin k, (u j) ^ 2
def sqDist' {n k : ℕ} (f : Fin n → Fin k → ℝ) (u v : Fin n) : ℝ := ∑ j : Fin k, (f u j - f v j) ^ 2
def normSq' {n k : ℕ} (π : Fin n → ℝ) (f : Fin n → Fin k → ℝ) : ℝ := ∑ v : Fin n, π v * vecNormSq' (f v)
def IsCentred' {n k : ℕ} (π : Fin n → ℝ) (f : Fin n → Fin k → ℝ) : Prop := ∀ j : Fin k, ∑ v : Fin n, π v * f v j = 0
def IsBalanced' {n k : ℕ} (π : Fin n → ℝ) (κ : ℝ) (f : Fin n → Fin k → ℝ) : Prop :=
  IsCentred' π f ∧ normSq' π f = 1 ∧ ∀ v : Fin n, vecNormSq' (f v) ≤ κ

noncomputable def normalizeEmbed' {n k : ℕ} (π : Fin n → ℝ) (f : Fin n → Fin k → ℝ) :
    Fin n → Fin k → ℝ :=
  fun v j => f v j / Real.sqrt (normSq' π f)

noncomputable def embedCost' {n m k : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (cV : Fin n → Cap') (cE : G.edgeSet → Cap') (f : Fin n → Fin k → ℝ) : ℝ :=
  open Classical in
  sSup { r : ℝ | ∃ x, IsCirculation' G cV cE x ∧
    r = ∑ e : G.edgeSet, x e * sqDist' f (G.endpoints e).1 (G.endpoints e).2 }

noncomputable def targetGamma' {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m)) (π : Fin n → ℝ)
    (cV : Fin n → Cap') (cE : G.edgeSet → Cap') (κ : Option ℝ) : ℝ :=
  match κ with
  | none => sInf { r : ℝ | ∃ f : Fin n → Fin n → ℝ,
      IsCentred' π f ∧ normSq' π f = 1 ∧ r = embedCost' G cV cE f }
  | some k => sInf { r : ℝ | ∃ f : Fin n → Fin n → ℝ,
      IsBalanced' π k f ∧ r = embedCost' G cV cE f }

noncomputable def decodeMeasure' {n : ℕ} (piW : Fin n → ℕ) : Fin n → ℝ :=
  fun v => (piW v : ℝ) / (∑ u : Fin n, (piW u : ℝ))

noncomputable def decodeCap' {ι : Type*} (U : ℕ) (c : ι → Option ℕ) : ι → Cap' :=
  fun i => (c i).map fun k => (k : ℝ) / U

noncomputable def effKappa' {n : ℕ} (piW : Fin n → ℕ) (κ : Option (ℕ × ℕ)) : ℝ :=
  match κ with
  | some (num, den) => (num : ℝ) / den
  | none => ∑ v : Fin n, (piW v : ℝ)

/-! ## 2. Exact mathematical bridges (`MultiDigraph` local defs ↔ `DirectedSpectralCuts.Math`) -/

private lemma validCut_hE {n m : ℕ} {G : MultiDigraph (Fin n) (Fin m)}
    {piW : Fin n → ℕ} {cV : Fin n → Option ℕ} {cE : G.edgeSet → Option ℕ}
    {κ : Option (ℕ × ℕ)} {U delta : ℕ} (h : ValidCutProp G piW cV cE κ U delta) :
    G.edgeSet = Set.univ := h.2.1

def edgeEquiv {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m)) (hE : G.edgeSet = Set.univ) :
    Fin m ≃ G.edgeSet where
  toFun e := ⟨e, hE ▸ Set.mem_univ e⟩
  invFun e := e.val
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

private theorem cap_toReal_eq (a : Cap') : Cap'.toReal a = Math.Cap.toReal a := by
  cases a <;> rfl

private theorem cap_min_eq (a b : Cap') : Cap'.min a b = Math.Cap.min a b := by
  cases a <;> cases b <;> rfl

private theorem cap_lt_iff (a b : Cap') : Cap'.lt a b ↔ Math.Cap.lt a b := by
  cases a <;> cases b <;> simp [Cap'.lt, Math.Cap.lt]

private theorem cap_leReal_iff (x : ℝ) (c : Cap') : Cap'.leReal x c ↔ Math.Cap.leReal x c := by
  cases c <;> simp [Cap'.leReal, Math.Cap.leReal]

private theorem cap_sum_equiv {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (hs : ∀ i, i ∈ s₁ ↔ e i ∈ s₂) (f₁ : ι₁ → Cap') (f₂ : ι₂ → Cap') (hf : ∀ i, f₁ i = f₂ (e i)) :
    Cap'.sum s₂ f₂ = Math.Cap.sum s₁ f₁ := by
  classical
  simp only [Cap'.sum, Math.Cap.sum]
  have hall : (∀ j ∈ s₂, (f₂ j).isSome) ↔ (∀ i ∈ s₁, (f₁ i).isSome) := by
    constructor
    · intro h i hi; rw [hf]; exact h (e i) ((hs i).mp hi)
    · intro h j hj; rw [← e.apply_symm_apply j, ← hf]; exact h (e.symm j) ((hs _).mpr (by simpa using hj))
  by_cases h : ∀ i ∈ s₁, (f₁ i).isSome
  · rw [if_pos (hall.mpr h), if_pos h]; congr 1
    refine (Finset.sum_bij (fun i _ => e i) (fun i hi => (hs i).mp hi)
      (fun _ _ _ _ heq => e.injective heq)
      (fun j hj => ⟨e.symm j, (hs _).mpr (by simpa using hj), e.apply_symm_apply j⟩)
      (fun i _ => by rw [hf]; rfl)).symm
  · rw [if_neg (mt hall.mp h), if_neg h]

theorem mkCutData_measure_eq {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (piW : Fin n → ℕ) (cV : Fin n → Option ℕ) (cE : G.edgeSet → Option ℕ)
    (κ : Option (ℕ × ℕ)) (U delta : ℕ) (h : ValidCutProp G piW cV cE κ U delta) :
    ((mkCutData G (validCut_hE h) piW cV cE κ U delta).toMeasure (mkCutData_valid _ _ _ _ _ _ _ h)).weight =
      decodeMeasure' piW := by
  funext v
  unfold DirectedCutData.toMeasure DirectedSpectralData.toMeasure DirectedSpectralData.piTotal
    DirectedCutData.toSpectralData mkCutData decodeMeasure'
  push_cast; rfl

theorem mkCutData_cV_eq {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (piW : Fin n → ℕ) (cV : Fin n → Option ℕ) (cE : G.edgeSet → Option ℕ)
    (κ : Option (ℕ × ℕ)) (U delta : ℕ) (h : ValidCutProp G piW cV cE κ U delta) :
    ((mkCutData G (validCut_hE h) piW cV cE κ U delta).toCapacities (mkCutData_valid _ _ _ _ _ _ _ h)).cV =
      decodeCap' U cV := by
  funext v
  unfold DirectedCutData.toCapacities DirectedSpectralData.toCapacities DirectedCutData.toSpectralData
    mkCutData decodeCap'
  cases hcv : cV v with
  | none => simp [hcv]
  | some k =>
    have hk : 1 ≤ k := (h.2.2.2.2.2.2.2.1 v k hcv).1
    simp [hcv, Nat.ne_of_gt hk]

theorem mkCutData_cE_eq {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (piW : Fin n → ℕ) (cV : Fin n → Option ℕ) (cE : G.edgeSet → Option ℕ)
    (κ : Option (ℕ × ℕ)) (U delta : ℕ) (h : ValidCutProp G piW cV cE κ U delta) (e : Fin m) :
    ((mkCutData G (validCut_hE h) piW cV cE κ U delta).toCapacities (mkCutData_valid _ _ _ _ _ _ _ h)).cE e =
      decodeCap' U cE (edgeEquiv G (validCut_hE h) e) := by
  unfold DirectedCutData.toCapacities DirectedSpectralData.toCapacities DirectedCutData.toSpectralData
    mkCutData decodeCap' edgeEquiv
  cases hce : cE ⟨e, (validCut_hE h) ▸ Set.mem_univ e⟩ with
  | none => simp [hce]
  | some k =>
    have hk : 1 ≤ k := (h.2.2.2.2.2.2.2.2.1 _ k hce).1
    simp [hce, Nat.ne_of_gt hk]

theorem mkCutData_effKappa_eq {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (piW : Fin n → ℕ) (cV : Fin n → Option ℕ) (cE : G.edgeSet → Option ℕ)
    (κ : Option (ℕ × ℕ)) (U delta : ℕ) (h : ValidCutProp G piW cV cE κ U delta) :
    (mkCutData G (validCut_hE h) piW cV cE κ U delta).effKappa = effKappa' piW κ := by
  unfold DirectedCutData.effKappa DirectedCutData.piTotal DirectedCutData.κ mkCutData effKappa'
  rcases κ with _ | ⟨num, den⟩
  · simp
  · obtain ⟨hd1, _, hdn, _, _⟩ := h.2.2.2.2.2.2.2.2.2.2 num den rfl
    have hp1 : num ≠ 0 := by omega
    simp [hp1]

theorem measure'_coe {n : ℕ} (π : Math.ProbMeasure n) (S : Finset (Fin n)) :
    measure' π.weight (S : Set (Fin n)) = π.measure S := by
  classical unfold measure' Math.ProbMeasure.measure; simp only [Finset.mem_coe, ← Finset.sum_filter]
  congr 1; ext v; simp

theorem measure'_compl_coe {n : ℕ} (π : Math.ProbMeasure n) (S : Finset (Fin n)) :
    measure' π.weight (S : Set (Fin n))ᶜ = π.measure Sᶜ := by
  classical
  have : ((S : Set (Fin n))ᶜ) = ((Sᶜ : Finset (Fin n)) : Set (Fin n)) := by ext; simp
  rw [this, measure'_coe]

theorem mkCutData_measure_coe {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (piW : Fin n → ℕ) (cV : Fin n → Option ℕ) (cE : G.edgeSet → Option ℕ)
    (κ : Option (ℕ × ℕ)) (U delta : ℕ) (h : ValidCutProp G piW cV cE κ U delta)
    (S : Finset (Fin n)) :
    measure' (decodeMeasure' piW) (S : Set (Fin n)) =
      ((mkCutData G (validCut_hE h) piW cV cE κ U delta).toMeasure
        (mkCutData_valid _ _ _ _ _ _ _ h)).measure S := by
  have hpi := mkCutData_measure_eq G piW cV cE κ U delta h
  exact (congrFun (congrArg measure' hpi.symm) (S : Set (Fin n))).trans
    (measure'_coe ((mkCutData G (validCut_hE h) piW cV cE κ U delta).toMeasure
      (mkCutData_valid _ _ _ _ _ _ _ h)) S)

theorem mkCutData_measure_compl_coe {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (piW : Fin n → ℕ) (cV : Fin n → Option ℕ) (cE : G.edgeSet → Option ℕ)
    (κ : Option (ℕ × ℕ)) (U delta : ℕ) (h : ValidCutProp G piW cV cE κ U delta)
    (S : Finset (Fin n)) :
    measure' (decodeMeasure' piW) (S : Set (Fin n))ᶜ =
      ((mkCutData G (validCut_hE h) piW cV cE κ U delta).toMeasure
        (mkCutData_valid _ _ _ _ _ _ _ h)).measure Sᶜ := by
  have hpi := mkCutData_measure_eq G piW cV cE κ U delta h
  exact (congrFun (congrArg measure' hpi.symm) (S : Set (Fin n))ᶜ).trans
    (measure'_compl_coe ((mkCutData G (validCut_hE h) piW cV cE κ U delta).toMeasure
      (mkCutData_valid _ _ _ _ _ _ _ h)) S)

private theorem cutCost'_coe {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (piW : Fin n → ℕ) (cV : Fin n → Option ℕ) (cE : G.edgeSet → Option ℕ)
    (κ : Option (ℕ × ℕ)) (U delta : ℕ) (h : ValidCutProp G piW cV cE κ U delta)
    (S : Finset (Fin n)) :
    let d := mkCutData G (validCut_hE h) piW cV cE κ U delta
    let hd := mkCutData_valid _ _ _ _ _ _ _ h
    cutCost' G (decodeCap' U cV) (decodeCap' U cE) (S : Set (Fin n)) =
      Math.cutCost d.toDigraph (d.toCapacities hd) S := by
  classical
  dsimp only
  unfold cutCost' Math.cutCost Math.vertexCutCap
  refine Finset.sum_congr (by ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe]; exact (Finset.mem_compl (s := S) (a := v)).symm) fun v _ => ?_
  have hsum := cap_sum_equiv (edgeEquiv G (validCut_hE h))
    ((mkCutData G (validCut_hE h) piW cV cE κ U delta).toDigraph.arcsTo S v)
    ((Finset.univ : Finset G.edgeSet).filter fun e => (G.endpoints e).1 ∈ (S : Set (Fin n)) ∧ (G.endpoints e).2 = v)
    (fun e => by
      unfold Math.Digraph.arcsTo
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe,
        DirectedCutData.toDigraph, mkCutData, edgeEquiv, Equiv.coe_fn_mk]
      exact Iff.rfl)
    ((mkCutData G (validCut_hE h) piW cV cE κ U delta).toCapacities (mkCutData_valid _ _ _ _ _ _ _ h)).cE
    (decodeCap' U cE) (mkCutData_cE_eq G piW cV cE κ U delta h)
  have hcV := congrFun (mkCutData_cV_eq G piW cV cE κ U delta h) v
  have hmin : Cap'.min (decodeCap' U cV v)
      (Cap'.sum ((Finset.univ : Finset G.edgeSet).filter fun e => (G.endpoints e).1 ∈ (S : Set (Fin n)) ∧ (G.endpoints e).2 = v) (decodeCap' U cE)) =
      Math.Cap.min (((mkCutData G (validCut_hE h) piW cV cE κ U delta).toCapacities (mkCutData_valid _ _ _ _ _ _ _ h)).cV v)
        (Math.Cap.sum ((mkCutData G (validCut_hE h) piW cV cE κ U delta).toDigraph.arcsTo S v)
          ((mkCutData G (validCut_hE h) piW cV cE κ U delta).toCapacities (mkCutData_valid _ _ _ _ _ _ _ h)).cE) := by
    rw [hsum, ← hcV, cap_min_eq]; rfl
  exact (cap_toReal_eq _).trans (congrArg Math.Cap.toReal (by convert hmin))

theorem expansion'_coe {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (piW : Fin n → ℕ) (cV : Fin n → Option ℕ) (cE : G.edgeSet → Option ℕ)
    (κ : Option (ℕ × ℕ)) (U delta : ℕ) (h : ValidCutProp G piW cV cE κ U delta)
    (S : Finset (Fin n)) :
    let d := mkCutData G (validCut_hE h) piW cV cE κ U delta
    let hd := mkCutData_valid _ _ _ _ _ _ _ h
    expansion' G (decodeMeasure' piW) (decodeCap' U cV) (decodeCap' U cE) (S : Set (Fin n)) =
      Math.expansion d.toDigraph (d.toMeasure hd) (d.toCapacities hd) S := by
  classical
  dsimp only
  unfold expansion' Math.expansion
  have hcompl : ((S : Set (Fin n))ᶜ) = ((Sᶜ : Finset (Fin n)) : Set (Fin n)) := by ext; simp
  rw [mkCutData_measure_coe G piW cV cE κ U delta h S,
    mkCutData_measure_compl_coe G piW cV cE κ U delta h S,
    cutCost'_coe G piW cV cE κ U delta h S, hcompl, cutCost'_coe G piW cV cE κ U delta h Sᶜ]
  rfl

theorem balancedExpansion'_eq {n m : ℕ} (α : ℝ) (G : MultiDigraph (Fin n) (Fin m))
    (piW : Fin n → ℕ) (cV : Fin n → Option ℕ) (cE : G.edgeSet → Option ℕ)
    (κ : Option (ℕ × ℕ)) (U delta : ℕ) (h : ValidCutProp G piW cV cE κ U delta) :
    let d := mkCutData G (validCut_hE h) piW cV cE κ U delta
    let hd := mkCutData_valid _ _ _ _ _ _ _ h
    balancedExpansion' α G (decodeMeasure' piW) (decodeCap' U cV) (decodeCap' U cE) =
      Math.balancedExpansion α d.toDigraph (d.toMeasure hd) (d.toCapacities hd) := by
  classical
  dsimp only
  unfold balancedExpansion' Math.balancedExpansion
  congr 1; ext r; simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨S, h1, h2, rfl⟩
    let Sf : Finset (Fin n) := S.toFinite.toFinset
    have hS : (Sf : Set (Fin n)) = S := Set.Finite.coe_toFinset _
    refine ⟨Sf, ?_, ?_, ?_⟩
    · exact (mkCutData_measure_coe G piW cV cE κ U delta h Sf) ▸ (hS.symm ▸ h1)
    · exact (mkCutData_measure_compl_coe G piW cV cE κ U delta h Sf) ▸ (hS.symm ▸ h2)
    · rw [← expansion'_coe G piW cV cE κ U delta h, hS]
  · rintro ⟨S, h1, h2, rfl⟩
    let S' : Finset (Fin n) := S
    exact ⟨(S' : Set (Fin n)),
      by rw [mkCutData_measure_coe G piW cV cE κ U delta h S']; exact h1,
      by rw [mkCutData_measure_compl_coe G piW cV cE κ U delta h S']; exact h2,
      (expansion'_coe G piW cV cE κ U delta h S').symm⟩

theorem capRatioMax'_eq {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (piW : Fin n → ℕ) (cV : Fin n → Option ℕ) (cE : G.edgeSet → Option ℕ)
    (κ : Option (ℕ × ℕ)) (U delta : ℕ) (h : ValidCutProp G piW cV cE κ U delta) :
    let d := mkCutData G (validCut_hE h) piW cV cE κ U delta
    let hd := mkCutData_valid _ _ _ _ _ _ _ h
    capRatioMax' G (decodeMeasure' piW) (decodeCap' U cV) (decodeCap' U cE) =
      Math.capRatioMax d.toDigraph (d.toMeasure hd) (d.toCapacities hd) := by
  classical
  dsimp only
  have hn0 : 0 < n := by have := h.2.2.1; omega
  unfold capRatioMax' Math.capRatioMax Math.bCap
  rw [dif_pos hn0]
  refine Finset.sup'_congr _ rfl fun v _ => ?_
  have hsum := cap_sum_equiv (edgeEquiv G (validCut_hE h))
    ((mkCutData G (validCut_hE h) piW cV cE κ U delta).toDigraph.inArcs v)
    ((Finset.univ : Finset G.edgeSet).filter fun e => (G.endpoints e).2 = v)
    (fun e => by simp [Math.Digraph.inArcs, DirectedCutData.toDigraph, mkCutData, edgeEquiv])
    ((mkCutData G (validCut_hE h) piW cV cE κ U delta).toCapacities (mkCutData_valid _ _ _ _ _ _ _ h)).cE
    (decodeCap' U cE) (mkCutData_cE_eq G piW cV cE κ U delta h)
  have hcV := congrFun (mkCutData_cV_eq G piW cV cE κ U delta h) v
  have hpi := congrFun (mkCutData_measure_eq G piW cV cE κ U delta h) v
  have hmin : Cap'.min (decodeCap' U cV v)
      (Cap'.sum ((Finset.univ : Finset G.edgeSet).filter fun e => (G.endpoints e).2 = v) (decodeCap' U cE)) =
      Math.Cap.min (((mkCutData G (validCut_hE h) piW cV cE κ U delta).toCapacities (mkCutData_valid _ _ _ _ _ _ _ h)).cV v)
        (Math.Cap.sum ((mkCutData G (validCut_hE h) piW cV cE κ U delta).toDigraph.inArcs v)
          ((mkCutData G (validCut_hE h) piW cV cE κ U delta).toCapacities (mkCutData_valid _ _ _ _ _ _ _ h)).cE) := by
    rw [hsum, ← hcV, cap_min_eq]; rfl
  exact congrArg₂ (· / ·) ((cap_toReal_eq _).trans (congrArg Math.Cap.toReal hmin)) hpi.symm

theorem shadowGraph'_eq {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (piW : Fin n → ℕ) (cV : Fin n → Option ℕ) (cE : G.edgeSet → Option ℕ)
    (κ : Option (ℕ × ℕ)) (U delta : ℕ) (h : ValidCutProp G piW cV cE κ U delta) :
    let d := mkCutData G (validCut_hE h) piW cV cE κ U delta
    let hd := mkCutData_valid _ _ _ _ _ _ _ h
    shadowGraph' G (decodeCap' U cV) (decodeCap' U cE) =
      Math.shadowGraph d.toDigraph (d.toCapacities hd) := by
  classical
  dsimp only
  ext u v
  simp only [shadowGraph', Math.shadowGraph, SimpleGraph.fromRel_adj, Math.bottleneckSet,
    Finset.mem_filter, Finset.mem_univ, true_and]
  have hbtl : ∀ w : Fin n,
      Cap'.lt (decodeCap' U cV w) (Cap'.sum ((Finset.univ : Finset G.edgeSet).filter fun e' => (G.endpoints e').2 = w) (decodeCap' U cE)) ↔
      Math.Cap.lt (((mkCutData G (validCut_hE h) piW cV cE κ U delta).toCapacities (mkCutData_valid _ _ _ _ _ _ _ h)).cV w)
        (Math.Cap.sum ((mkCutData G (validCut_hE h) piW cV cE κ U delta).toDigraph.inArcs w)
          ((mkCutData G (validCut_hE h) piW cV cE κ U delta).toCapacities (mkCutData_valid _ _ _ _ _ _ _ h)).cE) := fun w => by
    have hsum := cap_sum_equiv (edgeEquiv G (validCut_hE h))
      ((mkCutData G (validCut_hE h) piW cV cE κ U delta).toDigraph.inArcs w)
      ((Finset.univ : Finset G.edgeSet).filter fun e' => (G.endpoints e').2 = w)
      (fun e => by simp [Math.Digraph.inArcs, DirectedCutData.toDigraph, mkCutData, edgeEquiv])
      ((mkCutData G (validCut_hE h) piW cV cE κ U delta).toCapacities (mkCutData_valid _ _ _ _ _ _ _ h)).cE
      (decodeCap' U cE) (mkCutData_cE_eq G piW cV cE κ U delta h)
    have hcV := congrFun (mkCutData_cV_eq G piW cV cE κ U delta h) w
    rw [hsum, ← hcV, cap_lt_iff]; rfl
  constructor
  · rintro ⟨hne, (⟨e, h1, h2, hlt⟩ | ⟨e, h1, h2, hlt⟩)⟩
    · exact ⟨hne, Or.inl ⟨e.val, by simpa [mkCutData, DirectedCutData.toDigraph] using h1,
        by simpa [mkCutData, DirectedCutData.toDigraph] using h2, (hbtl v).mp hlt⟩⟩
    · exact ⟨hne, Or.inr ⟨e.val, by simpa [mkCutData, DirectedCutData.toDigraph] using h1,
        by simpa [mkCutData, DirectedCutData.toDigraph] using h2, (hbtl u).mp hlt⟩⟩
  · rintro ⟨hne, (⟨e, h1, h2, hlt⟩ | ⟨e, h1, h2, hlt⟩)⟩
    · exact ⟨hne, Or.inl ⟨edgeEquiv G (validCut_hE h) e, h1, h2, (hbtl v).mpr hlt⟩⟩
    · exact ⟨hne, Or.inr ⟨edgeEquiv G (validCut_hE h) e, h1, h2, (hbtl u).mpr hlt⟩⟩

private theorem ball'_eq {n : ℕ} (Γ : SimpleGraph (Fin n)) (v : Fin n) :
    ∀ r : ℕ, ball' Γ v r = (Math.ball Γ v r : Set (Fin n))
  | 0 => by classical ext u; simp [ball', Math.ball]
  | r + 1 => by
    classical
    ext u
    have hstep : ball' Γ v (r + 1) = ball' Γ v r ∪ {u | ∃ w ∈ ball' Γ v r, Γ.Adj w u} :=
      Function.iterate_succ_apply' (fun S : Set (Fin n) => S ∪ {u | ∃ w ∈ S, Γ.Adj w u}) r {v}
    rw [hstep]
    simp only [Math.ball, ball'_eq Γ v r, Set.mem_union, Set.mem_setOf_eq,
      Finset.coe_union, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]

theorem ballEntropyProfile'_eq {n : ℕ} (π : Math.ProbMeasure n) (Γ : SimpleGraph (Fin n)) :
    ballEntropyProfile' π.weight Γ = Math.ballEntropyProfile π Γ := by
  classical
  unfold ballEntropyProfile' Math.ballEntropyProfile Math.profileTerm Math.ballEntropy Math.harmonicNum
  congr 1; ext x; simp only [Set.mem_setOf_eq, ball'_eq, measure'_coe]

theorem embedCost'_eq {n m k : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (piW : Fin n → ℕ) (cV : Fin n → Option ℕ) (cE : G.edgeSet → Option ℕ)
    (κ : Option (ℕ × ℕ)) (U delta : ℕ) (h : ValidCutProp G piW cV cE κ U delta)
    (f : Fin n → Fin k → ℝ) :
    let d := mkCutData G (validCut_hE h) piW cV cE κ U delta
    let hd := mkCutData_valid _ _ _ _ _ _ _ h
    embedCost' G (decodeCap' U cV) (decodeCap' U cE) f =
      Math.embedCost d.toDigraph (d.toCapacities hd) f := by
  classical
  dsimp only
  let eqv := edgeEquiv G (validCut_hE h)
  have hcV_eq := mkCutData_cV_eq G piW cV cE κ U delta h
  have hcE_eq := mkCutData_cE_eq G piW cV cE κ U delta h
  unfold embedCost' Math.embedCost Math.circCost
  congr 1; ext r; simp only [Set.mem_setOf_eq]
  have hsumE : ∀ (g : G.edgeSet → ℝ),
      ∑ e : G.edgeSet, g e = ∑ e : Fin m, g (eqv e) := fun g =>
    (Fintype.sum_equiv eqv (fun e => g (eqv e)) g (fun _ => rfl)).symm
  have hIn : ∀ (y : Fin m → ℝ) (v : Fin n),
      Math.Digraph.inFlow (mkCutData G (validCut_hE h) piW cV cE κ U delta).toDigraph y v =
      ∑ e : Fin m, if (G.endpoints (eqv e)).2 = v then y e else 0 := fun y v => by
    unfold Math.Digraph.inFlow Math.Digraph.inArcs
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_; rfl
  have hOut : ∀ (y : Fin m → ℝ) (v : Fin n),
      Math.Digraph.outFlow (mkCutData G (validCut_hE h) piW cV cE κ U delta).toDigraph y v =
      ∑ e : Fin m, if (G.endpoints (eqv e)).1 = v then y e else 0 := fun y v => by
    unfold Math.Digraph.outFlow Math.Digraph.outArcs
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_; rfl
  constructor
  · rintro ⟨x, ⟨hnn, hcE, hbal, hcV⟩, rfl⟩
    refine ⟨fun e => x (eqv e), ⟨fun e => hnn (eqv e), ?_, ?_, ?_⟩, ?_⟩
    · intro e; rw [hcE_eq e]; exact (cap_leReal_iff _ _).mp (hcE (eqv e))
    · intro v
      rw [hIn, hOut]
      have h1 := hbal v
      rwa [hsumE (fun e => if (G.endpoints e).2 = v then x e else 0),
           hsumE (fun e => if (G.endpoints e).1 = v then x e else 0)] at h1
    · intro v
      rw [congrFun hcV_eq v, hIn]
      have h1 := (cap_leReal_iff _ _).mp (hcV v)
      rwa [hsumE (fun e => if (G.endpoints e).2 = v then x e else 0)] at h1
    · rw [hsumE (fun e => x e * sqDist' f (G.endpoints e).1 (G.endpoints e).2)]; rfl
  · rintro ⟨x, ⟨hnn, hcE, hbal, hcV⟩, rfl⟩
    refine ⟨fun e => x e.val, ⟨fun e => hnn e.val, ?_, ?_, ?_⟩, ?_⟩
    · intro e
      have h1 := hcE e.val
      rw [hcE_eq e.val] at h1
      have heq : eqv e.val = e := Subtype.ext rfl
      rw [heq] at h1; exact (cap_leReal_iff _ _).mpr h1
    · intro v
      rw [hsumE (fun e => if (G.endpoints e).2 = v then x e.val else 0),
          hsumE (fun e => if (G.endpoints e).1 = v then x e.val else 0)]
      have h1 := hbal v
      rwa [hIn, hOut] at h1
    · intro v
      rw [hsumE (fun e => if (G.endpoints e).2 = v then x e.val else 0)]
      have h1 := hcV v
      rw [congrFun hcV_eq v, hIn] at h1
      exact (cap_leReal_iff _ _).mpr h1
    · rw [hsumE (fun e => x e.val * sqDist' f (G.endpoints e).1 (G.endpoints e).2)]; rfl

theorem targetGamma'_eq {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (piW : Fin n → ℕ) (cV : Fin n → Option ℕ) (cE : G.edgeSet → Option ℕ)
    (κ : Option (ℕ × ℕ)) (U delta : ℕ) (h : ValidCutProp G piW cV cE κ U delta) :
    let d := mkCutData G (validCut_hE h) piW cV cE κ U delta
    let hd := mkCutData_valid _ _ _ _ _ _ _ h
    targetGamma' G (decodeMeasure' piW) (decodeCap' U cV) (decodeCap' U cE)
        (κ.map fun p => (p.1 : ℝ) / p.2) = d.targetGamma hd := by
  intro d hd
  have hpi := mkCutData_measure_eq G piW cV cE κ U delta h
  unfold targetGamma' DirectedCutData.targetGamma
  cases hκ : κ with
  | none =>
    simp only [Option.map_none, d, mkCutData, hκ, ↓reduceIte]
    unfold Math.gammaInfty
    congr 1; ext r; simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨f, h1, h2, rfl⟩
      exact ⟨f, ⟨by rwa [← hpi] at h1, by rwa [← hpi] at h2⟩, embedCost'_eq G piW cV cE κ U delta h f⟩
    · rintro ⟨f, ⟨h1, h2⟩, rfl⟩
      exact ⟨f, by rwa [← hpi], by rwa [← hpi], (embedCost'_eq G piW cV cE κ U delta h f).symm⟩
  | some p =>
    obtain ⟨hd1, _, hdn, _, _⟩ := h.2.2.2.2.2.2.2.2.2.2 p.1 p.2 hκ
    have hp1 : p.1 ≠ 0 := by omega
    simp only [Option.map_some, d, mkCutData, hκ, hp1, ↓reduceIte]
    unfold Math.gammaKappa
    congr 1; ext r; simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨f, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨f, ⟨⟨by rwa [← hpi] at h1, by rwa [← hpi] at h2⟩, h3⟩,
        embedCost'_eq G piW cV cE κ U delta h f⟩
    · rintro ⟨f, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      exact ⟨f, ⟨by rwa [← hpi], by rwa [← hpi], h3⟩, (embedCost'_eq G piW cV cE κ U delta h f).symm⟩

private theorem outBoundary'_coe {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m)) (hE : G.edgeSet = Set.univ)
    (piW : Fin n → ℕ) (cV : Fin n → Option ℕ) (cE : G.edgeSet → Option ℕ)
    (κ : Option (ℕ × ℕ)) (U delta : ℕ) (S : Finset (Fin n)) :
    outBoundary' G (S : Set (Fin n)) =
      (((mkCutData G hE piW cV cE κ U delta).toDigraph.outBoundary S) :
        Set (Fin (mkCutData G hE piW cV cE κ U delta).n)) := by
  classical
  ext v
  change v ∈ outBoundary' G (S : Set (Fin n)) ↔
    v ∈ (Sᶜ : Finset (Fin n)).filter (fun w : Fin n =>
      ∃ e : Fin m, (G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩).1 ∈ S ∧ (G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩).2 = w)
  simp only [outBoundary', Finset.mem_filter, Finset.mem_compl, Finset.mem_coe, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hv, e, h1, h2⟩; exact ⟨hv, e.val, h1, h2⟩
  · rintro ⟨hv, e, h1, h2⟩; exact ⟨hv, edgeEquiv G hE e, h1, h2⟩

theorem directedVertexExpansion'_coe {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (piW : Fin n → ℕ) (cV : Fin n → Option ℕ) (cE : G.edgeSet → Option ℕ)
    (κ : Option (ℕ × ℕ)) (U delta : ℕ) (h : ValidCutProp G piW cV cE κ U delta)
    (S : Finset (Fin n)) :
    let d := mkCutData G (validCut_hE h) piW cV cE κ U delta
    let hd := mkCutData_valid _ _ _ _ _ _ _ h
    directedVertexExpansion' G (decodeMeasure' piW) (S : Set (Fin n)) =
      Math.directedVertexExpansion d.toDigraph (d.toMeasure hd) S := by
  classical
  dsimp only
  have hcompl : ((S : Set (Fin n))ᶜ) = ((Sᶜ : Finset (Fin n)) : Set (Fin n)) := by ext; simp
  unfold directedVertexExpansion' Math.directedVertexExpansion
  have h1 : measure' (decodeMeasure' piW) (outBoundary' G (S : Set (Fin n))) =
      ((mkCutData G (validCut_hE h) piW cV cE κ U delta).toMeasure (mkCutData_valid _ _ _ _ _ _ _ h)).measure
        ((mkCutData G (validCut_hE h) piW cV cE κ U delta).toDigraph.outBoundary S) := by
    rw [outBoundary'_coe G (validCut_hE h) piW cV cE κ U delta S]
    exact mkCutData_measure_coe G piW cV cE κ U delta h _
  have h2 : measure' (decodeMeasure' piW) (outBoundary' G (S : Set (Fin n))ᶜ) =
      ((mkCutData G (validCut_hE h) piW cV cE κ U delta).toMeasure (mkCutData_valid _ _ _ _ _ _ _ h)).measure
        ((mkCutData G (validCut_hE h) piW cV cE κ U delta).toDigraph.outBoundary Sᶜ) := by
    rw [hcompl, outBoundary'_coe G (validCut_hE h) piW cV cE κ U delta Sᶜ]
    exact mkCutData_measure_coe G piW cV cE κ U delta h _
  have h3 := mkCutData_measure_coe G piW cV cE κ U delta h S
  have h4 := mkCutData_measure_compl_coe G piW cV cE κ U delta h S
  exact congrArg₂ (· / ·) (congrArg₂ min h1 h2) (congrArg₂ min h3 h4)

theorem weightedDeg'_eq {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m)) (hE : G.edgeSet = Set.univ)
    (piW : Fin n → ℕ) (cV : Fin n → Option ℕ) (cE : G.edgeSet → Option ℕ)
    (κ : Option (ℕ × ℕ)) (U delta : ℕ) (ω : G.edgeSet → ℝ) (v : Fin n) :
    let d := mkCutData G hE piW cV cE κ U delta
    weightedDeg' G ω v = Math.weightedDeg d.toDigraph (fun e => ω (edgeEquiv G hE e)) v := by
  classical
  intro d
  unfold weightedDeg' Math.weightedDeg Math.Digraph.inArcs Math.Digraph.outArcs
  rw [Finset.sum_filter, Finset.sum_filter,
    ← Fintype.sum_equiv (edgeEquiv G hE) _ _ (fun _ => rfl),
    ← Fintype.sum_equiv (edgeEquiv G hE) _ _ (fun _ => rfl)]; rfl

theorem weightedVol'_coe {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m)) (hE : G.edgeSet = Set.univ)
    (piW : Fin n → ℕ) (cV : Fin n → Option ℕ) (cE : G.edgeSet → Option ℕ)
    (κ : Option (ℕ × ℕ)) (U delta : ℕ) (ω : G.edgeSet → ℝ) (S : Finset (Fin n)) :
    let d := mkCutData G hE piW cV cE κ U delta
    weightedVol' G ω (S : Set (Fin n)) = Math.weightedVol d.toDigraph (fun e => ω (edgeEquiv G hE e)) S := by
  classical
  intro d
  unfold weightedVol' Math.weightedVol
  simp only [Finset.mem_coe, ← Finset.sum_filter]
  refine Finset.sum_congr (by ext v; simp) fun v _ => ?_
  exact weightedDeg'_eq G hE piW cV cE κ U delta ω v

theorem directedEdgeConductance'_coe {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (hE : G.edgeSet = Set.univ) (piW : Fin n → ℕ) (cV : Fin n → Option ℕ) (cE : G.edgeSet → Option ℕ)
    (κ : Option (ℕ × ℕ)) (U delta : ℕ) (ω : G.edgeSet → ℝ) (S : Finset (Fin n)) :
    let d := mkCutData G hE piW cV cE κ U delta
    directedEdgeConductance' G ω (S : Set (Fin n)) =
      Math.directedEdgeConductance d.toDigraph (fun e => ω (edgeEquiv G hE e)) S := by
  classical
  intro d
  have hcompl : ((S : Set (Fin n))ᶜ) = ((Sᶜ : Finset (Fin n)) : Set (Fin n)) := by ext; simp
  unfold directedEdgeConductance' Math.directedEdgeConductance Math.Digraph.arcsBetween
  rw [Finset.sum_filter, Finset.sum_filter,
    ← Fintype.sum_equiv (edgeEquiv G hE) _ _ (fun _ => rfl),
    ← Fintype.sum_equiv (edgeEquiv G hE) _ _ (fun _ => rfl),
    weightedVol'_coe G hE piW cV cE κ U delta ω S, hcompl,
    weightedVol'_coe G hE piW cV cE κ U delta ω Sᶜ]
  congr 1; congr 1
  · refine Finset.sum_congr rfl fun e _ => ?_
    exact ite_congr
      (propext (and_congr Iff.rfl (Finset.mem_compl (s := S) (a := (G.endpoints (edgeEquiv G hE e)).2)).symm))
      (fun _ => rfl) (fun _ => rfl)
  · refine Finset.sum_congr rfl fun e _ => ?_
    exact ite_congr
      (propext (and_congr (Finset.mem_compl (s := S) (a := (G.endpoints (edgeEquiv G hE e)).1)).symm Iff.rfl))
      (fun _ => rfl) (fun _ => rfl)

/-! ## 3. Shared input-length and `logInputSize` bounds for `PubCutInput` and `PubOptInput` -/

private theorem flat_len_le {ι : Type*} (l : List ι) (f : ι → List ℕ) (hf : ∀ i, (f i).length ≤ 2) :
    (l.map f).flatten.length ≤ 2 * l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    have := hf a; omega

private theorem flat_ofFn_len_le {n : ℕ} (f : Fin n → List ℕ) (hf : ∀ i, (f i).length ≤ 2) :
    (List.ofFn f).flatten.length ≤ 2 * n := by
  have := flat_len_le (List.ofFn id) f hf
  simpa [List.map_ofFn, Function.comp_def] using this

private theorem code_pubCutInput_length_le (x : PubCutInput) :
    (Code.encode (Value := ℕ) x).length ≤ 6 * x.1 + 6 * x.2.1 + 16 := by
  classical
  rcases x with ⟨n, m, G, piW, cV, cE, κ, U, delta⟩
  have hcx := code_pubCutInput ⟨n, m, G, piW, cV, cE, κ, U, delta⟩
  dsimp only at hcx; rw [hcx]
  have hv : G.vertexSet.toFinite.toFinset.card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have he : G.edgeSet.toFinite.toFinset.card ≤ m := (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  have hcardSub : (Set.finite_univ.toFinset : Finset G.edgeSet).sort.length = G.edgeSet.toFinite.toFinset.card := by
    rw [Finset.length_sort]
    refine Finset.card_bij (fun e _ => e.1) (fun e _ => (Set.Finite.mem_toFinset _).mpr e.2)
      (fun _ _ _ _ h => Subtype.ext h) (fun e he => ⟨⟨e, (Set.Finite.mem_toFinset _).mp he⟩, by simp, rfl⟩)
  have hep : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      let p := G.endpoints e; [p.1.val, p.2.val]).flatten.length = 2 * G.edgeSet.toFinite.toFinset.card := by
    have haux : ∀ l : List G.edgeSet, (l.map fun e => let p := G.endpoints e; [p.1.val, p.2.val]).flatten.length = 2 * l.length := by
      intro l; induction l with | nil => simp | cons _ _ ih => simp [ih]; omega
    rw [haux, hcardSub]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
    Finset.length_sort, List.length_ofFn, hep]
  have hbound : ∀ a b c d e : ℕ, a ≤ n → b ≤ m → c ≤ 2 * n → d ≤ 2 * m → e ≤ 3 →
      0 + 1 + 1 + (a + 1) + (b + 1) + (2 * b + 1) + (n + 1) + (c + 1) + (d + 1) + e + (0 + 1 + 1) ≤
        6 * n + 6 * m + 16 := by omega
  exact hbound _ _ _ _ _ hv he
    (flat_ofFn_len_le _ fun v => by cases cV v <;> simp)
    ((flat_len_le _ _ fun e => by cases cE e <;> simp).trans (by rw [hcardSub]; omega))
    (by cases κ <;> simp)

private theorem code_pubOptInput_length_le (x : PubOptInput) :
    (Code.encode (Value := ℕ) x).length ≤ 6 * x.1 + 6 * x.2.1 + 17 := by
  classical
  rcases x with ⟨n, m, G, piW, cV, cE, κ, U, eps, delta⟩
  have hcx := code_pubOptInput ⟨n, m, G, piW, cV, cE, κ, U, eps, delta⟩
  dsimp only at hcx; rw [hcx]
  have hv : G.vertexSet.toFinite.toFinset.card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have he : G.edgeSet.toFinite.toFinset.card ≤ m := (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  have hcardSub : (Set.finite_univ.toFinset : Finset G.edgeSet).sort.length = G.edgeSet.toFinite.toFinset.card := by
    rw [Finset.length_sort]
    refine Finset.card_bij (fun e _ => e.1) (fun e _ => (Set.Finite.mem_toFinset _).mpr e.2)
      (fun _ _ _ _ h => Subtype.ext h) (fun e he => ⟨⟨e, (Set.Finite.mem_toFinset _).mp he⟩, by simp, rfl⟩)
  have hep : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      let p := G.endpoints e; [p.1.val, p.2.val]).flatten.length = 2 * G.edgeSet.toFinite.toFinset.card := by
    have haux : ∀ l : List G.edgeSet, (l.map fun e => let p := G.endpoints e; [p.1.val, p.2.val]).flatten.length = 2 * l.length := by
      intro l; induction l with | nil => simp | cons _ _ ih => simp [ih]; omega
    rw [haux, hcardSub]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
    Finset.length_sort, List.length_ofFn, hep]
  have hbound : ∀ a b c d e : ℕ, a ≤ n → b ≤ m → c ≤ 2 * n → d ≤ 2 * m → e ≤ 3 →
      0 + 1 + 1 + (a + 1) + (b + 1) + (2 * b + 1) + (n + 1) + (c + 1) + (d + 1) + e + (0 + 1 + 1 + 1) ≤
        6 * n + 6 * m + 17 := by omega
  exact hbound _ _ _ _ _ hv he
    (flat_ofFn_len_le _ fun v => by cases cV v <;> simp)
    ((flat_len_le _ _ fun e => by cases cE e <;> simp).trans (by rw [hcardSub]; omega))
    (by cases κ <;> simp)

private theorem validCut_inputMetric_le (x : PubCutInput) (hval : isValidCut x = true) :
    inputMetric x ≤ 8 * (x.1 + x.2.1 + x.2.2.2.2.2.2.2.1 + 2) ^ 2 := by
  classical
  rcases x with ⟨n, m, G, piW, cV, cE, κ, U, delta⟩
  have hvp : ValidCutProp G piW cV cE κ U delta := by simpa [isValidCut] using hval
  obtain ⟨_, _, hn2, hU1, _, hdU, hpi, hcV, hcE, _, hkap⟩ := hvp
  set S := n + m + U + 2
  have hS1 : 2 ≤ S := by omega
  have hS_sq : S ≤ S ^ 2 := by rw [sq]; nlinarith
  have hlen := code_pubCutInput_length_le ⟨n, m, G, piW, cV, cE, κ, U, delta⟩
  refine inputMetric_le_of_bounds _ (by dsimp only at hlen; omega) ?_
  intro w hw
  have hcx := code_pubCutInput ⟨n, m, G, piW, cV, cE, κ, U, delta⟩
  dsimp only at hcx; rw [hcx] at hw
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatten, List.mem_ofFn] at hw
  have hU2 : U ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hvC : G.vertexSet.toFinite.toFinset.card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have heC : G.edgeSet.toFinite.toFinset.card ≤ m := (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  rcases hw with ((((((((rfl | rfl) | (rfl | ⟨v, _, rfl⟩)) | (rfl | ⟨e, _, rfl⟩)) |
      (rfl | ⟨l, ⟨e, _, rfl⟩, hl⟩)) | (rfl | ⟨v, rfl⟩)) | (rfl | ⟨l, ⟨v, rfl⟩, hl⟩)) |
      (rfl | ⟨l, ⟨e, _, rfl⟩, hl⟩)) | hk) | (rfl | rfl)
  · omega
  · omega
  · simp only [List.length_map, Finset.length_sort]; omega
  · have := v.isLt; omega
  · simp only [List.length_map, Finset.length_sort]; omega
  · have := e.isLt; omega
  · omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · have := (G.endpoints e).1.isLt; omega
    · have := (G.endpoints e).2.isLt; omega
  · omega
  · have := (hpi v).2; omega
  · omega
  · cases hcv : cV v with
    | none => simp [hcv] at hl; omega
    | some k =>
      simp [hcv] at hl
      rcases hl with rfl | hwk
      · omega
      · subst hwk; have := (hcV v _ hcv).2; omega
  · omega
  · cases hce : cE e with
    | none => simp [hce] at hl; omega
    | some k =>
      simp [hce] at hl
      rcases hl with rfl | hwk
      · omega
      · subst hwk; have := (hcE e _ hce).2; omega
  · cases hκ : κ with
    | none => simp [hκ] at hk; omega
    | some p =>
      obtain ⟨_, hdU', _, hnU2', _⟩ := hkap p.1 p.2 hκ
      simp [hκ] at hk; rcases hk with rfl | rfl | rfl <;> omega
  · omega
  · omega

private theorem validOpt_inputMetric_le (x : PubOptInput) (hval : isValidOpt x = true) :
    inputMetric x ≤ 8 * (x.1 + x.2.1 + x.2.2.2.2.2.2.2.1 + 2) ^ 2 := by
  classical
  rcases x with ⟨n, m, G, piW, cV, cE, κ, U, eps, delta⟩
  have hvp : ValidCutProp G piW cV cE κ U delta ∧ 1 ≤ eps ∧ eps ≤ U := by simpa [isValidOpt] using hval
  obtain ⟨⟨_, _, hn2, hU1, _, hdU, hpi, hcV, hcE, _, hkap⟩, _, heU⟩ := hvp
  set S := n + m + U + 2
  have hS_sq : S ≤ S ^ 2 := by rw [sq]; nlinarith
  have hlen := code_pubOptInput_length_le ⟨n, m, G, piW, cV, cE, κ, U, eps, delta⟩
  refine inputMetric_le_of_bounds _ (by dsimp only at hlen; omega) ?_
  intro w hw
  have hcx := code_pubOptInput ⟨n, m, G, piW, cV, cE, κ, U, eps, delta⟩
  dsimp only at hcx; rw [hcx] at hw
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatten, List.mem_ofFn] at hw
  have hU2 : U ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hvC : G.vertexSet.toFinite.toFinset.card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have heC : G.edgeSet.toFinite.toFinset.card ≤ m := (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  rcases hw with ((((((((rfl | rfl) | (rfl | ⟨v, _, rfl⟩)) | (rfl | ⟨e, _, rfl⟩)) |
      (rfl | ⟨l, ⟨e, _, rfl⟩, hl⟩)) | (rfl | ⟨v, rfl⟩)) | (rfl | ⟨l, ⟨v, rfl⟩, hl⟩)) |
      (rfl | ⟨l, ⟨e, _, rfl⟩, hl⟩)) | hk) | (rfl | rfl | rfl)
  · omega
  · omega
  · simp only [List.length_map, Finset.length_sort]; omega
  · have := v.isLt; omega
  · simp only [List.length_map, Finset.length_sort]; omega
  · have := e.isLt; omega
  · omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · have := (G.endpoints e).1.isLt; omega
    · have := (G.endpoints e).2.isLt; omega
  · omega
  · have := (hpi v).2; omega
  · omega
  · cases hcv : cV v with
    | none => simp [hcv] at hl; omega
    | some k =>
      simp [hcv] at hl
      rcases hl with rfl | hwk
      · omega
      · subst hwk; have := (hcV v _ hcv).2; omega
  · omega
  · cases hce : cE e with
    | none => simp [hce] at hl; omega
    | some k =>
      simp [hce] at hl
      rcases hl with rfl | hwk
      · omega
      · subst hwk; have := (hcE e _ hce).2; omega
  · cases hκ : κ with
    | none => simp [hκ] at hk; omega
    | some p =>
      obtain ⟨_, hdU', _, hnU2', _⟩ := hkap p.1 p.2 hκ
      simp [hκ] at hk; rcases hk with rfl | rfl | rfl <;> omega
  · omega
  · omega
  · omega

theorem logInputSize_le_of_sq {A : Type*} [Code A ℕ] (x : A) (S : ℕ)
    (hS : 2 ≤ S) (hm : inputMetric x ≤ 8 * S ^ 2) :
    TDMachine.logInputSize x ≤ 6 * (Nat.log 2 S + 1) := by
  change Nat.log 2 (inputMetric x) + 1 ≤ 6 * (Nat.log 2 S + 1)
  have hlt : S < 2 ^ (Nat.log 2 S + 1) := Nat.lt_pow_succ_log_self (by decide) S
  have hsq : S ^ 2 < 2 ^ (2 * (Nat.log 2 S + 1)) := by
    rw [Nat.mul_comm 2, Nat.pow_mul, sq, sq]; exact Nat.mul_lt_mul'' hlt hlt
  have him_lt : inputMetric x < 2 ^ (2 * (Nat.log 2 S + 1) + 3) := by
    calc inputMetric x ≤ 8 * S ^ 2 := hm
      _ < 8 * 2 ^ (2 * (Nat.log 2 S + 1)) := Nat.mul_lt_mul_of_pos_left hsq (by decide)
      _ = 2 ^ (2 * (Nat.log 2 S + 1) + 3) := by
          rw [show (8 : ℕ) = 2 ^ 3 by decide, ← Nat.pow_add]; congr 1; omega
  by_cases h0 : inputMetric x = 0
  · rw [h0]; simp; omega
  · have hlg := (Nat.log_lt_iff_lt_pow (by decide) h0).mpr him_lt
    omega

/-! ## 4. Shared `SolvableMonteCarlo` bridge for all 7 directed cut theorems -/

theorem cert_output_poly {In Out : Type} [Code In ℕ] [Code Out ℕ]
    {p : Prog} {f : In → Out} {B : In → ℕ}
    (c : Certificate p ⟨fun z y => y = f z⟩ B) :
    ∃ C d : ℕ, ∀ z : In, inputMetric (f z) ≤ C * (inputMetric z + 2) ^ d := by
  obtain ⟨W, T, _, _, ⟨C, d, hpoly⟩, hreal, _⟩ := c.proof
  refine ⟨C, d, fun z => ?_⟩
  obtain ⟨y, st, k, hex, hk, _, hout, rfl⟩ := hreal z
  have hlen : (Code.encode (Value := ℕ) (f z)).length ≤ T z := by
    have h1 := hex.outStream_le; rw [hout] at h1; simp only [List.length_nil, Nat.zero_add] at h1
    exact h1.trans hk
  have hvals : ∀ v ∈ Code.encode (Value := ℕ) (f z), v ≤ W z := fun v hv =>
    Nat.le_of_lt (hex.outputBound (by simp) v (hout ▸ hv))
  exact (inputMetric_le_of_bounds (f z) (by omega) (fun v hv => (hvals v hv).trans (by omega))).trans (hpoly z)

private theorem solvable_directedCut_of_accepts
    {accepts : DirectedCutInput → BlockConvexFlow.Word.Output → Prop}
    {pubSpec : IOSpec PubCutInput PubCutOutput} {a : ℕ}
    (hsolMC : SolvesNearLinearMC DirectedCutInput accepts a)
    (hbridge : ∀ (x : PubCutInput) (out : InnerOut),
      isValidCut x = true → out.1 = 1 → accepts (cutInputOf x) out →
      pubSpec.valid x (postCutOut (cutMetaOf x, out)))
    (hinv : ∀ (x : PubCutInput), isValidCut x = false → pubSpec.valid x (postCutOut (cutMetaOf x, (0, 0, [], []))))
    (hinv_any : ∀ (x : PubCutInput) (y : PubCutOutput), isValidCut x = false → pubSpec.valid x y) :
    ∃ K d,
      TDWordRAM.withDivision.randomized.SolvableMonteCarlo pubSpec
        (fun ⟨n, m, _, _, _, _, _, U, _⟩ =>
          { time := K * (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ d
            successProb := 1 - 1 / ((n + m + U + 2 : ℝ)) ^ a }) := by
  classical
  have _ := hinv
  obtain ⟨time, bits, badSol, run, pSol, solBudget, ⟨cert⟩, hle, hfail, hsol, hhalt⟩ := hsolMC
  let certP := Certificate.prependList cert
  let r : PubCutInput → ℕ := cutBitsOf bits
  let innerIn : PubCutInput → List ℕ × List ℕ := fun x => (cutMetaOf x, cutInnerInOf x)
  let fSol : (List ℕ × List ℕ) × List ℕ → List ℕ × InnerOut := fun z => (z.1.1, run (z.1.2, z.2))
  obtain ⟨Cout, dout, hOutP⟩ := cert_output_poly certP
  obtain ⟨Cpre, dpre, hPreP⟩ := WPreCut_poly bits
  have hMetIn : ∀ x (b : Fin (r x) → Fin 2),
      inputMetric (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val) ≤
        (Cpre + 2 * (60 + 12 * bits.degree) + 4) * (inputMetric x + 2) ^ (dpre + 1) := by
    intro x b
    obtain ⟨st, k, hex, hk, _, hout⟩ := preCutProg_exec bits x
    have hPreOut := hex.outStream_le
    have hPreVal : ∀ v ∈ st.outStream, v < WPreCut bits x := hex.outputBound (by simp)
    rw [hout] at hPreOut hPreVal
    have hEncPre : Code.encode (Value := ℕ) (r x, innerIn x) =
        [r x] ++ Code.encode (Value := ℕ) (innerIn x) := rfl
    have hInLen : (Code.encode (Value := ℕ) (innerIn x)).length ≤ k := by
      rw [hEncPre, List.length_append, List.length_singleton] at hPreOut; simp only [List.length_nil, Nat.zero_add] at hPreOut; omega
    have hInVal : ∀ v ∈ Code.encode (Value := ℕ) (innerIn x), v < WPreCut bits x := fun v hv =>
      hPreVal v (by rw [hEncPre]; exact List.mem_append_right _ hv)
    have hRlt : r x < WPreCut bits x := hPreVal (r x) (by rw [hEncPre]; simp)
    have hWle := hPreP x
    have hlog_le : TDMachine.logInputSize x ≤ inputMetric x + 1 := by
      change Nat.log 2 (inputMetric x) + 1 ≤ _; have := Nat.log_le_self 2 (inputMetric x); omega
    have hlen_le := length_le_inputMetric x
    have hk_le : k ≤ 2 * (60 + 12 * bits.degree) * (inputMetric x + 2) := by
      have : (Code.encode (Value := ℕ) x).length +
          (if cutBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1 ≤ 2 * (inputMetric x + 2) := by
        split_ifs <;> omega
      exact hk.trans (by
        calc (60 + 12 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
              (if cutBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1)
            ≤ (60 + 12 * bits.degree) * (2 * (inputMetric x + 2)) := Nat.mul_le_mul_left _ this
          _ = 2 * (60 + 12 * bits.degree) * (inputMetric x + 2) := by ring)
    have hpow1 : (inputMetric x + 2) ^ dpre ≤ (inputMetric x + 2) ^ (dpre + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
    have hlin1 : inputMetric x + 2 ≤ (inputMetric x + 2) ^ (dpre + 1) := by
      have := Nat.pow_le_pow_right (show 0 < inputMetric x + 2 by omega) (show 1 ≤ dpre + 1 by omega)
      simpa only [pow_one] using this
    have hp0 : 1 ≤ (inputMetric x + 2) ^ (dpre + 1) := Nat.pow_pos (by omega)
    have hW1 : WPreCut bits x ≤ Cpre * (inputMetric x + 2) ^ (dpre + 1) :=
      hWle.trans (Nat.mul_le_mul_left Cpre hpow1)
    have hk1 : k ≤ 2 * (60 + 12 * bits.degree) * (inputMetric x + 2) ^ (dpre + 1) :=
      hk_le.trans (Nat.mul_le_mul_left _ hlin1)
    have hdist : (Cpre + 2 * (60 + 12 * bits.degree) + 4) * (inputMetric x + 2) ^ (dpre + 1) =
        Cpre * (inputMetric x + 2) ^ (dpre + 1) +
        2 * (60 + 12 * bits.degree) * (inputMetric x + 2) ^ (dpre + 1) +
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
  let BIn : PubCutInput → ℕ := fun x =>
    (Cpre + 2 * (60 + 12 * bits.degree) + 4) * (inputMetric x + 2) ^ (dpre + 1)
  let WPost : PubCutInput → ℕ := fun x => 2 * (Cout * (BIn x + 2) ^ dout) + 40
  have hPostPoly : ∃ C d : ℕ, ∀ x : PubCutInput, WPreCut bits x + WPost x + r x ≤ C * (inputMetric x + 2) ^ d := by
    let C1 := Cpre + 2 * (60 + 12 * bits.degree) + 4
    let d1 := dpre + 1
    refine ⟨2 * Cpre + 2 * Cout * (C1 + 2) ^ dout + 50, max dpre (d1 * dout), fun x => ?_⟩
    have hpow1 : 1 ≤ (inputMetric x + 2) ^ d1 := Nat.pow_pos (by omega)
    have hB2 : BIn x + 2 ≤ (C1 + 2) * (inputMetric x + 2) ^ d1 := by
      dsimp only [BIn, C1, d1]
      calc C1 * (inputMetric x + 2) ^ d1 + 2
          ≤ C1 * (inputMetric x + 2) ^ d1 + 2 * (inputMetric x + 2) ^ d1 :=
            Nat.add_le_add_left (Nat.le_mul_of_pos_right 2 hpow1) _
        _ = (C1 + 2) * (inputMetric x + 2) ^ d1 := by ring
    have hWPost_le : Cout * (BIn x + 2) ^ dout ≤ Cout * (C1 + 2) ^ dout * (inputMetric x + 2) ^ (d1 * dout) := by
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
    have h2 := hWPost_le.trans (Nat.mul_le_mul_left (Cout * (C1 + 2) ^ dout) hp2)
    have hr_le_W : r x ≤ WPreCut bits x := by
      obtain ⟨st, _, hex, _, _, hout⟩ := preCutProg_exec bits x
      have hlt := hex.outputBound (by simp) (r x) (by rw [hout]; change r x ∈ [r x] ++ _; simp)
      omega
    have hR : (2 * Cpre + 2 * Cout * (C1 + 2) ^ dout + 50) * (inputMetric x + 2) ^ max dpre (d1 * dout) =
        2 * (Cpre * (inputMetric x + 2) ^ max dpre (d1 * dout)) +
        2 * (Cout * (C1 + 2) ^ dout * (inputMetric x + 2) ^ max dpre (d1 * dout)) +
        50 * (inputMetric x + 2) ^ max dpre (d1 * dout) := by ring
    dsimp only [WPost]; omega
  let dTot := max (max time.degree bits.degree) 1
  let cInv := solBudget (Code.encode (Value := ℕ) DirectedCutData.emptyData.sections, [])
  let solTime : PubCutInput → ℕ := fun x => time.eval (cutInputOf x) + cInv + 16 * (cutMetaOf x).length + 32
  have hSolTime : ∀ x (b : Fin (r x) → Fin 2),
      (fun z : (List ℕ × List ℕ) × List ℕ => solBudget (z.1.2, z.2) + 4 * z.1.1.length + 7)
        (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val) ≤ solTime x := by
    intro x b
    dsimp only [innerIn, solTime]
    by_cases hval : isValidCut x = true
    · have hr_eq : r x = bits.eval (cutInputOf x) := by unfold r cutBitsOf; rw [if_pos hval]
      let t : BlockConvexFlow.Word.Trial DirectedCutInput bits.eval :=
        ⟨cutInputOf x, fun i => b (i.cast hr_eq.symm)⟩
      have hbits_eq : (List.ofFn fun i : Fin (r x) => (b i).val) = (List.ofFn t.bits).map Fin.val := by
        apply List.ext_getElem (by simp [hr_eq, t]); intro i _ _
        simp only [t, List.getElem_map, List.getElem_ofFn]; rfl
      have h1 := hhalt t
      dsimp only [t] at h1
      rw [← hbits_eq] at h1
      change solBudget (cutInnerInOf x, List.ofFn fun i : Fin (r x) => (b i).val) + 4 * (cutMetaOf x).length + 7 ≤ _
      have : cutInnerInOf x = Code.encode (Value := ℕ) (PublicInput.encode (cutInputOf x)) := rfl
      rw [this]; omega
    · have hr0 : r x = 0 := by unfold r cutBitsOf; rw [if_neg hval]
      have hbl : (List.ofFn fun i : Fin (r x) => (b i).val) = [] := by
        apply List.eq_nil_of_length_eq_zero; simp [hr0]
      have hin0 : cutInnerInOf x = Code.encode (Value := ℕ) DirectedCutData.emptyData.sections := by
        unfold cutInnerInOf cutInputOf; rw [dif_neg hval]
      rw [hin0, hbl]; dsimp only [cInv]; omega
  let K0 : ℕ := (time.factor + bits.factor + 1) * 6 ^ dTot +
    time.eval (⟨DirectedCutData.emptyData, DirectedCutData.emptyData_valid⟩ : DirectedCutInput) + cInv + 160
  let budget : PubCutInput → ℕ := fun ⟨n, m, _, _, _, _, _, U, _⟩ =>
    K0 * (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot
  have hbudget : ∀ x : PubCutInput,
      solTime x + (Code.encode (Value := ℕ) x).length + r x +
        (if r x = 0 then 0 else TDMachine.logInputSize x) + 1 ≤ budget x := by
    rintro ⟨n, m, G, piW, cV, cE, κ, U, delta⟩
    set x : PubCutInput := ⟨n, m, G, piW, cV, cE, κ, U, delta⟩
    have hlen_x := code_pubCutInput_length_le x
    have hmeta_len : (cutMetaOf x).length = 2 := by unfold cutMetaOf; split_ifs <;> rfl
    have hpow_pos : 1 ≤ (Nat.log 2 (n + m + U + 2) + 1) ^ dTot := Nat.pow_pos (by omega)
    have hsz_ge1 : 1 ≤ n + m + 1 := by omega
    have hlen_b : (Code.encode (Value := ℕ) x).length ≤
        16 * (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot := by
      have h1 : (Code.encode (Value := ℕ) x).length ≤ 16 * (n + m + 1) := by dsimp only [x] at hlen_x ⊢; omega
      exact h1.trans (Nat.le_mul_of_pos_right _ hpow_pos)
    by_cases hval : isValidCut x = true
    · have hvp : ValidCutProp G piW cV cE κ U delta := by simpa [isValidCut, x] using hval
      have hdata : (cutInputOf x).1 = mkCutData G hvp.2.1 piW cV cE κ U delta := by
        unfold cutInputOf; rw [dif_pos hval]
      have hR_le : PublicInput.R (cutInputOf x) ≤ 2 * (n + m + U + 2) := by
        change (cutInputOf x).1.R ≤ _; rw [hdata]; unfold DirectedCutData.R; simp [mkCutData]; omega
      have hlogS_le : BlockConvexFlow.Word.logScale (cutInputOf x) ≤ 6 * (Nat.log 2 (n + m + U + 2) + 1) := by
        unfold BlockConvexFlow.Word.logScale
        have hlt : n + m + U + 2 < 2 ^ (Nat.log 2 (n + m + U + 2) + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
        have hRpow : PublicInput.R (cutInputOf x) ≤ 2 ^ (Nat.log 2 (n + m + U + 2) + 2) := by
          calc PublicInput.R (cutInputOf x) ≤ 2 * (n + m + U + 2) := hR_le
            _ ≤ 2 * 2 ^ (Nat.log 2 (n + m + U + 2) + 1) := Nat.mul_le_mul_left 2 hlt.le
            _ = 2 ^ (Nat.log 2 (n + m + U + 2) + 2) := by
                rw [Nat.pow_add, Nat.pow_add]; ring
        have hcl := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hRpow
        omega
      have hsz_eq : PublicInput.size (cutInputOf x) = n + m + 1 := by
        change (cutInputOf x).1.n + (cutInputOf x).1.m + 1 = _; rw [hdata]; rfl
      have heval_le : ∀ (B : Budget), B.degree ≤ dTot →
          B.eval (cutInputOf x) ≤ B.factor * 6 ^ dTot * (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot := by
        intro B hBd
        unfold Budget.eval; rw [hsz_eq]
        have hpowB : (BlockConvexFlow.Word.logScale (cutInputOf x)) ^ B.degree ≤
            6 ^ dTot * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot := by
          calc _ ≤ (6 * (Nat.log 2 (n + m + U + 2) + 1)) ^ B.degree := Nat.pow_le_pow_left hlogS_le _
            _ ≤ (6 * (Nat.log 2 (n + m + U + 2) + 1)) ^ dTot := Nat.pow_le_pow_right (by omega) hBd
            _ = 6 ^ dTot * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot := Nat.mul_pow _ _ _
        calc B.factor * (n + m + 1) * (BlockConvexFlow.Word.logScale (cutInputOf x)) ^ B.degree
            ≤ B.factor * (n + m + 1) * (6 ^ dTot * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot) :=
              Nat.mul_le_mul_left _ hpowB
          _ = B.factor * 6 ^ dTot * (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot := by ring
      have htime_b := heval_le time (le_trans (le_max_left _ _) (le_max_left _ _))
      have hbits_b := heval_le bits (le_trans (le_max_right _ _) (le_max_left _ _))
      have hr_le : r x ≤ bits.eval (cutInputOf x) := by unfold r cutBitsOf; rw [if_pos hval]
      have hlogIn_le := logInputSize_le_of_sq x (n + m + U + 2) (by omega) (validCut_inputMetric_le x hval)
      have hlogIn_pow : (if r x = 0 then 0 else TDMachine.logInputSize x) ≤
          6 * (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot := by
        have hlin : Nat.log 2 (n + m + U + 2) + 1 ≤ (Nat.log 2 (n + m + U + 2) + 1) ^ dTot := by
          simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < Nat.log 2 (n + m + U + 2) + 1 by omega)
            (le_max_right _ _ : 1 ≤ dTot)
        have h1 : 6 * (Nat.log 2 (n + m + U + 2) + 1) ≤ 6 * (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot := by
          calc 6 * (Nat.log 2 (n + m + U + 2) + 1)
              ≤ 6 * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot := Nat.mul_le_mul_left 6 hlin
            _ ≤ 6 * (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot := by
                rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 6 (Nat.le_mul_of_pos_left _ hsz_ge1)
        split_ifs <;> omega
      have hconst_b : cInv + 16 * (cutMetaOf x).length + 33 ≤
          (cInv + 130) * (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot := by
        have h1 : cInv + 16 * (cutMetaOf x).length + 33 ≤ cInv + 130 := by omega
        rw [Nat.mul_assoc]; exact h1.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hsz_ge1 hpow_pos))
      have hK_split : budget x =
          time.factor * 6 ^ dTot * (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot +
          bits.factor * 6 ^ dTot * (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot +
          (6 ^ dTot + time.eval (⟨DirectedCutData.emptyData, DirectedCutData.emptyData_valid⟩ : DirectedCutInput)) *
            (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot +
          16 * (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot +
          6 * (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot +
          (cInv + 130) * (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot +
          8 * (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot := by
        dsimp only [budget, K0]; ring
      dsimp only [solTime]; omega
    · have hr0 : r x = 0 := by unfold r cutBitsOf; rw [if_neg hval]
      have hxi0 : cutInputOf x = ⟨DirectedCutData.emptyData, DirectedCutData.emptyData_valid⟩ := by
        apply Subtype.ext; unfold cutInputOf; rw [dif_neg hval]
      dsimp only [solTime]; rw [hr0, hxi0]; simp only [↓reduceIte, Nat.add_zero]
      have hconst_b : time.eval (⟨DirectedCutData.emptyData, DirectedCutData.emptyData_valid⟩ : DirectedCutInput) +
          cInv + 16 * (cutMetaOf x).length + 33 ≤
          (time.eval (⟨DirectedCutData.emptyData, DirectedCutData.emptyData_valid⟩ : DirectedCutInput) + cInv + 140) *
            (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot := by
        have h1 : time.eval (⟨DirectedCutData.emptyData, DirectedCutData.emptyData_valid⟩ : DirectedCutInput) +
            cInv + 16 * (cutMetaOf x).length + 33 ≤
            time.eval (⟨DirectedCutData.emptyData, DirectedCutData.emptyData_valid⟩ : DirectedCutInput) + cInv + 140 := by omega
        rw [Nat.mul_assoc]; exact h1.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hsz_ge1 hpow_pos))
      have hK_split : budget x =
          (time.factor + bits.factor + 1) * 6 ^ dTot * (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot +
          16 * (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot +
          (time.eval (⟨DirectedCutData.emptyData, DirectedCutData.emptyData_valid⟩ : DirectedCutInput) + cInv + 140) *
            (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot +
          4 * (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot := by
        dsimp only [budget, K0]; ring
      omega
  let badPub : ∀ x : PubCutInput, (Fin (r x) → Fin 2) → Prop := fun x b =>
    if hval : isValidCut x = true then
      have hr_eq : r x = bits.eval (cutInputOf x) := by unfold r cutBitsOf; rw [if_pos hval]
      badSol ⟨cutInputOf x, fun i => b (i.cast hr_eq.symm)⟩
    else False
  obtain ⟨Cmc, hMC⟩ := solvableMonteCarlo_of_certificate
    (pre := preCutProg bits) (post := postCutProg)
    (preCutProg_wf bits) postCutProg_wf
    r innerIn fSol postCutOut
    (WPreCut bits)
    (fun x => (60 + 12 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
      (if r x = 0 then 0 else TDMachine.logInputSize x) + 1))
    (60 + 12 * bits.degree)
    (fun x => le_trans (by omega : 1 ≤ 200) (le_trans (by omega) (le_max_right _ _)))
    (fun _ => le_rfl)
    (fun x => preCutProg_exec bits x)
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
      by_cases hval : isValidCut x = true
      · have hm : cutMetaOf x = [1, x.1] := by unfold cutMetaOf; rw [if_pos hval]
        simpa only [fSol, innerIn, hm] using
          postCutProg_exec (W := WPost x) (v := 1) (n := x.1) (Or.inr rfl)
            (run (cutInnerInOf x, List.ofFn fun i : Fin (r x) => (b i).val))
            (by simpa only [fSol, innerIn, hm] using hWlt)
      · have hm : cutMetaOf x = [0, 0] := by unfold cutMetaOf; rw [if_neg hval]
        simpa only [fSol, innerIn, hm] using
          postCutProg_exec (W := WPost x) (v := 0) (n := 0) (Or.inl rfl)
            (run (cutInnerInOf x, List.ofFn fun i : Fin (r x) => (b i).val))
            (by simpa only [fSol, innerIn, hm] using hWlt))
    hPostPoly solTime hSolTime budget hbudget
    pubSpec
    (fun ⟨n, m, _, _, _, _, _, U, _⟩ => 1 / ((n + m + U + 2 : ℚ)) ^ a)
    badPub
    (fun x b hnb => by
      by_cases hval : isValidCut x = true
      · have hr_eq : r x = bits.eval (cutInputOf x) := by unfold r cutBitsOf; rw [if_pos hval]
        let t : BlockConvexFlow.Word.Trial DirectedCutInput bits.eval :=
          ⟨cutInputOf x, fun i => b (i.cast hr_eq.symm)⟩
        have hnb' : ¬ badSol t := by simpa [badPub, hval, t] using hnb
        have hbits_eq : (List.ofFn fun i : Fin (r x) => (b i).val) = (List.ofFn t.bits).map Fin.val := by
          apply List.ext_getElem (by simp [hr_eq, t]); intro i _ _; simp [t]
        have ⟨hfl, hacc⟩ := hsol t hnb'
        rw [← hbits_eq] at hfl hacc
        exact hbridge x _ hval hfl hacc
      · exact hinv_any x _ (Bool.eq_false_iff.mpr hval))
    (fun x => by
      by_cases hval : isValidCut x = true
      · have hr_eq : r x = bits.eval (cutInputOf x) := by unfold r cutBitsOf; rw [if_pos hval]
        have hcard : (Finset.univ.filter (fun b : Fin (r x) → Fin 2 => badPub x b)).card =
            (Finset.univ.filter (fun b : Fin (bits.eval (cutInputOf x)) → Fin 2 => badSol ⟨cutInputOf x, b⟩)).card := by
          refine Finset.card_bij (fun b _ => fun i => b (i.cast hr_eq.symm)) ?_ ?_ ?_
          · intro b hb; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simpa [badPub, hval] using (Finset.mem_filter.mp hb).2
          · intro b1 _ b2 _ heq; funext j; simpa using congrFun heq (j.cast hr_eq)
          · intro b hb; refine ⟨fun j => b (j.cast hr_eq), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, funext fun i => by simp⟩
            simpa [badPub, hval] using (Finset.mem_filter.mp hb).2
        have hfp : ((Finset.univ.filter (fun b : Fin (r x) → Fin 2 => badPub x b)).card : ℚ) / 2 ^ r x =
            BlockConvexFlow.Word.failureProbability badSol (cutInputOf x) := by
          rw [hcard, hr_eq]; rfl
        rw [hfp]
        refine (hfail (cutInputOf x)).trans ?_
        rcases x with ⟨n, m, G, piW, cV, cE, κ, U, delta⟩
        have hvp : ValidCutProp G piW cV cE κ U delta := by simpa [isValidCut] using hval
        have hR_ge : (n + m + U + 2 : ℚ) ≤ (PublicInput.R (cutInputOf ⟨n, m, G, piW, cV, cE, κ, U, delta⟩) : ℚ) := by
          have hdata : (cutInputOf ⟨n, m, G, piW, cV, cE, κ, U, delta⟩).1 = mkCutData G hvp.2.1 piW cV cE κ U delta := by
            unfold cutInputOf; rw [dif_pos hval]
          change _ ≤ ((cutInputOf ⟨n, m, G, piW, cV, cE, κ, U, delta⟩).1.R : ℚ)
          rw [hdata]; unfold DirectedCutData.R; simp [mkCutData]
          exact_mod_cast (by omega : n + m + U + 2 ≤ 2 * (2 + n + m + U))
        have hpos : (0 : ℚ) < ((n + m + U + 2 : ℚ)) ^ a := by positivity
        exact one_div_le_one_div_of_le hpos (pow_le_pow_left₀ (by positivity) hR_ge a)
      · have hemp : Finset.univ.filter (fun b : Fin (r x) → Fin 2 => badPub x b) = ∅ := by
          ext b; simp [badPub, hval]
        rw [hemp]; simp; positivity)
  refine ⟨Cmc * K0, dTot, ?_⟩
  have htp_eq : (fun x : PubCutInput =>
        ({ time := Cmc * budget x,
           successProb := 1 - ((1 / ((x.1 + x.2.1 + x.2.2.2.2.2.2.2.1 + 2 : ℚ)) ^ a : ℚ) : ℝ) } : TimeProb)) =
      (fun ⟨n, m, _, _, _, _, _, U, _⟩ =>
        { time := Cmc * K0 * (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot
          successProb := 1 - 1 / ((n + m + U + 2 : ℝ)) ^ a }) := by
    funext ⟨n, m, _, _, _, _, _, U, _⟩; congr 1
    · dsimp only [budget]; ring
    · push_cast; rfl
  rw [← htp_eq]
  exact hMC

/-! ## 5. Top-level theorem 1: `directedSpectralOptimize` -/

theorem log2_mul_pow_le (C D S : ℕ) (hS : 2 ≤ S) :
    Nat.log 2 (C * S ^ D) ≤ (Nat.log 2 (C + 1) + D + 1) * (Nat.log 2 S + 1) := by
  by_cases h0 : C * S ^ D = 0
  · rw [h0]; simp
  · have hC_lt : C < 2 ^ (Nat.log 2 (C + 1) + 1) :=
      lt_of_lt_of_le (Nat.lt_succ_self C) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (C + 1)).le
    have hS_lt : S < 2 ^ (Nat.log 2 S + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) S
    have hSD_le : S ^ D ≤ 2 ^ (D * (Nat.log 2 S + 1)) := by
      calc S ^ D ≤ (2 ^ (Nat.log 2 S + 1)) ^ D := Nat.pow_le_pow_left hS_lt.le D
        _ = 2 ^ (D * (Nat.log 2 S + 1)) := by rw [← pow_mul, mul_comm]
    have hprod_lt : C * S ^ D < 2 ^ (Nat.log 2 (C + 1) + 1 + D * (Nat.log 2 S + 1)) := by
      rw [pow_add]
      exact Nat.mul_lt_mul_of_lt_of_le hC_lt hSD_le (Nat.pow_pos (by decide))
    have hexp : Nat.log 2 (C + 1) + 1 + D * (Nat.log 2 S + 1) ≤
        (Nat.log 2 (C + 1) + D + 1) * (Nat.log 2 S + 1) := by
      have h1 : 1 ≤ Nat.log 2 S + 1 := by omega
      have h2 : (Nat.log 2 (C + 1) + 1) * 1 ≤ (Nat.log 2 (C + 1) + 1) * (Nat.log 2 S + 1) :=
        Nat.mul_le_mul_left _ h1
      have h3 : (Nat.log 2 (C + 1) + D + 1) * (Nat.log 2 S + 1) =
          (Nat.log 2 (C + 1) + 1) * (Nat.log 2 S + 1) + D * (Nat.log 2 S + 1) := by ring
      omega
    have hlt2 : C * S ^ D < 2 ^ ((Nat.log 2 (C + 1) + D + 1) * (Nat.log 2 S + 1)) :=
      lt_of_lt_of_le hprod_lt (Nat.pow_le_pow_right (by decide) hexp)
    exact Nat.le_of_lt ((Nat.log_lt_iff_lt_pow (by decide) h0).mpr hlt2)

theorem directedSpectralOptimize
    (spec : ℝ → IOSpec PubOptInput PubOptOutput)
    (hspec : ∀ C x y,
      (let ⟨n, m, G, piW, cVNum, cENum, κ, U, eps, delta⟩ := x
       ValidCutProp G piW cVNum cENum κ U delta → 1 ≤ eps → eps ≤ U →
         let π := decodeMeasure' piW
         let cV := decodeCap' U cVNum
         let cE := decodeCap' U cENum
         let κR : Option ℝ := κ.map fun p => (p.1 : ℝ) / p.2
         ∃ (k : ℕ) (γHat : ℚ) (fTilde : Fin n → Fin k → ℚ),
           y = ⟨n, k, γHat, fTilde⟩ ∧ 1 ≤ k ∧
           let fR : Fin n → Fin k → ℝ := fun v j => (fTilde v j : ℝ)
           let f := normalizeEmbed' π fR
           IsCentred' π fR ∧ 0 < normSq' π fR ∧
           IsBalanced' π (C * effKappa' piW κ / ((eps : ℝ) / U)) f ∧
           embedCost' G cV cE f ≤ (γHat : ℝ) ∧
           (γHat : ℝ) ≤ (1 + (eps : ℝ) / U) * targetGamma' G π cV cE κR + (delta : ℝ) / U) →
      (spec C).valid x y) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℕ, ∃ c d,
      TDWordRAM.withDivision.randomized.SolvableMonteCarlo (spec C)
        (fun ⟨n, m, _, _, _, _, _, U, eps, _⟩ =>
          { time := c * (n + m + 1) * (U / eps + 1) ^ 7 * (Nat.log 2 (n + m + U + 2) + 1) ^ d
            successProb := 1 - 1 / ((n + m + U + 2 : ℝ)) ^ a }) := by
  classical
  refine ⟨256, by norm_num, fun a => ?_⟩
  obtain ⟨time, bits, badSol, run, pSol, solBudget, ⟨cert⟩, hle, hfail, hsol, hhalt⟩ := tSpectralSolve a
  obtain ⟨Cw, dw, certPad⟩ := Certificate.padOutput cert
  let certP := Certificate.prependList certPad
  let r : PubOptInput → ℕ := optBitsOf bits
  let innerIn : PubOptInput → List ℕ × List ℕ := fun x => (optMetaOf x, optInnerInOf x)
  let fSol : (List ℕ × List ℕ) × List ℕ → List ℕ × PaddedInnerOut :=
    fun z => (z.1.1, PaddedInnerOut.mk (run (z.1.2, z.2)))
  obtain ⟨Cout, dout, hOutP⟩ := cert_output_poly certP
  obtain ⟨Cpre, dpre, hPreP⟩ := WPreOpt_poly bits
  have hMetIn : ∀ x (b : Fin (r x) → Fin 2),
      inputMetric (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val) ≤
        (Cpre + 2 * (60 + 12 * bits.degree) + 4) * (inputMetric x + 2) ^ (dpre + 1) := by
    intro x b
    obtain ⟨st, k, hex, hk, _, hout⟩ := preOptProg_exec bits x
    have hPreOut := hex.outStream_le
    have hPreVal : ∀ v ∈ st.outStream, v < WPreOpt bits x := hex.outputBound (by simp)
    rw [hout] at hPreOut hPreVal
    have hEncPre : Code.encode (Value := ℕ) (r x, innerIn x) = [r x] ++ Code.encode (Value := ℕ) (innerIn x) := rfl
    have hInLen : (Code.encode (Value := ℕ) (innerIn x)).length ≤ k := by
      rw [hEncPre, List.length_append, List.length_singleton] at hPreOut; simp only [List.length_nil, Nat.zero_add] at hPreOut; omega
    have hInVal : ∀ v ∈ Code.encode (Value := ℕ) (innerIn x), v < WPreOpt bits x := fun v hv =>
      hPreVal v (by rw [hEncPre]; exact List.mem_append_right _ hv)
    have hRlt : r x < WPreOpt bits x := hPreVal (r x) (by rw [hEncPre]; simp)
    have hWle := hPreP x
    have hlog_le : TDMachine.logInputSize x ≤ inputMetric x + 1 := by
      change Nat.log 2 (inputMetric x) + 1 ≤ _; have := Nat.log_le_self 2 (inputMetric x); omega
    have hlen_le := length_le_inputMetric x
    have hk_le : k ≤ 2 * (60 + 12 * bits.degree) * (inputMetric x + 2) := by
      have : (Code.encode (Value := ℕ) x).length +
          (if optBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1 ≤ 2 * (inputMetric x + 2) := by
        split_ifs <;> omega
      exact hk.trans (by
        calc (60 + 12 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
              (if optBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1)
            ≤ (60 + 12 * bits.degree) * (2 * (inputMetric x + 2)) := Nat.mul_le_mul_left _ this
          _ = 2 * (60 + 12 * bits.degree) * (inputMetric x + 2) := by ring)
    have hpow1 : (inputMetric x + 2) ^ dpre ≤ (inputMetric x + 2) ^ (dpre + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
    have hlin1 : inputMetric x + 2 ≤ (inputMetric x + 2) ^ (dpre + 1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < inputMetric x + 2 by omega) (show 1 ≤ dpre + 1 by omega)
    have hp0 : 1 ≤ (inputMetric x + 2) ^ (dpre + 1) := Nat.pow_pos (by omega)
    have hW1 : WPreOpt bits x ≤ Cpre * (inputMetric x + 2) ^ (dpre + 1) :=
      hWle.trans (Nat.mul_le_mul_left Cpre hpow1)
    have hk1 : k ≤ 2 * (60 + 12 * bits.degree) * (inputMetric x + 2) ^ (dpre + 1) :=
      hk_le.trans (Nat.mul_le_mul_left _ hlin1)
    have hdist : (Cpre + 2 * (60 + 12 * bits.degree) + 4) * (inputMetric x + 2) ^ (dpre + 1) =
        Cpre * (inputMetric x + 2) ^ (dpre + 1) +
        2 * (60 + 12 * bits.degree) * (inputMetric x + 2) ^ (dpre + 1) +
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
  let C1 := Cpre + 2 * (60 + 12 * bits.degree) + 4
  let d1 := dpre + 1
  let BIn : PubOptInput → ℕ := fun x => C1 * (inputMetric x + 2) ^ d1
  let WPost : PubOptInput → ℕ := fun x => (Cout * (BIn x + 2) ^ dout + 2) ^ 2 + 40
  have hPostPoly : ∃ C d : ℕ, ∀ x : PubOptInput, WPreOpt bits x + WPost x + r x ≤ C * (inputMetric x + 2) ^ d := by
    let C2 := Cout * (C1 + 2) ^ dout + 2
    refine ⟨2 * Cpre + C2 ^ 2 + 50, max dpre (2 * (d1 * dout)), fun x => ?_⟩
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
    have hWSq : (Cout * (BIn x + 2) ^ dout + 2) ^ 2 ≤ C2 ^ 2 * (inputMetric x + 2) ^ (2 * (d1 * dout)) := by
      calc (Cout * (BIn x + 2) ^ dout + 2) ^ 2
          ≤ (C2 * (inputMetric x + 2) ^ (d1 * dout)) ^ 2 := Nat.pow_le_pow_left hWBase 2
        _ = C2 ^ 2 * (inputMetric x + 2) ^ (2 * (d1 * dout)) := by rw [mul_pow, ← pow_mul, mul_comm (d1 * dout) 2]
    have hp1 : (inputMetric x + 2) ^ dpre ≤ (inputMetric x + 2) ^ max dpre (2 * (d1 * dout)) :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hp2 : (inputMetric x + 2) ^ (2 * (d1 * dout)) ≤ (inputMetric x + 2) ^ max dpre (2 * (d1 * dout)) :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have hp0 : 1 ≤ (inputMetric x + 2) ^ max dpre (2 * (d1 * dout)) := Nat.pow_pos (by omega)
    have h1 := (hPreP x).trans (Nat.mul_le_mul_left Cpre hp1)
    have h2 := hWSq.trans (Nat.mul_le_mul_left (C2 ^ 2) hp2)
    have hr_le_W : r x ≤ WPreOpt bits x := by
      obtain ⟨st, _, hex, _, _, hout⟩ := preOptProg_exec bits x
      have hlt := hex.outputBound (by simp) (r x) (by rw [hout]; change r x ∈ [r x] ++ _; simp)
      omega
    have hR : (2 * Cpre + C2 ^ 2 + 50) * (inputMetric x + 2) ^ max dpre (2 * (d1 * dout)) =
        2 * (Cpre * (inputMetric x + 2) ^ max dpre (2 * (d1 * dout))) +
        C2 ^ 2 * (inputMetric x + 2) ^ max dpre (2 * (d1 * dout)) +
        50 * (inputMetric x + 2) ^ max dpre (2 * (d1 * dout)) := by ring
    dsimp only [WPost]; omega
  let ClogBig := Cw * ((C1 + 2) * 16 ^ d1) ^ dw + 3
  let DlogBig := 2 * d1 * dw
  let FLog := 3 * (Nat.log 2 (ClogBig + 1) + DlogBig + 1) + 4
  let dBase := max (max time.degree bits.degree) 1
  let dTot := dBase + 1
  let zEmpty : List ℕ × List ℕ := (Code.encode (Value := ℕ) DirectedSpectralData.emptyData.sections, [])
  let cInv := (3 * Nat.log 2 (Cw * (inputMetric zEmpty + 2) ^ dw + 3) + 4) * solBudget zEmpty
  let solTime : PubOptInput → ℕ := fun x =>
    FLog * (Nat.log 2 (x.1 + x.2.1 + x.2.2.2.2.2.2.2.1 + 2) + 1) * time.eval (optInputOf x) +
      cInv + 16 * (optMetaOf x).length + 32
  have hSolTime : ∀ x (b : Fin (r x) → Fin 2),
      (fun z : (List ℕ × List ℕ) × List ℕ =>
        (3 * Nat.log 2 (Cw * (inputMetric (z.1.2, z.2) + 2) ^ dw + 3) + 4) * solBudget (z.1.2, z.2) +
          4 * z.1.1.length + 7)
        (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val) ≤ solTime x := by
    intro x b
    dsimp only [innerIn, solTime]
    by_cases hval : isValidOpt x = true
    · have hr_eq : r x = bits.eval (optInputOf x) := by unfold r optBitsOf; rw [if_pos hval]
      let t : BlockConvexFlow.Word.Trial SpectralSolveInput bits.eval :=
        ⟨optInputOf x, fun i => b (i.cast hr_eq.symm)⟩
      have hbits_eq : (List.ofFn fun i : Fin (r x) => (b i).val) = (List.ofFn t.bits).map Fin.val := by
        apply List.ext_getElem (by simp [hr_eq, t]); intro i _ _
        simp only [t, List.getElem_map, List.getElem_ofFn]; rfl
      have h1 := hhalt t
      dsimp only [t] at h1
      rw [← hbits_eq] at h1
      have hmet_sub : inputMetric (optInnerInOf x, List.ofFn fun i : Fin (r x) => (b i).val) ≤
          inputMetric ((optMetaOf x, optInnerInOf x), List.ofFn fun i : Fin (r x) => (b i).val) := by
        have henc : Code.encode (Value := ℕ) ((optMetaOf x, optInnerInOf x), List.ofFn fun i : Fin (r x) => (b i).val) =
            Code.encode (Value := ℕ) (optMetaOf x) ++
              Code.encode (Value := ℕ) (optInnerInOf x, List.ofFn fun i : Fin (r x) => (b i).val) := by
          change (Code.encode (Value := ℕ) (optMetaOf x) ++ Code.encode (Value := ℕ) (optInnerInOf x)) ++ _ = _
          exact List.append_assoc _ _ _
        refine inputMetric_le_of_bounds _ ?_ ?_
        · have hl := length_le_inputMetric ((optMetaOf x, optInnerInOf x), List.ofFn fun i : Fin (r x) => (b i).val)
          rw [henc, List.length_append] at hl; omega
        · intro v hv
          apply le_inputMetric ((optMetaOf x, optInnerInOf x), List.ofFn fun i : Fin (r x) => (b i).val)
          rw [henc]; exact List.mem_append_right _ hv
      set S := x.1 + x.2.1 + x.2.2.2.2.2.2.2.1 + 2
      have hS2 : 2 ≤ S := by omega
      have hmx : inputMetric x ≤ 8 * S ^ 2 := validOpt_inputMetric_le x hval
      have hSsq : 2 ≤ S ^ 2 := by rw [sq]; nlinarith
      have hmx2 : inputMetric x + 2 ≤ 16 * S ^ 2 := by omega
      have hB_le : BIn x + 2 ≤ (C1 + 2) * 16 ^ d1 * S ^ (2 * d1) := by
        have hp1 : 1 ≤ (16 * S ^ 2) ^ d1 := Nat.pow_pos (by omega)
        calc BIn x + 2 = C1 * (inputMetric x + 2) ^ d1 + 2 := rfl
          _ ≤ C1 * (16 * S ^ 2) ^ d1 + 2 * (16 * S ^ 2) ^ d1 :=
              Nat.add_le_add (Nat.mul_le_mul_left C1 (Nat.pow_le_pow_left hmx2 d1))
                (Nat.le_mul_of_pos_right 2 hp1)
          _ = (C1 + 2) * (16 * S ^ 2) ^ d1 := by ring
          _ = (C1 + 2) * (16 ^ d1 * (S ^ 2) ^ d1) := by rw [mul_pow]
          _ = (C1 + 2) * 16 ^ d1 * S ^ (2 * d1) := by rw [← pow_mul, mul_assoc]
      have harg_le : Cw * (inputMetric (optInnerInOf x, List.ofFn fun i : Fin (r x) => (b i).val) + 2) ^ dw + 3 ≤
          ClogBig * S ^ DlogBig := by
        have hmet_B : inputMetric (optInnerInOf x, List.ofFn fun i : Fin (r x) => (b i).val) + 2 ≤ BIn x + 2 :=
          Nat.add_le_add_right (hmet_sub.trans (hMetIn x b)) 2
        have hpD : 1 ≤ S ^ DlogBig := Nat.pow_pos (by omega)
        calc Cw * (inputMetric (optInnerInOf x, List.ofFn fun i : Fin (r x) => (b i).val) + 2) ^ dw + 3
            ≤ Cw * ((C1 + 2) * 16 ^ d1 * S ^ (2 * d1)) ^ dw + 3 * S ^ DlogBig :=
              Nat.add_le_add
                (Nat.mul_le_mul_left Cw (Nat.pow_le_pow_left (hmet_B.trans hB_le) dw))
                (Nat.le_mul_of_pos_right 3 hpD)
          _ = Cw * (((C1 + 2) * 16 ^ d1) ^ dw * (S ^ (2 * d1)) ^ dw) + 3 * S ^ DlogBig := by rw [mul_pow]
          _ = Cw * ((C1 + 2) * 16 ^ d1) ^ dw * S ^ DlogBig + 3 * S ^ DlogBig := by
              rw [← pow_mul, ← mul_assoc]
          _ = ClogBig * S ^ DlogBig := by dsimp only [ClogBig]; ring
      have hlog_le : 3 * Nat.log 2 (Cw * (inputMetric (optInnerInOf x, List.ofFn fun i : Fin (r x) => (b i).val) + 2) ^ dw + 3) + 4 ≤
          FLog * (Nat.log 2 S + 1) := by
        have hlg := (Nat.log_mono_right harg_le).trans (log2_mul_pow_le ClogBig DlogBig S hS2)
        have h1 : 4 ≤ 4 * (Nat.log 2 S + 1) := by omega
        have hR : FLog * (Nat.log 2 S + 1) =
            3 * ((Nat.log 2 (ClogBig + 1) + DlogBig + 1) * (Nat.log 2 S + 1)) + 4 * (Nat.log 2 S + 1) := by
          dsimp only [FLog]; ring
        omega
      have hmul_le : (3 * Nat.log 2 (Cw * (inputMetric (optInnerInOf x, List.ofFn fun i : Fin (r x) => (b i).val) + 2) ^ dw + 3) + 4) *
          solBudget (optInnerInOf x, List.ofFn fun i : Fin (r x) => (b i).val) ≤
          FLog * (Nat.log 2 S + 1) * time.eval (optInputOf x) :=
        Nat.mul_le_mul hlog_le (by change solBudget (Code.encode (Value := ℕ) (PublicInput.encode (optInputOf x)), _) ≤ _; exact h1)
      omega
    · have hr0 : r x = 0 := by unfold r optBitsOf; rw [if_neg hval]
      have hbl : (List.ofFn fun i : Fin (r x) => (b i).val) = [] := by
        apply List.eq_nil_of_length_eq_zero; simp [hr0]
      have hin0 : optInnerInOf x = Code.encode (Value := ℕ) DirectedSpectralData.emptyData.sections := by
        unfold optInnerInOf optInputOf; rw [dif_neg hval]
      rw [hin0, hbl]
      change (3 * Nat.log 2 (Cw * (inputMetric zEmpty + 2) ^ dw + 3) + 4) * solBudget zEmpty +
        4 * (optMetaOf x).length + 7 ≤ _
      dsimp only [cInv]; omega
  let K0 : ℕ := (FLog * time.factor + bits.factor + 1) * 6 ^ dTot +
    FLog * time.eval (⟨DirectedSpectralData.emptyData, DirectedSpectralData.emptyData_valid⟩ : SpectralSolveInput) + cInv + 160
  let budget : PubOptInput → ℕ := fun ⟨n, m, _, _, _, _, _, U, eps, _⟩ =>
    K0 * (n + m + 1) * (U / eps + 1) ^ 7 * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot
  have hbudget : ∀ x : PubOptInput,
      solTime x + (Code.encode (Value := ℕ) x).length + r x +
        (if r x = 0 then 0 else TDMachine.logInputSize x) + 1 ≤ budget x := by
    rintro ⟨n, m, G, piW, cV, cE, κ, U, eps, delta⟩
    set x : PubOptInput := ⟨n, m, G, piW, cV, cE, κ, U, eps, delta⟩
    have hlen_x := code_pubOptInput_length_le x
    have hmeta_len : (optMetaOf x).length = 2 := by unfold optMetaOf; split_ifs <;> rfl
    have hpow_pos : 1 ≤ (Nat.log 2 (n + m + U + 2) + 1) ^ dTot := Nat.pow_pos (by omega)
    have hq7_pos : 1 ≤ (U / eps + 1) ^ 7 := Nat.pow_pos (Nat.succ_pos _)
    have hsz_ge1 : 1 ≤ (n + m + 1) * (U / eps + 1) ^ 7 := Nat.mul_pos (by omega) hq7_pos
    have hlen_b : (Code.encode (Value := ℕ) x).length ≤
        17 * (n + m + 1) * (U / eps + 1) ^ 7 * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot := by
      have h1 : (Code.encode (Value := ℕ) x).length ≤ 17 * (n + m + 1) := by dsimp only [x] at hlen_x ⊢; omega
      calc (Code.encode (Value := ℕ) x).length ≤ 17 * (n + m + 1) := h1
        _ ≤ 17 * (n + m + 1) * ((U / eps + 1) ^ 7 * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot) :=
            Nat.le_mul_of_pos_right _ (Nat.mul_pos hq7_pos hpow_pos)
        _ = 17 * (n + m + 1) * (U / eps + 1) ^ 7 * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot := by ring
    by_cases hval : isValidOpt x = true
    · obtain ⟨hvp, he1, heU⟩ : ValidCutProp G piW cV cE κ U delta ∧ 1 ≤ eps ∧ eps ≤ U := by
        simpa [isValidOpt, x] using hval
      have hdata : (optInputOf x).1 = (mkCutData G hvp.2.1 piW cV cE κ U delta).toSpectralData eps := by
        unfold optInputOf; rw [dif_pos hval]
      have hR_le : PublicInput.R (optInputOf x) ≤ 2 * (n + m + U + 2) := by
        change (optInputOf x).1.R ≤ _; rw [hdata]; unfold DirectedSpectralData.R
        simp [DirectedCutData.toSpectralData, mkCutData]; omega
      have hlogS_le : BlockConvexFlow.Word.logScale (optInputOf x) ≤ 6 * (Nat.log 2 (n + m + U + 2) + 1) := by
        unfold BlockConvexFlow.Word.logScale
        have hlt : n + m + U + 2 < 2 ^ (Nat.log 2 (n + m + U + 2) + 1) := Nat.lt_pow_succ_log_self (by decide) _
        have hRpow : PublicInput.R (optInputOf x) ≤ 2 ^ (Nat.log 2 (n + m + U + 2) + 2) := by
          calc PublicInput.R (optInputOf x) ≤ 2 * (n + m + U + 2) := hR_le
            _ ≤ 2 * 2 ^ (Nat.log 2 (n + m + U + 2) + 1) := Nat.mul_le_mul_left 2 hlt.le
            _ = 2 ^ (Nat.log 2 (n + m + U + 2) + 2) := by
                rw [Nat.pow_add, Nat.pow_add]; ring
        have hcl := (Nat.clog_le_iff_le_pow (by decide)).mpr hRpow
        omega
      have hsz_eq : PublicInput.size (optInputOf x) = (n + m + 1) * (U / eps + 1) ^ 7 := by
        change ((optInputOf x).1.n + (optInputOf x).1.m + 1) * ((optInputOf x).1.U / (optInputOf x).1.eps + 1) ^ 7 = _
        rw [hdata]; rfl
      have heval_le : ∀ (B : Budget), B.degree ≤ dBase →
          B.eval (optInputOf x) ≤ B.factor * 6 ^ dBase * (n + m + 1) * (U / eps + 1) ^ 7 *
            (Nat.log 2 (n + m + U + 2) + 1) ^ dBase := by
        intro B hBd
        unfold Budget.eval; rw [hsz_eq]
        have hpowB : (BlockConvexFlow.Word.logScale (optInputOf x)) ^ B.degree ≤
            6 ^ dBase * (Nat.log 2 (n + m + U + 2) + 1) ^ dBase := by
          calc _ ≤ (6 * (Nat.log 2 (n + m + U + 2) + 1)) ^ B.degree := Nat.pow_le_pow_left hlogS_le _
            _ ≤ (6 * (Nat.log 2 (n + m + U + 2) + 1)) ^ dBase := Nat.pow_le_pow_right (by omega) hBd
            _ = 6 ^ dBase * (Nat.log 2 (n + m + U + 2) + 1) ^ dBase := Nat.mul_pow _ _ _
        calc B.factor * ((n + m + 1) * (U / eps + 1) ^ 7) * (BlockConvexFlow.Word.logScale (optInputOf x)) ^ B.degree
            ≤ B.factor * ((n + m + 1) * (U / eps + 1) ^ 7) * (6 ^ dBase * (Nat.log 2 (n + m + U + 2) + 1) ^ dBase) :=
              Nat.mul_le_mul_left _ hpowB
          _ = B.factor * 6 ^ dBase * (n + m + 1) * (U / eps + 1) ^ 7 * (Nat.log 2 (n + m + U + 2) + 1) ^ dBase := by ring
      have h6_le : 6 ^ dBase ≤ 6 ^ dTot := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
      have htime_b : FLog * (Nat.log 2 (n + m + U + 2) + 1) * time.eval (optInputOf x) ≤
          FLog * time.factor * 6 ^ dTot * (n + m + 1) * (U / eps + 1) ^ 7 *
            (Nat.log 2 (n + m + U + 2) + 1) ^ dTot := by
        have ht0 := heval_le time (le_trans (le_max_left _ _) (le_max_left _ _))
        calc FLog * (Nat.log 2 (n + m + U + 2) + 1) * time.eval (optInputOf x)
            ≤ FLog * (Nat.log 2 (n + m + U + 2) + 1) *
                (time.factor * 6 ^ dBase * (n + m + 1) * (U / eps + 1) ^ 7 *
                  (Nat.log 2 (n + m + U + 2) + 1) ^ dBase) := Nat.mul_le_mul_left _ ht0
          _ = FLog * time.factor * 6 ^ dBase * (n + m + 1) * (U / eps + 1) ^ 7 *
                ((Nat.log 2 (n + m + U + 2) + 1) ^ dBase * (Nat.log 2 (n + m + U + 2) + 1)) := by ring
          _ = FLog * time.factor * 6 ^ dBase * (n + m + 1) * (U / eps + 1) ^ 7 *
                (Nat.log 2 (n + m + U + 2) + 1) ^ dTot := by rw [← pow_succ]
          _ ≤ FLog * time.factor * 6 ^ dTot * (n + m + 1) * (U / eps + 1) ^ 7 *
                (Nat.log 2 (n + m + U + 2) + 1) ^ dTot := by
              have h1 := Nat.mul_le_mul_left (FLog * time.factor) h6_le
              have h2 := Nat.mul_le_mul_right ((n + m + 1) * (U / eps + 1) ^ 7 * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot) h1
              calc _ = FLog * time.factor * 6 ^ dBase * ((n + m + 1) * (U / eps + 1) ^ 7 * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot) := by ring
                _ ≤ FLog * time.factor * 6 ^ dTot * ((n + m + 1) * (U / eps + 1) ^ 7 * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot) := h2
                _ = _ := by ring
      have hbits_b : bits.eval (optInputOf x) ≤
          bits.factor * 6 ^ dTot * (n + m + 1) * (U / eps + 1) ^ 7 *
            (Nat.log 2 (n + m + U + 2) + 1) ^ dTot := by
        have hb0 := heval_le bits (le_trans (le_max_right _ _) (le_max_left _ _))
        have hlg_le : (Nat.log 2 (n + m + U + 2) + 1) ^ dBase ≤ (Nat.log 2 (n + m + U + 2) + 1) ^ dTot :=
          Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
        calc bits.eval (optInputOf x)
            ≤ bits.factor * 6 ^ dBase * (n + m + 1) * (U / eps + 1) ^ 7 * (Nat.log 2 (n + m + U + 2) + 1) ^ dBase := hb0
          _ ≤ bits.factor * 6 ^ dTot * (n + m + 1) * (U / eps + 1) ^ 7 * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h6_le))) hlg_le
      have hr_le : r x ≤ bits.eval (optInputOf x) := by unfold r optBitsOf; rw [if_pos hval]
      have hlogIn_le := logInputSize_le_of_sq x (n + m + U + 2) (by omega) (validOpt_inputMetric_le x hval)
      have hlogIn_pow : (if r x = 0 then 0 else TDMachine.logInputSize x) ≤
          6 * (n + m + 1) * (U / eps + 1) ^ 7 * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot := by
        have hlin : Nat.log 2 (n + m + U + 2) + 1 ≤ (Nat.log 2 (n + m + U + 2) + 1) ^ dTot := by
          simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < Nat.log 2 (n + m + U + 2) + 1 by omega)
            (show 1 ≤ dTot by omega)
        have h1 : 6 * (Nat.log 2 (n + m + U + 2) + 1) ≤
            6 * (n + m + 1) * (U / eps + 1) ^ 7 * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot := by
          calc 6 * (Nat.log 2 (n + m + U + 2) + 1)
              ≤ 6 * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot := Nat.mul_le_mul_left 6 hlin
            _ ≤ 6 * ((n + m + 1) * (U / eps + 1) ^ 7) * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot := by
                rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 6 (Nat.le_mul_of_pos_left _ hsz_ge1)
            _ = 6 * (n + m + 1) * (U / eps + 1) ^ 7 * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot := by ring
        split_ifs <;> omega
      have hconst_b : cInv + 16 * (optMetaOf x).length + 33 ≤
          (cInv + 130) * (n + m + 1) * (U / eps + 1) ^ 7 * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot := by
        have h1 : cInv + 16 * (optMetaOf x).length + 33 ≤ cInv + 130 := by omega
        calc cInv + 16 * (optMetaOf x).length + 33 ≤ cInv + 130 := h1
          _ ≤ (cInv + 130) * ((n + m + 1) * (U / eps + 1) ^ 7 * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot) :=
              Nat.le_mul_of_pos_right _ (Nat.mul_pos hsz_ge1 hpow_pos)
          _ = (cInv + 130) * (n + m + 1) * (U / eps + 1) ^ 7 * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot := by ring
      have hK_split : budget x =
          FLog * time.factor * 6 ^ dTot * (n + m + 1) * (U / eps + 1) ^ 7 * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot +
          bits.factor * 6 ^ dTot * (n + m + 1) * (U / eps + 1) ^ 7 * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot +
          (6 ^ dTot + FLog * time.eval (⟨DirectedSpectralData.emptyData, DirectedSpectralData.emptyData_valid⟩ : SpectralSolveInput)) *
            (n + m + 1) * (U / eps + 1) ^ 7 * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot +
          17 * (n + m + 1) * (U / eps + 1) ^ 7 * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot +
          6 * (n + m + 1) * (U / eps + 1) ^ 7 * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot +
          (cInv + 130) * (n + m + 1) * (U / eps + 1) ^ 7 * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot +
          7 * (n + m + 1) * (U / eps + 1) ^ 7 * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot := by
        dsimp only [budget, K0]; ring
      have hsol_eq : solTime x =
          FLog * (Nat.log 2 (n + m + U + 2) + 1) * time.eval (optInputOf x) +
            cInv + 16 * (optMetaOf x).length + 32 := rfl
      rw [hsol_eq]; omega
    · have hr0 : r x = 0 := by unfold r optBitsOf; rw [if_neg hval]
      have hxi0 : optInputOf x = ⟨DirectedSpectralData.emptyData, DirectedSpectralData.emptyData_valid⟩ := by
        apply Subtype.ext; unfold optInputOf; rw [dif_neg hval]
      have hsol_eq : solTime x =
          FLog * (Nat.log 2 (n + m + U + 2) + 1) * time.eval (optInputOf x) +
            cInv + 16 * (optMetaOf x).length + 32 := rfl
      rw [hsol_eq, hr0, hxi0]; simp only [↓reduceIte, Nat.add_zero]
      have hlin : Nat.log 2 (n + m + U + 2) + 1 ≤ (Nat.log 2 (n + m + U + 2) + 1) ^ dTot := by
        simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < Nat.log 2 (n + m + U + 2) + 1 by omega)
          (show 1 ≤ dTot by omega)
      have htime_inv : FLog * (Nat.log 2 (n + m + U + 2) + 1) *
          time.eval (⟨DirectedSpectralData.emptyData, DirectedSpectralData.emptyData_valid⟩ : SpectralSolveInput) ≤
          FLog * time.eval (⟨DirectedSpectralData.emptyData, DirectedSpectralData.emptyData_valid⟩ : SpectralSolveInput) *
            (n + m + 1) * (U / eps + 1) ^ 7 * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot := by
        calc FLog * (Nat.log 2 (n + m + U + 2) + 1) *
              time.eval (⟨DirectedSpectralData.emptyData, DirectedSpectralData.emptyData_valid⟩ : SpectralSolveInput)
            = FLog * time.eval (⟨DirectedSpectralData.emptyData, DirectedSpectralData.emptyData_valid⟩ : SpectralSolveInput) *
                (Nat.log 2 (n + m + U + 2) + 1) := by ring
          _ ≤ FLog * time.eval (⟨DirectedSpectralData.emptyData, DirectedSpectralData.emptyData_valid⟩ : SpectralSolveInput) *
                ((n + m + 1) * (U / eps + 1) ^ 7 * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot) :=
              Nat.mul_le_mul_left _ (hlin.trans (Nat.le_mul_of_pos_left _ hsz_ge1))
          _ = _ := by ring
      have hconst_b : cInv + 16 * (optMetaOf x).length + 33 ≤
          (cInv + 140) * (n + m + 1) * (U / eps + 1) ^ 7 * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot := by
        have h1 : cInv + 16 * (optMetaOf x).length + 33 ≤ cInv + 140 := by omega
        calc _ ≤ cInv + 140 := h1
          _ ≤ (cInv + 140) * ((n + m + 1) * (U / eps + 1) ^ 7 * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot) :=
              Nat.le_mul_of_pos_right _ (Nat.mul_pos hsz_ge1 hpow_pos)
          _ = _ := by ring
      have hK_split : budget x =
          (FLog * time.factor + bits.factor + 1) * 6 ^ dTot * (n + m + 1) * (U / eps + 1) ^ 7 *
            (Nat.log 2 (n + m + U + 2) + 1) ^ dTot +
          FLog * time.eval (⟨DirectedSpectralData.emptyData, DirectedSpectralData.emptyData_valid⟩ : SpectralSolveInput) *
            (n + m + 1) * (U / eps + 1) ^ 7 * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot +
          17 * (n + m + 1) * (U / eps + 1) ^ 7 * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot +
          (cInv + 140) * (n + m + 1) * (U / eps + 1) ^ 7 * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot +
          3 * (n + m + 1) * (U / eps + 1) ^ 7 * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot := by
        dsimp only [budget, K0]; ring
      omega
  let badPub : ∀ x : PubOptInput, (Fin (r x) → Fin 2) → Prop := fun x b =>
    if hval : isValidOpt x = true then
      have hr_eq : r x = bits.eval (optInputOf x) := by unfold r optBitsOf; rw [if_pos hval]
      badSol ⟨optInputOf x, fun i => b (i.cast hr_eq.symm)⟩
    else False
  obtain ⟨Cmc, hMC⟩ := solvableMonteCarlo_of_certificate
    (pre := preOptProg bits) (post := postOptProg)
    (preOptProg_wf bits) postOptProg_wf
    r innerIn fSol postOptOut
    (WPreOpt bits)
    (fun x => (60 + 12 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
      (if r x = 0 then 0 else TDMachine.logInputSize x) + 1))
    (60 + 12 * bits.degree)
    (fun x => le_trans (by omega : 1 ≤ 200) (le_trans (by omega) (le_max_right _ _)))
    (fun _ => le_rfl)
    (fun x => preOptProg_exec bits x)
    certP
    WPost 120
    (fun _ => by dsimp only [WPost]; omega)
    (fun x b => by
      have hmet := hMetIn x b
      have hout := hOutP (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val)
      have hWlt : (inputMetric (optMetaOf x, run (optInnerInOf x, List.ofFn fun i : Fin (r x) => (b i).val)) + 2) ^ 2 + 20 < WPost x := by
        have hpad := inputMetric_le_padded (optMetaOf x) (run (optInnerInOf x, List.ofFn fun i : Fin (r x) => (b i).val))
        have h1 : inputMetric (fSol (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val)) ≤
            Cout * (BIn x + 2) ^ dout :=
          hout.trans (Nat.mul_le_mul_left Cout (Nat.pow_le_pow_left (Nat.add_le_add_right hmet 2) dout))
        have h1' : inputMetric (optMetaOf x, run (optInnerInOf x, List.ofFn fun i : Fin (r x) => (b i).val)) ≤
            Cout * (BIn x + 2) ^ dout := hpad.trans h1
        have h2 := Nat.pow_le_pow_left
          (show inputMetric (optMetaOf x, run (optInnerInOf x, List.ofFn fun i : Fin (r x) => (b i).val)) + 2 ≤
            Cout * (BIn x + 2) ^ dout + 2 by omega) 2
        dsimp only [WPost]; omega
      by_cases hval : isValidOpt x = true
      · have hm : optMetaOf x = [1, x.1] := by unfold optMetaOf; rw [if_pos hval]
        simpa only [fSol, innerIn, hm] using
          postOptProg_exec (W := WPost x) (v := 1) (n := x.1) (Or.inr rfl)
            (run (optInnerInOf x, List.ofFn fun i : Fin (r x) => (b i).val))
            (by simpa only [hm] using hWlt)
      · have hm : optMetaOf x = [0, 0] := by unfold optMetaOf; rw [if_neg hval]
        simpa only [fSol, innerIn, hm] using
          postOptProg_exec (W := WPost x) (v := 0) (n := 0) (Or.inl rfl)
            (run (optInnerInOf x, List.ofFn fun i : Fin (r x) => (b i).val))
            (by simpa only [hm] using hWlt))
    hPostPoly solTime hSolTime budget hbudget
    (spec 256)
    (fun ⟨n, m, _, _, _, _, _, U, _, _⟩ => 1 / ((n + m + U + 2 : ℚ)) ^ a)
    badPub
    (fun x b hnb => by
      apply hspec 256 x _
      rcases x with ⟨n, m, G, piW, cVNum, cENum, κ, U, eps, delta⟩
      intro hvp he1 heU
      have hval : isValidOpt ⟨n, m, G, piW, cVNum, cENum, κ, U, eps, delta⟩ = true := by
        simp [isValidOpt, hvp, he1, heU]
      have hr_eq : r ⟨n, m, G, piW, cVNum, cENum, κ, U, eps, delta⟩ =
          bits.eval (optInputOf ⟨n, m, G, piW, cVNum, cENum, κ, U, eps, delta⟩) := by
        unfold r optBitsOf; rw [if_pos hval]
      let t : BlockConvexFlow.Word.Trial SpectralSolveInput bits.eval :=
        ⟨optInputOf ⟨n, m, G, piW, cVNum, cENum, κ, U, eps, delta⟩, fun i => b (i.cast hr_eq.symm)⟩
      have hnb' : ¬ badSol t := by simpa [badPub, hval, t] using hnb
      have hbits_eq : (List.ofFn fun i : Fin (r ⟨n, m, G, piW, cVNum, cENum, κ, U, eps, delta⟩) => (b i).val) =
          (List.ofFn t.bits).map Fin.val := by
        apply List.ext_getElem (by simp [hr_eq, t]); intro i _ _
        simp only [t, List.getElem_map, List.getElem_ofFn]; rfl
      obtain ⟨_, hacc⟩ := hsol t hnb'
      dsimp only [t] at hacc
      rw [← hbits_eq] at hacc
      set out := run (optInnerInOf ⟨n, m, G, piW, cVNum, cENum, κ, U, eps, delta⟩,
        List.ofFn fun i : Fin (r ⟨n, m, G, piW, cVNum, cENum, κ, U, eps, delta⟩) => (b i).val) with hout_def
      change (optInputOf ⟨n, m, G, piW, cVNum, cENum, κ, U, eps, delta⟩).accepts out at hacc
      have hdata : (optInputOf ⟨n, m, G, piW, cVNum, cENum, κ, U, eps, delta⟩).1 =
          (mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta).toSpectralData eps := by
        unfold optInputOf; rw [dif_pos hval]
      have hxi : optInputOf ⟨n, m, G, piW, cVNum, cENum, κ, U, eps, delta⟩ =
          ⟨(mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta).toSpectralData eps,
            (mkCutData_valid _ _ _ _ _ _ _ hvp).toSpectralData_valid he1 heU⟩ := Subtype.ext hdata
      rw [hxi] at hacc
      obtain ⟨hDpos, hfl2, hk1, hplen, hcent, hnpos, hbal, hcost, hgam⟩ := hacc
      have hpiS : (((mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta).toSpectralData eps).toMeasure
          ((mkCutData_valid _ _ _ _ _ _ _ hvp).toSpectralData_valid he1 heU)).weight = decodeMeasure' piW := by
        funext v
        unfold DirectedSpectralData.toMeasure DirectedSpectralData.piTotal DirectedCutData.toSpectralData
          mkCutData decodeMeasure'
        push_cast; rfl
      rcases hout_eq_tup : out with ⟨flag, D, flows, prices⟩
      rw [hout_eq_tup] at hDpos hfl2 hk1 hplen hcent hnpos hbal hcost hgam
      set k := (flows.getD 1 (0, 0)).1
      have hDne : D ≠ 0 := Nat.ne_of_gt hDpos
      let mkQ (p : ℕ × ℕ) : ℚ := ((p.1 : ℤ) - (p.2 : ℤ)) / (D : ℤ)
      have hmkQ_cast : ∀ p : ℕ × ℕ, ((mkQ p : ℚ) : ℝ) = ((p.1 : ℝ) - p.2) / D := by
        intro p; dsimp only [mkQ]; push_cast; rfl
      have hmeta : optMetaOf ⟨n, m, G, piW, cVNum, cENum, κ, U, eps, delta⟩ = [1, n] := by
        unfold optMetaOf; rw [if_pos hval]
      have hout_eq : postOptOut (fSol (innerIn ⟨n, m, G, piW, cVNum, cENum, κ, U, eps, delta⟩,
          List.ofFn fun i => (b i).val)) =
          ⟨n, k, mkQ (flows.getD 0 (0, 0)), fun v j => mkQ (prices.getD (v.val * k + j.val) (0, 0))⟩ := by
        have hk1' : 1 ≤ k := hk1
        have hplen' : prices.length = n * k := hplen
        change postOptOut (optMetaOf _, PaddedInnerOut.mk out) = _
        rw [hmeta, hout_eq_tup]
        simp only [postOptOut, k, hDne, hfl2, hk1', hplen', and_self, ↓reduceIte, mkQ]
      have hfR_eq : (fun v : Fin n => fun j : Fin k => ((mkQ (prices.getD (v.val * k + j.val) (0, 0)) : ℚ) : ℝ)) =
          Word.Output.embedding (n := n) (flag, D, flows, prices) := by
        funext v j; exact hmkQ_cast _
      have hGam_eq : ((mkQ (flows.getD 0 (0, 0)) : ℚ) : ℝ) =
          Word.Output.gammaHat (flag, D, flows, prices) := hmkQ_cast _
      refine ⟨k, mkQ (flows.getD 0 (0, 0)), fun v j => mkQ (prices.getD (v.val * k + j.val) (0, 0)),
        hout_eq, hk1, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hfR_eq]; exact hpiS ▸ hcent
      · rw [hfR_eq]; exact hpiS ▸ hnpos
      · rw [hfR_eq]
        have hek := mkCutData_effKappa_eq G piW cVNum cENum κ U delta hvp
        have hbal_eq : 8 * ((mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta).toSpectralData eps).effKappa /
            (((mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta).toSpectralData eps).ε / 32) =
            256 * effKappa' piW κ / ((eps : ℝ) / U) := by
          have : ((mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta).toSpectralData eps).effKappa = effKappa' piW κ := hek
          rw [this]; unfold DirectedSpectralData.ε DirectedCutData.toSpectralData mkCutData; ring
        rw [hbal_eq] at hbal
        exact ⟨hpiS ▸ hbal.1.1, hpiS ▸ hbal.1.2, hpiS ▸ hbal.2⟩
      · rw [hfR_eq, hGam_eq, embedCost'_eq G piW cVNum cENum κ U delta hvp]
        exact hpiS ▸ hcost
      · rw [hGam_eq, targetGamma'_eq G piW cVNum cENum κ U delta hvp]
        have hm_eq : ((mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta).toSpectralData eps).toMeasure
              ((mkCutData_valid _ _ _ _ _ _ _ hvp).toSpectralData_valid he1 heU) =
            (mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta).toMeasure
              (mkCutData_valid _ _ _ _ _ _ _ hvp) := by
          cases h1 : ((mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta).toSpectralData eps).toMeasure
              ((mkCutData_valid _ _ _ _ _ _ _ hvp).toSpectralData_valid he1 heU)
          cases h2 : (mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta).toMeasure
              (mkCutData_valid _ _ _ _ _ _ _ hvp)
          congr 1
          have hpiC := mkCutData_measure_eq G piW cVNum cENum κ U delta hvp
          rw [h1] at hpiS; rw [h2] at hpiC
          exact hpiS.trans hpiC.symm
        have hc_eq : ((mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta).toSpectralData eps).toCapacities
              ((mkCutData_valid _ _ _ _ _ _ _ hvp).toSpectralData_valid he1 heU) =
            (mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta).toCapacities
              (mkCutData_valid _ _ _ _ _ _ _ hvp) := by
          cases h1 : ((mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta).toSpectralData eps).toCapacities
              ((mkCutData_valid _ _ _ _ _ _ _ hvp).toSpectralData_valid he1 heU)
          cases h2 : (mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta).toCapacities
              (mkCutData_valid _ _ _ _ _ _ _ hvp)
          congr 1
          · have h1w : (((mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta).toSpectralData eps).toCapacities
                ((mkCutData_valid _ _ _ _ _ _ _ hvp).toSpectralData_valid he1 heU)).cV =
              ((mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta).toCapacities
                (mkCutData_valid _ _ _ _ _ _ _ hvp)).cV := rfl
            rw [h1, h2] at h1w; exact h1w
          · have h1w : (((mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta).toSpectralData eps).toCapacities
                ((mkCutData_valid _ _ _ _ _ _ _ hvp).toSpectralData_valid he1 heU)).cE =
              ((mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta).toCapacities
                (mkCutData_valid _ _ _ _ _ _ _ hvp)).cE := rfl
            rw [h1, h2] at h1w; exact h1w
        have ht_eq : ((mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta).toSpectralData eps).targetGamma
            ((mkCutData_valid _ _ _ _ _ _ _ hvp).toSpectralData_valid he1 heU) =
            (mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta).targetGamma
              (mkCutData_valid _ _ _ _ _ _ _ hvp) := by
          unfold DirectedCutData.targetGamma DirectedSpectralData.targetGamma
          rw [hm_eq, hc_eq]; rfl
        have hε_eq : ((mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta).toSpectralData eps).ε = (eps : ℝ) / U := rfl
        have hδ_eq : ((mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta).toSpectralData eps).δ = (delta : ℝ) / U := rfl
        rw [ht_eq, hε_eq, hδ_eq] at hgam
        exact hgam)
    (fun x => by
      by_cases hval : isValidOpt x = true
      · have hr_eq : r x = bits.eval (optInputOf x) := by unfold r optBitsOf; rw [if_pos hval]
        have hcard : (Finset.univ.filter (fun b : Fin (r x) → Fin 2 => badPub x b)).card =
            (Finset.univ.filter (fun b : Fin (bits.eval (optInputOf x)) → Fin 2 => badSol ⟨optInputOf x, b⟩)).card := by
          refine Finset.card_bij (fun b _ => fun i => b (i.cast hr_eq.symm)) ?_ ?_ ?_
          · intro b hb; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simpa [badPub, hval] using (Finset.mem_filter.mp hb).2
          · intro b1 _ b2 _ heq; funext j; simpa using congrFun heq (j.cast hr_eq)
          · intro b hb; refine ⟨fun j => b (j.cast hr_eq), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, funext fun i => by simp⟩
            simpa [badPub, hval] using (Finset.mem_filter.mp hb).2
        have hfp : ((Finset.univ.filter (fun b : Fin (r x) → Fin 2 => badPub x b)).card : ℚ) / 2 ^ r x =
            BlockConvexFlow.Word.failureProbability badSol (optInputOf x) := by
          rw [hcard, hr_eq]; rfl
        rw [hfp]
        refine (hfail (optInputOf x)).trans ?_
        rcases x with ⟨n, m, G, piW, cV, cE, κ, U, eps, delta⟩
        obtain ⟨hvp, _, _⟩ : ValidCutProp G piW cV cE κ U delta ∧ 1 ≤ eps ∧ eps ≤ U := by simpa [isValidOpt] using hval
        have hR_ge : (n + m + U + 2 : ℚ) ≤ (PublicInput.R (optInputOf ⟨n, m, G, piW, cV, cE, κ, U, eps, delta⟩) : ℚ) := by
          have hdata : (optInputOf ⟨n, m, G, piW, cV, cE, κ, U, eps, delta⟩).1 =
              (mkCutData G hvp.2.1 piW cV cE κ U delta).toSpectralData eps := by
            unfold optInputOf; rw [dif_pos hval]
          change _ ≤ ((optInputOf ⟨n, m, G, piW, cV, cE, κ, U, eps, delta⟩).1.R : ℚ)
          rw [hdata]; unfold DirectedSpectralData.R; simp [DirectedCutData.toSpectralData, mkCutData]
          exact_mod_cast (by omega : n + m + U + 2 ≤ 2 * (2 + n + m + U))
        have hpos : (0 : ℚ) < ((n + m + U + 2 : ℚ)) ^ a := by positivity
        exact one_div_le_one_div_of_le hpos (pow_le_pow_left₀ (by positivity) hR_ge a)
      · have hemp : Finset.univ.filter (fun b : Fin (r x) → Fin 2 => badPub x b) = ∅ := by
          ext b; simp [badPub, hval]
        rw [hemp]; simp; positivity)
  refine ⟨Cmc * K0, dTot, ?_⟩
  have htp_eq : (fun x : PubOptInput =>
        ({ time := Cmc * budget x,
           successProb := 1 - ((1 / ((x.1 + x.2.1 + x.2.2.2.2.2.2.2.1 + 2 : ℚ)) ^ a : ℚ) : ℝ) } : TimeProb)) =
      (fun ⟨n, m, _, _, _, _, _, U, eps, _⟩ =>
        { time := Cmc * K0 * (n + m + 1) * (U / eps + 1) ^ 7 * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot
          successProb := 1 - 1 / ((n + m + U + 2 : ℝ)) ^ a }) := by
    funext ⟨n, m, _, _, _, _, _, U, eps, _⟩; congr 1
    · dsimp only [budget]; ring
    · push_cast; rfl
  rw [← htp_eq]
  exact hMC

/-! ## 6. Top-level theorems 2–8 (directed cuts & separator comparison) -/

private theorem postCutOut_valid_eq (x : PubCutInput) (out : InnerOut)
    (hval : isValidCut x = true) (hlen : out.2.2.1.length = x.1) :
    postCutOut (cutMetaOf x, out) = ⟨x.1, (Word.Output.cutSet (n := x.1) out : Set (Fin x.1))⟩ := by
  rcases out with ⟨flag, D, flows, prices⟩
  have hm : cutMetaOf x = [1, x.1] := by unfold cutMetaOf; rw [if_pos hval]
  rw [hm]; simp only [postCutOut, hlen, ↓reduceIte]
  congr 1; ext v; simp [Word.Output.cutSet]

theorem directedSpectralCut
    (spec : ℝ → ℝ → IOSpec PubCutInput PubCutOutput)
    (hspec : ∀ C c x y,
      (let ⟨n, m, G, piW, cVNum, cENum, κ, U, delta⟩ := x
       ValidCutProp G piW cVNum cENum κ U delta →
         let π := decodeMeasure' piW
         let cV := decodeCap' U cVNum
         let cE := decodeCap' U cENum
         let κR : Option ℝ := κ.map fun p => (p.1 : ℝ) / p.2
         ∃ S : Set (Fin n), y = ⟨n, S⟩ ∧
           c / effKappa' piW κ ≤ min (measure' π S) (measure' π Sᶜ) ∧
           expansion' G π cV cE S ≤
             C * Real.sqrt (targetGamma' G π cV cE κR * capRatioMax' G π cV cE *
               ballEntropyProfile' π (shadowGraph' G cV cE)) + C * ((delta : ℝ) / U)) →
      (spec C c).valid x y) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ a : ℕ, ∃ K d,
      TDWordRAM.withDivision.randomized.SolvableMonteCarlo (spec C c)
        (fun ⟨n, m, _, _, _, _, _, U, _⟩ =>
          { time := K * (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ d
            successProb := 1 - 1 / ((n + m + U + 2 : ℝ)) ^ a }) := by
  refine ⟨Word.cutExpansionConst, 1 / Word.cutBalanceConst, by norm_num [Word.cutExpansionConst],
    by norm_num [Word.cutBalanceConst], fun a =>
    solvable_directedCut_of_accepts (tDirectedSpectralCut a) ?_
      (fun x hnv => hspec _ _ x _ (fun hv => by
        have ht : isValidCut x = true := by rcases x with ⟨_,_,_,_,_,_,_,_,_⟩; simpa [isValidCut] using hv
        rw [hnv] at ht; cases ht))
      (fun x y hnv => hspec _ _ x y (fun hv => by
        have ht : isValidCut x = true := by rcases x with ⟨_,_,_,_,_,_,_,_,_⟩; simpa [isValidCut] using hv
        rw [hnv] at ht; cases ht))⟩
  intro x out hval _ hacc
  apply hspec _ _ x _
  rcases x with ⟨n, m, G, piW, cVNum, cENum, κ, U, delta⟩
  intro hvp
  have hxi : cutInputOf ⟨n, m, G, piW, cVNum, cENum, κ, U, delta⟩ =
      ⟨mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta, mkCutData_valid _ _ _ _ _ _ _ hvp⟩ :=
    Subtype.ext (by unfold cutInputOf; rw [dif_pos hval])
  rw [hxi] at hacc
  obtain ⟨hlen, hbal, hexp⟩ := hacc
  refine ⟨(Word.Output.cutSet (n := n) out : Set (Fin n)), postCutOut_valid_eq _ out hval hlen, ?_, ?_⟩
  · rw [← mkCutData_measure_eq G piW cVNum cENum κ U delta hvp, measure'_coe, measure'_compl_coe,
      ← mkCutData_effKappa_eq G piW cVNum cENum κ U delta hvp, div_div]
    exact hbal
  · rw [expansion'_coe G piW cVNum cENum κ U delta hvp,
      targetGamma'_eq G piW cVNum cENum κ U delta hvp,
      capRatioMax'_eq G piW cVNum cENum κ U delta hvp,
      shadowGraph'_eq G piW cVNum cENum κ U delta hvp,
      ← mkCutData_measure_eq G piW cVNum cENum κ U delta hvp,
      ballEntropyProfile'_eq]
    exact hexp

theorem directedBalancedExpansionCut
    (spec : ℝ → ℝ → IOSpec PubCutInput PubCutOutput)
    (hspec : ∀ C c x y,
      (let ⟨n, m, G, piW, cVNum, cENum, κ, U, delta⟩ := x
       ValidCutProp G piW cVNum cENum κ U delta →
         let π := decodeMeasure' piW
         let cV := decodeCap' U cVNum
         let cE := decodeCap' U cENum
         ∃ S : Set (Fin n), y = ⟨n, S⟩ ∧
           ∀ {α : ℝ} {num den : ℕ}, 0 < α → κ = some (num, den) → (num : ℝ) / den = 1 / α →
             (∃ S₀ : Set (Fin n), α ≤ measure' π S₀ ∧ α ≤ measure' π S₀ᶜ) →
             c * α ≤ min (measure' π S) (measure' π Sᶜ) ∧
             expansion' G π cV cE S ≤
               C * Real.sqrt (balancedExpansion' α G π cV cE * capRatioMax' G π cV cE *
                 ballEntropyProfile' π (shadowGraph' G cV cE)) + C * ((delta : ℝ) / U)) →
      (spec C c).valid x y) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ a : ℕ, ∃ K d,
      TDWordRAM.withDivision.randomized.SolvableMonteCarlo (spec C c)
        (fun ⟨n, m, _, _, _, _, _, U, _⟩ =>
          { time := K * (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ d
            successProb := 1 - 1 / ((n + m + U + 2 : ℝ)) ^ a }) := by
  classical
  refine ⟨2 * Word.cutExpansionConst, 1 / Word.cutBalanceConst, by norm_num [Word.cutExpansionConst],
    by norm_num [Word.cutBalanceConst], fun a =>
    solvable_directedCut_of_accepts (tDirectedSpectralCut_vs_balancedExpansion_thm a) ?_
      (fun x hnv => hspec _ _ x _ (fun hv => by
        have ht : isValidCut x = true := by rcases x with ⟨_,_,_,_,_,_,_,_,_⟩; simpa [isValidCut] using hv
        rw [hnv] at ht; cases ht))
      (fun x y hnv => hspec _ _ x y (fun hv => by
        have ht : isValidCut x = true := by rcases x with ⟨_,_,_,_,_,_,_,_,_⟩; simpa [isValidCut] using hv
        rw [hnv] at ht; cases ht))⟩
  intro x out hval _ hacc
  apply hspec _ _ x _
  rcases x with ⟨n, m, G, piW, cVNum, cENum, κ, U, delta⟩
  intro hvp
  have hxi : cutInputOf ⟨n, m, G, piW, cVNum, cENum, κ, U, delta⟩ =
      ⟨mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta, mkCutData_valid _ _ _ _ _ _ _ hvp⟩ :=
    Subtype.ext (by unfold cutInputOf; rw [dif_pos hval])
  rw [hxi] at hacc
  dsimp only at hacc
  obtain ⟨hacc0, himp⟩ := hacc
  refine ⟨(Word.Output.cutSet (n := n) out : Set (Fin n)), postCutOut_valid_eq _ out hval hacc0.1, ?_⟩
  intro α num den hα hκ hnd ⟨S₀, hS0, hS0c⟩
  obtain ⟨hd1, _, hdn, _, _⟩ := hvp.2.2.2.2.2.2.2.2.2.2 num den hκ
  have hkn : (mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta).kappaNum ≠ 0 := by
    simp [mkCutData, hκ]; omega
  have hκeq : (mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta).κ = 1 / α := by
    simpa [DirectedCutData.κ, mkCutData, hκ] using hnd
  have hpi := mkCutData_measure_eq G piW cVNum cENum κ U delta hvp
  have hex : ∃ S₀' : Finset (Fin n),
      α ≤ ((mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta).toMeasure (mkCutData_valid _ _ _ _ _ _ _ hvp)).measure S₀' ∧
      α ≤ ((mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta).toMeasure (mkCutData_valid _ _ _ _ _ _ _ hvp)).measure S₀'ᶜ := by
    let S₀f : Finset (Fin n) := S₀.toFinite.toFinset
    have hS : (S₀f : Set (Fin n)) = S₀ := Set.Finite.coe_toFinset _
    refine ⟨S₀f, ?_, ?_⟩
    · exact (mkCutData_measure_coe G piW cVNum cENum κ U delta hvp S₀f) ▸ (hS.symm ▸ hS0)
    · exact (mkCutData_measure_compl_coe G piW cVNum cENum κ U delta hvp S₀f) ▸ (hS.symm ▸ hS0c)
  obtain ⟨hbal, hexp⟩ := himp hα hkn hκeq hex
  have hδ_eq : (mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta).δ = (delta : ℝ) / U := rfl
  rw [hδ_eq] at hexp
  refine ⟨?_, ?_⟩
  · rw [mkCutData_measure_coe G piW cVNum cENum κ U delta hvp,
      mkCutData_measure_compl_coe G piW cVNum cENum κ U delta hvp]
    exact (show 1 / Word.cutBalanceConst * α = α / Word.cutBalanceConst by ring).trans_le hbal
  · rw [expansion'_coe G piW cVNum cENum κ U delta hvp,
      balancedExpansion'_eq α G piW cVNum cENum κ U delta hvp,
      capRatioMax'_eq G piW cVNum cENum κ U delta hvp,
      shadowGraph'_eq G piW cVNum cENum κ U delta hvp,
      ← hpi, ballEntropyProfile'_eq]
    have hδ : (0 : ℝ) ≤ (delta : ℝ) / U := by positivity
    have hce : (0 : ℝ) ≤ Word.cutExpansionConst := by norm_num [Word.cutExpansionConst]
    refine hexp.trans ?_
    have hstep : Word.cutExpansionConst * ((delta : ℝ) / U) ≤ 2 * Word.cutExpansionConst * ((delta : ℝ) / U) := by
      nlinarith
    exact add_le_add le_rfl hstep

theorem directedEdgeConductanceCut
    (spec : ℝ → ℝ → IOSpec PubCutInput PubCutOutput)
    (hspec : ∀ C c x y,
      (let ⟨n, m, G, piW, cVNum, cENum, κ, U, delta⟩ := x
       ValidCutProp G piW cVNum cENum κ U delta →
         let π := decodeMeasure' piW
         let cV := decodeCap' U cVNum
         let cE := decodeCap' U cENum
         ∃ S : Set (Fin n), y = ⟨n, S⟩ ∧
           ∀ (ω : G.edgeSet → ℝ), (∀ e, 0 < ω e) → (∀ v, 0 < weightedDeg' G ω v) →
             (∀ v, π v = weightedDeg' G ω v / weightedVol' G ω Set.univ) →
             (∀ v, cV v = none) →
             (∀ e, cE e = some (ω e / weightedVol' G ω Set.univ)) →
             ∀ {α : ℝ} {num den : ℕ}, 0 < α → κ = some (num, den) → (num : ℝ) / den = 1 / α →
               (∃ S₀ : Set (Fin n), α ≤ measure' π S₀ ∧ α ≤ measure' π S₀ᶜ) →
               c * α ≤ min (measure' π S) (measure' π Sᶜ) ∧
               directedEdgeConductance' G ω S ≤
                 C * Real.sqrt (balancedExpansion' α G π cV cE) + C * ((delta : ℝ) / U)) →
      (spec C c).valid x y) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ a : ℕ, ∃ K d,
      TDWordRAM.withDivision.randomized.SolvableMonteCarlo (spec C c)
        (fun ⟨n, m, _, _, _, _, _, U, _⟩ =>
          { time := K * (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ d
            successProb := 1 - 1 / ((n + m + U + 2 : ℝ)) ^ a }) := by
  classical
  refine ⟨2 * Word.cutExpansionConst * Real.sqrt (1 / 2 + Real.log 2), 1 / Word.cutBalanceConst,
    by have : 0 < Real.sqrt (1 / 2 + Real.log 2) := Real.sqrt_pos.mpr (by linarith [Real.log_two_gt_d9])
       have : (0 : ℝ) < 2 * Word.cutExpansionConst := by norm_num [Word.cutExpansionConst]
       positivity,
    by norm_num [Word.cutBalanceConst], fun a =>
    solvable_directedCut_of_accepts (tDirectedSpectralCut_edgeConductance_thm a) ?_
      (fun x hnv => hspec _ _ x _ (fun hv => by
        have ht : isValidCut x = true := by rcases x with ⟨_,_,_,_,_,_,_,_,_⟩; simpa [isValidCut] using hv
        rw [hnv] at ht; cases ht))
      (fun x y hnv => hspec _ _ x y (fun hv => by
        have ht : isValidCut x = true := by rcases x with ⟨_,_,_,_,_,_,_,_,_⟩; simpa [isValidCut] using hv
        rw [hnv] at ht; cases ht))⟩
  intro x out hval _ hacc
  apply hspec _ _ x _
  rcases x with ⟨n, m, G, piW, cVNum, cENum, κ, U, delta⟩
  intro hvp
  have hxi : cutInputOf ⟨n, m, G, piW, cVNum, cENum, κ, U, delta⟩ =
      ⟨mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta, mkCutData_valid _ _ _ _ _ _ _ hvp⟩ :=
    Subtype.ext (by unfold cutInputOf; rw [dif_pos hval])
  rw [hxi] at hacc
  dsimp only at hacc
  obtain ⟨hacc0, himp⟩ := hacc
  refine ⟨(Word.Output.cutSet (n := n) out : Set (Fin n)), postCutOut_valid_eq _ out hval hacc0.1, ?_⟩
  intro ω hω hdeg hπ hcV hcE α num den hα hκ hnd ⟨S₀, hS0, hS0c⟩
  let d := mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta
  let hd := mkCutData_valid _ _ _ _ _ _ _ hvp
  let ω' : Fin m → ℝ := fun e => ω (edgeEquiv G (validCut_hE hvp) e)
  have hω' : ∀ e, 0 < ω' e := fun e => hω _
  have hdeg' : ∀ v, 0 < Math.weightedDeg d.toDigraph ω' v := fun v =>
    (weightedDeg'_eq G (validCut_hE hvp) piW cVNum cENum κ U delta ω v) ▸ hdeg v
  have hvolU : weightedVol' G ω Set.univ = Math.weightedVol d.toDigraph ω' Finset.univ := by
    have : (Set.univ : Set (Fin n)) = ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := by ext; simp
    rw [this]; exact weightedVol'_coe G (validCut_hE hvp) piW cVNum cENum κ U delta ω Finset.univ
  have hn0 : 0 < d.n := by change 0 < n; have := hvp.2.2.1; omega
  have hpi := mkCutData_measure_eq G piW cVNum cENum κ U delta hvp
  have hπ' : d.toMeasure hd = Math.edgeMeasure d.toDigraph ω' hn0 hdeg' := by
    cases hm : d.toMeasure hd; cases he : Math.edgeMeasure d.toDigraph ω' hn0 hdeg'
    congr 1; funext v
    have h1 := congrFun hpi v
    rw [hm] at h1; dsimp only at h1
    have hv : weightedDeg' G ω v = Math.weightedDeg d.toDigraph ω' v :=
      weightedDeg'_eq G (validCut_hE hvp) piW cVNum cENum κ U delta ω v
    have h2 : (Math.edgeMeasure d.toDigraph ω' hn0 hdeg').weight v =
        Math.weightedDeg d.toDigraph ω' v / Math.weightedVol d.toDigraph ω' Finset.univ := rfl
    rw [he] at h2
    exact h1.trans ((hπ v).trans ((congrArg₂ (· / ·) hv hvolU).trans h2.symm))
  have hcap' : d.toCapacities hd = Math.edgeCapacities d.toDigraph ω' hn0 hω' hdeg' := by
    cases hc1 : d.toCapacities hd; cases hc2 : Math.edgeCapacities d.toDigraph ω' hn0 hω' hdeg'
    congr 1
    · funext v
      have h1 := congrFun (mkCutData_cV_eq G piW cVNum cENum κ U delta hvp) v
      rw [hc1] at h1; dsimp only at h1; rw [h1, hcV v]
      have h2 : (Math.edgeCapacities d.toDigraph ω' hn0 hω' hdeg').cV v = none := rfl
      rw [hc2] at h2; exact h2.symm
    · funext e
      have h1 := mkCutData_cE_eq G piW cVNum cENum κ U delta hvp e
      rw [hc1] at h1; dsimp only at h1; rw [h1, hcE _, hvolU]
      have h2 : (Math.edgeCapacities d.toDigraph ω' hn0 hω' hdeg').cE e =
          some (ω' e / Math.weightedVol d.toDigraph ω' Finset.univ) := rfl
      rw [hc2] at h2; exact h2.symm
  obtain ⟨hd1, _, hdn, _, _⟩ := hvp.2.2.2.2.2.2.2.2.2.2 num den hκ
  have hkn : d.kappaNum ≠ 0 := by simp [d, mkCutData, hκ]; omega
  have hκeq : d.κ = 1 / α := by simpa [d, DirectedCutData.κ, mkCutData, hκ] using hnd
  have hex : ∃ S₀' : Finset (Fin n), α ≤ (d.toMeasure hd).measure S₀' ∧ α ≤ (d.toMeasure hd).measure S₀'ᶜ := by
    let S₀f : Finset (Fin n) := S₀.toFinite.toFinset
    have hS : (S₀f : Set (Fin n)) = S₀ := Set.Finite.coe_toFinset _
    refine ⟨S₀f, ?_, ?_⟩
    · exact (mkCutData_measure_coe G piW cVNum cENum κ U delta hvp S₀f) ▸ (hS.symm ▸ hS0)
    · exact (mkCutData_measure_compl_coe G piW cVNum cENum κ U delta hvp S₀f) ▸ (hS.symm ▸ hS0c)
  obtain ⟨hbal, hcond⟩ := himp hω' hdeg' hπ' hcap' hα hkn hκeq hex
  have hδ_eq : d.δ = (delta : ℝ) / U := rfl
  rw [hδ_eq] at hcond
  refine ⟨?_, ?_⟩
  · rw [mkCutData_measure_coe G piW cVNum cENum κ U delta hvp,
      mkCutData_measure_compl_coe G piW cVNum cENum κ U delta hvp]
    exact (show 1 / Word.cutBalanceConst * α = α / Word.cutBalanceConst by ring).trans_le hbal
  · rw [directedEdgeConductance'_coe G (validCut_hE hvp) piW cVNum cENum κ U delta ω,
      balancedExpansion'_eq α G piW cVNum cENum κ U delta hvp]
    have h1 : Real.sqrt (Math.balancedExpansion α d.toDigraph (d.toMeasure hd) (d.toCapacities hd) * (1 / 2 + Real.log 2)) =
        Real.sqrt (Math.balancedExpansion α d.toDigraph (d.toMeasure hd) (d.toCapacities hd)) * Real.sqrt (1 / 2 + Real.log 2) :=
      Real.sqrt_mul' _ (by linarith [Real.log_two_gt_d9])
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (1 / 2 + Real.log 2) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.log_two_gt_d9])
    have hδ : (0 : ℝ) ≤ (delta : ℝ) / U := by positivity
    have hce : (0 : ℝ) ≤ Word.cutExpansionConst := by norm_num [Word.cutExpansionConst]
    rw [h1] at hcond
    have hmul : Word.cutExpansionConst * ((delta : ℝ) / U) ≤
        2 * Word.cutExpansionConst * Real.sqrt (1 / 2 + Real.log 2) * ((delta : ℝ) / U) := by
      have h1' : Word.cutExpansionConst * ((delta : ℝ) / U) ≤
          Word.cutExpansionConst * ((delta : ℝ) / U) * Real.sqrt (1 / 2 + Real.log 2) :=
        le_mul_of_one_le_right (mul_nonneg hce hδ) hsq1
      nlinarith [mul_nonneg hce hδ]
    refine hcond.trans ?_
    have hterm1 : 2 * Word.cutExpansionConst *
        (Real.sqrt (Math.balancedExpansion α d.toDigraph (d.toMeasure hd) (d.toCapacities hd)) * Real.sqrt (1 / 2 + Real.log 2)) =
        2 * Word.cutExpansionConst * Real.sqrt (1 / 2 + Real.log 2) *
          Real.sqrt (Math.balancedExpansion α d.toDigraph (d.toMeasure hd) (d.toCapacities hd)) := by ring
    exact hterm1 ▸ add_le_add le_rfl hmul

theorem mkCutData_vertexCap_eq {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (piW : Fin n → ℕ) (cVNum : Fin n → Option ℕ) (cENum : G.edgeSet → Option ℕ)
    (κ : Option (ℕ × ℕ)) (U delta : ℕ) (hvp : ValidCutProp G piW cVNum cENum κ U delta)
    (hcV : ∀ v, decodeCap' U cVNum v = some (decodeMeasure' piW v))
    (hcE : ∀ e, decodeCap' U cENum e = none) :
    let d := mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta
    let hd := mkCutData_valid _ _ _ _ _ _ _ hvp
    d.toCapacities hd = Math.vertexCapacities d.toDigraph (d.toMeasure hd) := by
  intro d hd
  cases hc1 : d.toCapacities hd; cases hc2 : Math.vertexCapacities d.toDigraph (d.toMeasure hd)
  congr 1
  · funext v
    have h1 := congrFun (mkCutData_cV_eq G piW cVNum cENum κ U delta hvp) v
    have hpi := congrFun (mkCutData_measure_eq G piW cVNum cENum κ U delta hvp) v
    rw [hc1] at h1; dsimp only at h1; rw [h1, hcV v, ← hpi]
    have h2 : (Math.vertexCapacities d.toDigraph (d.toMeasure hd)).cV v = some ((d.toMeasure hd).weight v) := rfl
    rw [hc2] at h2; exact h2.symm
  · funext e
    have h1 := mkCutData_cE_eq G piW cVNum cENum κ U delta hvp e
    rw [hc1] at h1; dsimp only at h1; rw [h1, hcE _]
    have h2 : (Math.vertexCapacities d.toDigraph (d.toMeasure hd)).cE e = none := rfl
    rw [hc2] at h2; exact h2.symm

theorem directedVertexExpansionCut
    (spec : ℝ → ℝ → IOSpec PubCutInput PubCutOutput)
    (hspec : ∀ C c x y,
      (let ⟨n, m, G, piW, cVNum, cENum, κ, U, delta⟩ := x
       ValidCutProp G piW cVNum cENum κ U delta →
         let π := decodeMeasure' piW
         let cV := decodeCap' U cVNum
         let cE := decodeCap' U cENum
         ∃ S : Set (Fin n), y = ⟨n, S⟩ ∧
           ((∀ v, cV v = some (π v)) → (∀ e, cE e = none) →
             ∀ {α : ℝ} {num den : ℕ}, 0 < α → κ = some (num, den) → (num : ℝ) / den = 1 / α →
               (∃ S₀ : Set (Fin n), α ≤ measure' π S₀ ∧ α ≤ measure' π S₀ᶜ) →
               c * α ≤ min (measure' π S) (measure' π Sᶜ) ∧
               directedVertexExpansion' G π S ≤
                 C * Real.sqrt (balancedExpansion' α G π cV cE *
                   ballEntropyProfile' π (shadowGraph' G cV cE)) +
                   C * ((delta : ℝ) / U))) →
      (spec C c).valid x y) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ a : ℕ, ∃ K d,
      TDWordRAM.withDivision.randomized.SolvableMonteCarlo (spec C c)
        (fun ⟨n, m, _, _, _, _, _, U, _⟩ =>
          { time := K * (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ d
            successProb := 1 - 1 / ((n + m + U + 2 : ℝ)) ^ a }) := by
  classical
  refine ⟨2 * Word.cutExpansionConst, 1 / Word.cutBalanceConst, by norm_num [Word.cutExpansionConst],
    by norm_num [Word.cutBalanceConst], fun a =>
    solvable_directedCut_of_accepts (tDirectedSpectralCut_vertexExpansion_thm a) ?_
      (fun x hnv => hspec _ _ x _ (fun hv => by
        have ht : isValidCut x = true := by rcases x with ⟨_,_,_,_,_,_,_,_,_⟩; simpa [isValidCut] using hv
        rw [hnv] at ht; cases ht))
      (fun x y hnv => hspec _ _ x y (fun hv => by
        have ht : isValidCut x = true := by rcases x with ⟨_,_,_,_,_,_,_,_,_⟩; simpa [isValidCut] using hv
        rw [hnv] at ht; cases ht))⟩
  intro x out hval _ hacc
  apply hspec _ _ x _
  rcases x with ⟨n, m, G, piW, cVNum, cENum, κ, U, delta⟩
  intro hvp
  have hxi : cutInputOf ⟨n, m, G, piW, cVNum, cENum, κ, U, delta⟩ =
      ⟨mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta, mkCutData_valid _ _ _ _ _ _ _ hvp⟩ :=
    Subtype.ext (by unfold cutInputOf; rw [dif_pos hval])
  rw [hxi] at hacc
  dsimp only at hacc
  obtain ⟨hacc0, himp⟩ := hacc
  refine ⟨(Word.Output.cutSet (n := n) out : Set (Fin n)), postCutOut_valid_eq _ out hval hacc0.1, ?_⟩
  intro hcV hcE α num den hα hκ hnd ⟨S₀, hS0, hS0c⟩
  have hcap := mkCutData_vertexCap_eq G piW cVNum cENum κ U delta hvp hcV hcE
  obtain ⟨hd1, _, hdn, _, _⟩ := hvp.2.2.2.2.2.2.2.2.2.2 num den hκ
  have hkn : (mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta).kappaNum ≠ 0 := by simp [mkCutData, hκ]; omega
  have hκeq : (mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta).κ = 1 / α := by
    simpa [DirectedCutData.κ, mkCutData, hκ] using hnd
  have hpi := mkCutData_measure_eq G piW cVNum cENum κ U delta hvp
  have hex : ∃ S₀' : Finset (Fin n),
      α ≤ ((mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta).toMeasure (mkCutData_valid _ _ _ _ _ _ _ hvp)).measure S₀' ∧
      α ≤ ((mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta).toMeasure (mkCutData_valid _ _ _ _ _ _ _ hvp)).measure S₀'ᶜ := by
    let S₀f : Finset (Fin n) := S₀.toFinite.toFinset
    have hS : (S₀f : Set (Fin n)) = S₀ := Set.Finite.coe_toFinset _
    refine ⟨S₀f, ?_, ?_⟩
    · exact (mkCutData_measure_coe G piW cVNum cENum κ U delta hvp S₀f) ▸ (hS.symm ▸ hS0)
    · exact (mkCutData_measure_compl_coe G piW cVNum cENum κ U delta hvp S₀f) ▸ (hS.symm ▸ hS0c)
  obtain ⟨hbal, hexp⟩ := himp hcap hα hkn hκeq hex
  have hδ_eq : (mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta).δ = (delta : ℝ) / U := rfl
  rw [hδ_eq] at hexp
  refine ⟨?_, ?_⟩
  · rw [mkCutData_measure_coe G piW cVNum cENum κ U delta hvp,
      mkCutData_measure_compl_coe G piW cVNum cENum κ U delta hvp]
    exact (show 1 / Word.cutBalanceConst * α = α / Word.cutBalanceConst by ring).trans_le hbal
  · rw [directedVertexExpansion'_coe G piW cVNum cENum κ U delta hvp,
      balancedExpansion'_eq α G piW cVNum cENum κ U delta hvp,
      shadowGraph'_eq G piW cVNum cENum κ U delta hvp,
      ← hpi, ballEntropyProfile'_eq, hcap]
    have hδ : (0 : ℝ) ≤ (delta : ℝ) / U := by positivity
    have hce : (0 : ℝ) ≤ Word.cutExpansionConst := by norm_num [Word.cutExpansionConst]
    refine hexp.trans ?_
    have hstep : Word.cutExpansionConst * ((delta : ℝ) / U) ≤ 2 * Word.cutExpansionConst * ((delta : ℝ) / U) := by
      nlinarith
    exact add_le_add le_rfl hstep

theorem directedVertexExpansionUniformLogLog
    (spec : ℝ → ℝ → IOSpec PubCutInput PubCutOutput)
    (hspec : ∀ C c x y,
      (let ⟨n, m, G, piW, cVNum, cENum, κ, U, delta⟩ := x
       ValidCutProp G piW cVNum cENum κ U delta →
         let π := decodeMeasure' piW
         let cV := decodeCap' U cVNum
         let cE := decodeCap' U cENum
         let κR : Option ℝ := κ.map fun p => (p.1 : ℝ) / p.2
         ∃ S : Set (Fin n), y = ⟨n, S⟩ ∧
           ((∀ v : Fin n, π v = 1 / (n : ℝ)) →
             c / effKappa' piW κ ≤ min (measure' π S) (measure' π Sᶜ) ∧
             expansion' G π cV cE S ≤
               C * Real.sqrt (targetGamma' G π cV cE κR * capRatioMax' G π cV cE *
                 ((1 + Real.log (n : ℝ)) / Real.log (2 + Real.log (n : ℝ)))) +
                 C * ((delta : ℝ) / U))) →
      (spec C c).valid x y) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ a : ℕ, ∃ K d,
      TDWordRAM.withDivision.randomized.SolvableMonteCarlo (spec C c)
        (fun ⟨n, m, _, _, _, _, _, U, _⟩ =>
          { time := K * (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ d
            successProb := 1 - 1 / ((n + m + U + 2 : ℝ)) ^ a }) := by
  refine ⟨2 * Word.cutExpansionConst, 1 / Word.cutBalanceConst, by norm_num [Word.cutExpansionConst],
    by norm_num [Word.cutBalanceConst], fun a =>
    solvable_directedCut_of_accepts (tDirectedSpectralCut_uniform_logLog_thm a) ?_
      (fun x hnv => hspec _ _ x _ (fun hv => by
        have ht : isValidCut x = true := by rcases x with ⟨_,_,_,_,_,_,_,_,_⟩; simpa [isValidCut] using hv
        rw [hnv] at ht; cases ht))
      (fun x y hnv => hspec _ _ x y (fun hv => by
        have ht : isValidCut x = true := by rcases x with ⟨_,_,_,_,_,_,_,_,_⟩; simpa [isValidCut] using hv
        rw [hnv] at ht; cases ht))⟩
  intro x out hval _ hacc
  apply hspec _ _ x _
  rcases x with ⟨n, m, G, piW, cVNum, cENum, κ, U, delta⟩
  intro hvp
  have hxi : cutInputOf ⟨n, m, G, piW, cVNum, cENum, κ, U, delta⟩ =
      ⟨mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta, mkCutData_valid _ _ _ _ _ _ _ hvp⟩ :=
    Subtype.ext (by unfold cutInputOf; rw [dif_pos hval])
  rw [hxi] at hacc
  dsimp only at hacc
  obtain ⟨hacc0, himp⟩ := hacc
  refine ⟨(Word.Output.cutSet (n := n) out : Set (Fin n)), postCutOut_valid_eq _ out hval hacc0.1, ?_⟩
  intro hunif
  have hunif' : ∀ v : Fin n,
      ((mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta).toMeasure (mkCutData_valid _ _ _ _ _ _ _ hvp)) v = 1 / (n : ℝ) := fun v => by
    have h1 := congrFun (mkCutData_measure_eq G piW cVNum cENum κ U delta hvp) v
    exact h1.trans (hunif v)
  obtain ⟨hbal, hexp0⟩ := himp hunif'
  refine ⟨?_, ?_⟩
  · rw [← mkCutData_measure_eq G piW cVNum cENum κ U delta hvp, measure'_coe, measure'_compl_coe,
      ← mkCutData_effKappa_eq G piW cVNum cENum κ U delta hvp, div_div]
    exact hbal
  · rw [expansion'_coe G piW cVNum cENum κ U delta hvp,
      targetGamma'_eq G piW cVNum cENum κ U delta hvp,
      capRatioMax'_eq G piW cVNum cENum κ U delta hvp]
    set gm := (mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta).targetGamma (mkCutData_valid _ _ _ _ _ _ _ hvp) *
      Math.capRatioMax (mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta).toDigraph
        ((mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta).toMeasure (mkCutData_valid _ _ _ _ _ _ _ hvp))
        ((mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta).toCapacities (mkCutData_valid _ _ _ _ _ _ _ hvp))
    set ll := (1 + Real.log (n : ℝ)) / Real.log (2 + Real.log (n : ℝ))
    have h3 : Real.sqrt (gm * (3 * (1 + Real.log (n : ℝ)) / Real.log (2 + Real.log (n : ℝ)))) ≤
        2 * Real.sqrt (gm * ll) := by
      have hrw : gm * (3 * (1 + Real.log (n : ℝ)) / Real.log (2 + Real.log (n : ℝ))) = 3 * (gm * ll) := by
        dsimp only [ll]; ring
      rw [hrw, Real.sqrt_mul (by norm_num)]
      have hsq3 : Real.sqrt 3 ≤ 2 :=
        (Real.sqrt_le_sqrt (by norm_num : (3 : ℝ) ≤ 2 ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
      exact mul_le_mul_of_nonneg_right hsq3 (Real.sqrt_nonneg _)
    have hδ_eq : (mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta).δ = (delta : ℝ) / U := rfl
    rw [hδ_eq] at hexp0
    have hδ : (0 : ℝ) ≤ (delta : ℝ) / U := by positivity
    have hce : (0 : ℝ) ≤ Word.cutExpansionConst := by norm_num [Word.cutExpansionConst]
    have hsq_ce := mul_le_mul_of_nonneg_left h3 hce
    refine hexp0.trans ?_
    have hstep : Word.cutExpansionConst * ((delta : ℝ) / U) ≤ 2 * Word.cutExpansionConst * ((delta : ℝ) / U) := by
      nlinarith
    have hrhs : Word.cutExpansionConst * (2 * Real.sqrt (gm * ll)) = 2 * Word.cutExpansionConst * Real.sqrt (gm * ll) := by ring
    exact (add_le_add hsq_ce hstep).trans_eq (congrArg (· + _) hrhs)

theorem directedVertexExpansionPolyBallGrowth
    (spec : ℝ → ℝ → IOSpec PubCutInput PubCutOutput)
    (hspec : ∀ C c x y,
      (let ⟨n, m, G, piW, cVNum, cENum, κ, U, delta⟩ := x
       ValidCutProp G piW cVNum cENum κ U delta →
         let π := decodeMeasure' piW
         let cV := decodeCap' U cVNum
         let cE := decodeCap' U cENum
         let κR : Option ℝ := κ.map fun p => (p.1 : ℝ) / p.2
         ∃ S : Set (Fin n), y = ⟨n, S⟩ ∧
           ∀ {C₀ : ℝ} {D : ℕ}, 1 ≤ C₀ → 1 ≤ D →
             (∀ r : ℕ, 1 ≤ r → ∀ v : Fin n,
               measure' π (ball' (shadowGraph' G cV cE) v r) ≤ C₀ * (r : ℝ) ^ D * π v) →
             c / effKappa' piW κ ≤ min (measure' π S) (measure' π Sᶜ) ∧
             expansion' G π cV cE S ≤
               C * Real.sqrt (targetGamma' G π cV cE κR * capRatioMax' G π cV cE *
                 (Real.log C₀ + (D : ℝ))) + C * ((delta : ℝ) / U)) →
      (spec C c).valid x y) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ a : ℕ, ∃ K d,
      TDWordRAM.withDivision.randomized.SolvableMonteCarlo (spec C c)
        (fun ⟨n, m, _, _, _, _, _, U, _⟩ =>
          { time := K * (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ d
            successProb := 1 - 1 / ((n + m + U + 2 : ℝ)) ^ a }) := by
  refine ⟨2 * Word.cutExpansionConst, 1 / Word.cutBalanceConst, by norm_num [Word.cutExpansionConst],
    by norm_num [Word.cutBalanceConst], fun a =>
    solvable_directedCut_of_accepts (tDirectedSpectralCut_polyBallGrowth_thm a) ?_
      (fun x hnv => hspec _ _ x _ (fun hv => by
        have ht : isValidCut x = true := by rcases x with ⟨_,_,_,_,_,_,_,_,_⟩; simpa [isValidCut] using hv
        rw [hnv] at ht; cases ht))
      (fun x y hnv => hspec _ _ x y (fun hv => by
        have ht : isValidCut x = true := by rcases x with ⟨_,_,_,_,_,_,_,_,_⟩; simpa [isValidCut] using hv
        rw [hnv] at ht; cases ht))⟩
  intro x out hval _ hacc
  apply hspec _ _ x _
  rcases x with ⟨n, m, G, piW, cVNum, cENum, κ, U, delta⟩
  intro hvp
  have hxi : cutInputOf ⟨n, m, G, piW, cVNum, cENum, κ, U, delta⟩ =
      ⟨mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta, mkCutData_valid _ _ _ _ _ _ _ hvp⟩ :=
    Subtype.ext (by unfold cutInputOf; rw [dif_pos hval])
  rw [hxi] at hacc
  dsimp only at hacc
  obtain ⟨hacc0, himp⟩ := hacc
  refine ⟨(Word.Output.cutSet (n := n) out : Set (Fin n)), postCutOut_valid_eq _ out hval hacc0.1, ?_⟩
  intro C₀ D hC₀ hD hgrow
  let d := mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta
  let hd := mkCutData_valid _ _ _ _ _ _ _ hvp
  have hgrow' : ∀ r : ℕ, 1 ≤ r → ∀ v : Fin n,
      (d.toMeasure hd).measure (Math.ball (Math.shadowGraph d.toDigraph (d.toCapacities hd)) v r) ≤
        C₀ * (r : ℝ) ^ D * (d.toMeasure hd) v := fun r hr v => by
    have h := hgrow r hr v
    rw [shadowGraph'_eq G piW cVNum cENum κ U delta hvp, ball'_eq,
      ← mkCutData_measure_eq G piW cVNum cENum κ U delta hvp, measure'_coe] at h
    exact h
  obtain ⟨hbal, hexp0⟩ := himp hC₀ hD hgrow'
  refine ⟨?_, ?_⟩
  · rw [← mkCutData_measure_eq G piW cVNum cENum κ U delta hvp, measure'_coe, measure'_compl_coe,
      ← mkCutData_effKappa_eq G piW cVNum cENum κ U delta hvp, div_div]
    exact hbal
  · rw [expansion'_coe G piW cVNum cENum κ U delta hvp,
      targetGamma'_eq G piW cVNum cENum κ U delta hvp,
      capRatioMax'_eq G piW cVNum cENum κ U delta hvp]
    set gm := d.targetGamma hd * Math.capRatioMax d.toDigraph (d.toMeasure hd) (d.toCapacities hd)
    have hlog_nn : 0 ≤ Real.log C₀ := Real.log_nonneg hC₀
    have hgm_nn : 0 ≤ gm := mul_nonneg hd.targetGamma_nonneg (Math.capRatioMax_nonneg _ _ _)
    have hsq : Real.sqrt (gm * (Real.log C₀ + 3 * (D : ℝ))) ≤ 2 * Real.sqrt (gm * (Real.log C₀ + (D : ℝ))) := by
      calc Real.sqrt (gm * (Real.log C₀ + 3 * (D : ℝ)))
          ≤ Real.sqrt (3 * (gm * (Real.log C₀ + (D : ℝ)))) := Real.sqrt_le_sqrt (by nlinarith)
        _ = Real.sqrt 3 * Real.sqrt (gm * (Real.log C₀ + (D : ℝ))) := Real.sqrt_mul (by norm_num) _
        _ ≤ 2 * Real.sqrt (gm * (Real.log C₀ + (D : ℝ))) := by
            have hsq3 : Real.sqrt 3 ≤ 2 :=
              (Real.sqrt_le_sqrt (by norm_num : (3 : ℝ) ≤ 2 ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
            exact mul_le_mul_of_nonneg_right hsq3 (Real.sqrt_nonneg _)
    have hδ_eq : d.δ = (delta : ℝ) / U := rfl
    rw [hδ_eq] at hexp0
    have hδ : (0 : ℝ) ≤ (delta : ℝ) / U := by positivity
    have hce : (0 : ℝ) ≤ Word.cutExpansionConst := by norm_num [Word.cutExpansionConst]
    have hsq_ce := mul_le_mul_of_nonneg_left hsq hce
    refine hexp0.trans ?_
    have hstep : Word.cutExpansionConst * ((delta : ℝ) / U) ≤ 2 * Word.cutExpansionConst * ((delta : ℝ) / U) := by
      nlinarith
    have hrhs : Word.cutExpansionConst * (2 * Real.sqrt (gm * (Real.log C₀ + (D : ℝ)))) =
        2 * Word.cutExpansionConst * Real.sqrt (gm * (Real.log C₀ + (D : ℝ))) := by ring
    exact (add_le_add hsq_ce hstep).trans_eq (congrArg (· + _) hrhs)

theorem balancedSeparatorVsOpt
    (spec : ℝ → ℝ → IOSpec PubCutInput PubCutOutput)
    (hspec : ∀ C c x y,
      (let ⟨n, m, G, piW, cVNum, cENum, κ, U, delta⟩ := x
       ValidCutProp G piW cVNum cENum κ U delta →
         let π := decodeMeasure' piW
         let cV := decodeCap' U cVNum
         let cE := decodeCap' U cENum
         ∃ S : Set (Fin n), y = ⟨n, S⟩ ∧
           ∀ {Γ : SimpleGraph (Fin n)},
             (∀ u v, Γ.Adj u v ↔ ∃ e : G.edgeSet, G.endpoints e = (u, v)) →
             Function.Injective G.endpoints →
             (∀ v, cV v = some (π v)) → (∀ e, cE e = none) →
             (∀ v : Fin n, π v ≤ 1 / 6) →
             (∃ num den, κ = some (num, den) ∧ (num : ℝ) / den = 6) →
             ∀ (Z : Set (Fin n)),
               (∀ comp : (Γ.induce {v : Fin n | v ∉ Z}).ConnectedComponent,
                 measure' π {v | ∃ hv : v ∉ Z,
                   (Γ.induce {x : Fin n | x ∉ Z}).connectedComponentMk ⟨v, hv⟩ = comp} ≤ 2 / 3) →
               c ≤ min (measure' π S) (measure' π Sᶜ) ∧
               directedVertexExpansion' G π S ≤
                 C * Real.sqrt (measure' π Z * ballEntropyProfile' π Γ) + C * ((delta : ℝ) / U) ∧
               ((∀ v : Fin n, π v = 1 / (n : ℝ)) →
                 min ((outBoundary' G S).ncard : ℝ) ((outBoundary' G Sᶜ).ncard : ℝ) ≤
                   C * Real.sqrt ((Z.ncard : ℝ) * (n : ℝ) * ballEntropyProfile' π Γ) +
                     C * (n : ℝ) * ((delta : ℝ) / U))) →
      (spec C c).valid x y) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ a : ℕ, ∃ K d,
      TDWordRAM.withDivision.randomized.SolvableMonteCarlo (spec C c)
        (fun ⟨n, m, _, _, _, _, _, U, _⟩ =>
          { time := K * (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ d
            successProb := 1 - 1 / ((n + m + U + 2 : ℝ)) ^ a }) := by
  classical
  refine ⟨12 * Word.cutExpansionConst, 1 / (6 * Word.cutBalanceConst),
    by norm_num [Word.cutExpansionConst], by norm_num [Word.cutBalanceConst], fun a =>
    solvable_directedCut_of_accepts (tDirectedSpectralCut_vs_optSeparator_thm a) ?_
      (fun x hnv => hspec _ _ x _ (fun hv => by
        have ht : isValidCut x = true := by rcases x with ⟨_,_,_,_,_,_,_,_,_⟩; simpa [isValidCut] using hv
        rw [hnv] at ht; cases ht))
      (fun x y hnv => hspec _ _ x y (fun hv => by
        have ht : isValidCut x = true := by rcases x with ⟨_,_,_,_,_,_,_,_,_⟩; simpa [isValidCut] using hv
        rw [hnv] at ht; cases ht))⟩
  intro x out hval _ hacc
  apply hspec _ _ x _
  rcases x with ⟨n, m, G, piW, cVNum, cENum, κ, U, delta⟩
  intro hvp
  have hxi : cutInputOf ⟨n, m, G, piW, cVNum, cENum, κ, U, delta⟩ =
      ⟨mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta, mkCutData_valid _ _ _ _ _ _ _ hvp⟩ :=
    Subtype.ext (by unfold cutInputOf; rw [dif_pos hval])
  rw [hxi] at hacc
  dsimp only at hacc
  obtain ⟨hacc0, himp⟩ := hacc
  refine ⟨(Word.Output.cutSet (n := n) out : Set (Fin n)), postCutOut_valid_eq _ out hval hacc0.1, ?_⟩
  intro Γ hadj hinj hcV hcE h6 ⟨num, den, hκ, hnd⟩ Z hZ
  let d := mkCutData G (validCut_hE hvp) piW cVNum cENum κ U delta
  let hd := mkCutData_valid _ _ _ _ _ _ _ hvp
  have hbi : Math.IsBidirectedOf d.toDigraph Γ := by
    refine ⟨fun e => ?_, fun {u v} h => ?_, fun e₁ e₂ ht hh => ?_⟩
    · exact (hadj _ _).mpr ⟨edgeEquiv G (validCut_hE hvp) e, Prod.ext rfl rfl⟩
    · obtain ⟨e, he⟩ := (hadj u v).mp h
      exact ⟨e.val, by simpa [d, mkCutData, DirectedCutData.toDigraph] using congrArg Prod.fst he,
        by simpa [d, mkCutData, DirectedCutData.toDigraph] using congrArg Prod.snd he⟩
    · have heq := hinj (Prod.ext ht hh : G.endpoints (edgeEquiv G (validCut_hE hvp) e₁) = G.endpoints (edgeEquiv G (validCut_hE hvp) e₂))
      exact congrArg Subtype.val heq
  have hcap := mkCutData_vertexCap_eq G piW cVNum cENum κ U delta hvp hcV hcE
  have h6' : ∀ v : Fin n, (d.toMeasure hd) v ≤ 1 / 6 := fun v => by
    have h1 := congrFun (mkCutData_measure_eq G piW cVNum cENum κ U delta hvp) v
    exact h1.symm ▸ h6 v
  obtain ⟨hd1, _, hdn, _, _⟩ := hvp.2.2.2.2.2.2.2.2.2.2 num den hκ
  have hkn : d.kappaNum ≠ 0 := by simp [d, mkCutData, hκ]; omega
  have hκ6 : d.κ = 6 := by simpa [d, DirectedCutData.κ, mkCutData, hκ] using hnd
  let Zf : Finset (Fin n) := Z.toFinite.toFinset
  have hZf_coe : (Zf : Set (Fin n)) = Z := Set.Finite.coe_toFinset _
  have hZ' : ∀ comp : (Γ.induce {v : Fin n | v ∉ Zf}).ConnectedComponent,
      (d.toMeasure hd).measure (Math.compVerts Γ Zf comp) ≤ 2 / 3 := by
    intro comp
    have hset : {v : Fin n | v ∉ Zf} = {v : Fin n | v ∉ Z} := by ext v; simp [Zf]
    let eInd : Γ.induce {v : Fin n | v ∉ Zf} ≃g Γ.induce {v : Fin n | v ∉ Z} :=
      { toFun := fun v => ⟨v.1, by simpa [Zf] using v.2⟩
        invFun := fun v => ⟨v.1, by simpa [Zf] using v.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    let comp' := comp.map eInd.toHom
    have hcv : (Math.compVerts Γ Zf comp : Set (Fin n)) =
        {v | ∃ hv : v ∉ Z, (Γ.induce {x : Fin n | x ∉ Z}).connectedComponentMk ⟨v, hv⟩ = comp'} := by
      ext v
      simp only [Math.compVerts, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      constructor
      · rintro ⟨hv, hmk⟩
        refine ⟨by simpa [Zf] using hv, ?_⟩
        dsimp only [comp']; rw [← hmk]; rfl
      · rintro ⟨hv, hmk⟩
        refine ⟨by simpa [Zf] using hv, ?_⟩
        have h1 : comp.map eInd.toHom = (Γ.induce {x : Fin n | x ∉ Z}).connectedComponentMk ⟨v, hv⟩ := hmk.symm
        have h2 := congrArg (SimpleGraph.ConnectedComponent.map eInd.symm.toHom) h1
        have h3 : (comp.map eInd.toHom).map eInd.symm.toHom = comp := by
          refine SimpleGraph.ConnectedComponent.ind (fun u => ?_) comp; rfl
        rw [h3] at h2; exact h2.symm
    have hcv_m : (d.toMeasure hd).measure (Math.compVerts Γ Zf comp) =
        measure' (decodeMeasure' piW)
          {v | ∃ hv : v ∉ Z, (Γ.induce {x : Fin n | x ∉ Z}).connectedComponentMk ⟨v, hv⟩ = comp'} :=
      (mkCutData_measure_coe G piW cVNum cENum κ U delta hvp (Math.compVerts Γ Zf comp)).symm.trans
        (congrArg (measure' (decodeMeasure' piW)) hcv)
    exact hcv_m ▸ hZ comp'
  obtain ⟨hbal, hexp0, hcard0⟩ := himp hbi hcap h6' hkn hκ6 Zf hZ'
  have hsh : Math.shadowGraph d.toDigraph (Math.vertexCapacities d.toDigraph (d.toMeasure hd)) = Γ :=
    Math.shadowGraph_vertexCapacities_bidirected hbi _
  have hpi := mkCutData_measure_eq G piW cVNum cENum κ U delta hvp
  have hδ_eq : d.δ = (delta : ℝ) / U := rfl
  rw [hsh, hδ_eq] at hexp0 hcard0
  have hδ : (0 : ℝ) ≤ (delta : ℝ) / U := by positivity
  have hce : (0 : ℝ) ≤ Word.cutExpansionConst := by norm_num [Word.cutExpansionConst]
  refine ⟨?_, ?_, fun hunif => ?_⟩
  · rw [mkCutData_measure_coe G piW cVNum cENum κ U delta hvp,
      mkCutData_measure_compl_coe G piW cVNum cENum κ U delta hvp]
    exact hbal
  · rw [directedVertexExpansion'_coe G piW cVNum cENum κ U delta hvp,
      ← hZf_coe, mkCutData_measure_coe G piW cVNum cENum κ U delta hvp Zf,
      ← hpi, ballEntropyProfile'_eq]
    refine hexp0.trans ?_
    have hstep : Word.cutExpansionConst * ((delta : ℝ) / U) ≤ 12 * Word.cutExpansionConst * ((delta : ℝ) / U) := by
      nlinarith
    exact add_le_add le_rfl hstep
  · have hunif' : ∀ v : Fin n, (d.toMeasure hd) v = 1 / (n : ℝ) := fun v =>
      (congrFun hpi v).trans (hunif v)
    have hc := hcard0 hunif'
    have hcompl : ((Word.Output.cutSet (n := n) out : Set (Fin n))ᶜ) =
        (((Word.Output.cutSet (n := n) out)ᶜ : Finset (Fin n)) : Set (Fin n)) := by ext; simp
    have hnc1 : (outBoundary' G (Word.Output.cutSet (n := n) out : Set (Fin n))).ncard =
        (d.toDigraph.outBoundary (Word.Output.cutSet (n := d.n) out)).card := by
      rw [outBoundary'_coe G (validCut_hE hvp) piW cVNum cENum κ U delta]
      exact Set.ncard_coe_finset _
    have hnc2 : (outBoundary' G (Word.Output.cutSet (n := n) out : Set (Fin n))ᶜ).ncard =
        (d.toDigraph.outBoundary (Word.Output.cutSet (n := d.n) out)ᶜ).card := by
      rw [hcompl, outBoundary'_coe G (validCut_hE hvp) piW cVNum cENum κ U delta]
      exact Set.ncard_coe_finset _
    have hncZ : Z.ncard = Zf.card := by rw [← hZf_coe]; exact Set.ncard_coe_finset _
    rw [hnc1, hnc2, hncZ, ← hpi, ballEntropyProfile'_eq]
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    refine hc.trans ?_
    have hstep : Word.cutExpansionConst * (n : ℝ) * ((delta : ℝ) / U) ≤
        12 * Word.cutExpansionConst * (n : ℝ) * ((delta : ℝ) / U) := by
      nlinarith [mul_nonneg hn_nn hδ]
    exact add_le_add le_rfl hstep

end Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked
