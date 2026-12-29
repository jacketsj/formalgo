import BlockFlow.Approx.CMGCapacity
import BlockFlow.Approx.CMGCert

/-!
# Accumulating D19's boundary routing certificates

The cut-matching rounds use LRW App. A.2's fair cut. Under D19 (PLAN.md), each
fair pair certifies the boundary of the removed set via `round_cert`. To get
an aggregate certificate for the whole removed union, choose the eventual
outer source set Z in each round. Add the resulting flows, then use path
pruning to remove duplicated boundary edges from the source demands.
The sink bounds and congestions add.
-/

namespace BlockFlow.Approx

open BlockFlow Finset

variable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)

/-- A removed set's boundary can be routed from any subset of its complement in A.
The actual degree weighting d is used for the upper bound on sinks. -/
def CMGBoundaryCert (A R : Finset (Fin n)) (d : Fin n → ℝ) (sinkRate κ : ℝ) : Prop :=
  ∀ Z : Finset (Fin n), Z ⊆ A \ R →
    ∃ snk : Fin n → ℝ, (∀ v, 0 ≤ snk v ∧ snk v ≤ sinkRate * d v) ∧
      Routable G (indCap G c A)
        (fun v => snk v - (if v ∈ Z then capTo G (indCap G c A) R v else 0)) κ

-- Sketch: Every boundary capacity into the empty set is zero, so use the zero flow and sinks.
theorem cmg_boundaryCert_empty (A : Finset (Fin n)) (d : Fin n → ℝ) :
    CMGBoundaryCert G c A ∅ d 0 0 := by
  intro Z _
  refine ⟨fun _ => 0, by simp, fun _ => 0, ?_, ?_⟩
  · intro v
    simp [cmg_capTo_empty, Digraph.inflow]
  · intro e
    simp

-- Sketch: A source set outside R ∪ S is outside both R and S. Sum their routing witnesses,
-- prune the excess source demand (`x4h_subflow`), and retain the sum of sink/congestion bounds.
theorem cmg_boundaryCert_union (hc : ∀ e, 0 ≤ c e) (A R S : Finset (Fin n)) (d : Fin n → ℝ)
    {η₁ η₂ κ₁ κ₂ : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂)
    (hR : CMGBoundaryCert G c A R d η₁ κ₁) (hS : CMGBoundaryCert G c A S d η₂ κ₂) :
    CMGBoundaryCert G c A (R ∪ S) d (η₁ + η₂) (κ₁ + κ₂) := by
  intro Z hZ
  let cap := indCap G c A
  have hcap : ∀ e, 0 ≤ cap e := cmg_indCap_nonneg G c hc A
  have hZR : Z ⊆ A \ R := fun v hv => by
    have h := Finset.mem_sdiff.mp (hZ hv)
    exact Finset.mem_sdiff.mpr ⟨h.1, fun hvR => h.2 (Finset.mem_union_left S hvR)⟩
  have hZS : Z ⊆ A \ S := fun v hv => by
    have h := Finset.mem_sdiff.mp (hZ hv)
    exact Finset.mem_sdiff.mpr ⟨h.1, fun hvS => h.2 (Finset.mem_union_right R hvS)⟩
  let src (U : Finset (Fin n)) (v : Fin n) := if v ∈ Z then capTo G cap U v else 0
  have hsrc0 : ∀ U v, 0 ≤ src U v := by
    intro U v
    unfold src
    split_ifs
    · exact cmg_capTo_nonneg G cap hcap U v
    · exact le_rfl
  have hsrcle : ∀ v, src (R ∪ S) v ≤ src R v + src S v := by
    intro v
    by_cases hv : v ∈ Z
    · simpa [src, hv] using cmg_capTo_union_le G cap hcap R S v
    · simp [src, hv]
  obtain ⟨tR, htR, fR, hfR, hfRcap⟩ := hR Z hZR
  obtain ⟨tS, htS, fS, hfS, hfScap⟩ := hS Z hZS
  let t : Fin n → ℝ := fun v => tR v + tS v
  have ht : ∀ v, 0 ≤ t v := fun v => add_nonneg (htR v).1 (htS v).1
  have hroute : Routable G cap (fun v => t v - (src R v + src S v)) (κ₁ + κ₂) := by
    refine ⟨fR + fS, ?_, ?_⟩
    · intro v
      rw [G.inflow_add, hfR, hfS]
      change (tR v - src R v) + (tS v - src S v) = (tR v + tS v) - (src R v + src S v)
      ring
    · intro e
      calc
        |(fR + fS) e| ≤ |fR e| + |fS e| := abs_add_le _ _
        _ ≤ κ₁ * cap e + κ₂ * cap e := add_le_add (hfRcap e) (hfScap e)
        _ = (κ₁ + κ₂) * cap e := by ring
  obtain ⟨snk, hsnk, hflow⟩ := X4hAux.x4h_subflow G cap (add_nonneg hκ₁ hκ₂)
    (fun v => add_nonneg (hsrc0 R v) (hsrc0 S v)) ht hroute (s := src (R ∪ S))
    (fun v => ⟨hsrc0 (R ∪ S) v, hsrcle v⟩)
  refine ⟨snk, fun v => ⟨(hsnk v).1, ?_⟩, hflow⟩
  calc
    snk v ≤ t v := (hsnk v).2
    _ ≤ η₁ * d v + η₂ * d v := add_le_add (htR v).2 (htS v).2
    _ = (η₁ + η₂) * d v := by ring

-- Sketch: `round_cert` routes every chosen subset of the outer boundary with congestion two.
-- Its sink bound (24 + ε) φ d ≤ 26φd and increasing the capacities to those of G[A]
-- allow this round's certificate to be used in `cmg_boundaryCert_union`.
theorem cmg_boundaryCert_round {Ptop : Fin n → ℕ} {A Ap Ar : Finset (Fin n)} {ε φ : ℝ}
    {S : Finset (Fin (n + 3))} {f : Fin (m + (n + (n + n))) → ℝ}
    (h : RoundSetting G c Ptop A Ap Ar ε φ S f) :
    CMGBoundaryCert G c A (trimB A S) (dW G c Ptop A) (26 * φ) 2 := by
  intro Z hZ
  obtain ⟨snk, hsnk, hflow⟩ := round_cert G c h Z hZ
  refine ⟨snk, fun v => ⟨(hsnk v).1, ?_⟩, ?_⟩
  · have hd := x4e_dW_nonneg G c h.hc Ptop A v
    by_cases hv : v ∈ A \ trimB A S
    · have hbound := (hsnk v).2
      rw [if_pos hv] at hbound
      apply hbound.trans
      have hcoef : (24 + ε) * φ ≤ 26 * φ :=
        mul_le_mul_of_nonneg_right (by linarith [h.hε1]) h.hφ.le
      exact mul_le_mul_of_nonneg_right hcoef hd
    · have hz := (hsnk v).2
      rw [if_neg hv] at hz
      exact hz.trans (mul_nonneg (mul_nonneg (by norm_num) h.hφ.le) hd)
  · exact cmg_routable_mono G _
      (cmg_indCap_mono G c (fun e => (h.hc e).le) Finset.sdiff_subset) (by norm_num) hflow

end BlockFlow.Approx
