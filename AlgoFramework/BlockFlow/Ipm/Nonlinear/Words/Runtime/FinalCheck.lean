import BlockFlow.Ipm.Nonlinear.Words.Runtime.Check
import BlockFlow.Ipm.Nonlinear.Words.Runtime.Retry

/-! # Guarded final residual checker

A residual provider emits a single concatenated array, primal
coordinates first, then prices. The provider is required to be
accurate only when the state retains the trial invariant and has
not stopped. The executable checker tests the stored norm before
requesting any residual estimates. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.FinalCheck
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Rbcd SaddleSystem BlockFlow.Algo
open BlockFlow.Ipm.Nonlinear.Cap.Stored BlockFlow.Ipm.Driver BlockFlow.Impl.Finite

abbrev Provider := Mutable → List Parts

def check (a : Layout) (threshold : Nat) (residuals : Provider) (z : Mutable) : Bool :=
  if a.stop ≤ z.1.2.2 then false else Check.check (threshold,residuals z)

variable {S : SaddleSystem} {D K n : Nat} {t : Trial S D K}
    {q : Precision t} {a : Layout} {extra : Mutable → Prop}

noncomputable def toleranceHalf (t : Trial S D K) : ℝ := slack t.η t.LF t.s/2
noncomputable def tolerance (t : Trial S D K) : ℝ := t.η-toleranceHalf t
noncomputable def threshold (t : Trial S D K) (n : Nat) : Nat := ⌊(n:ℝ)*tolerance t⌋₊

theorem slack_nonneg (t : Trial S D K) : 0 ≤ slack t.η t.LF t.s := by
  have hη := t.budget.target
  have hLF := t.region.lip_nonneg
  have hs := t.hs
  unfold slack
  positivity

theorem slack_le (t : Trial S D K) : slack t.η t.LF t.s ≤ t.η := by
  unfold slack
  have hη := t.budget.target
  have hLF := t.region.lip_nonneg
  have hs := t.hs
  exact div_le_self hη.le (by linarith)

theorem tolerance_nonneg (t : Trial S D K) : 0 ≤ tolerance t := by
  unfold tolerance toleranceHalf
  linarith [slack_nonneg t,slack_le t,t.budget.target]

/-- The actual list has exactly the primal and price residual
coordinates. Every component is interpreted at the given grid. -/
structure Estimates (S : SaddleSystem) (n : Nat) (δ : ℝ) (z : Mutable) (xs : List Parts) : Prop where
  length : xs.length=S.N+S.p
  primal : ∀ c : Fin S.N,
    |value n (Storage.read xs c.val)-S.primalResidual (observe S n z).1 (observe S n z).2 c| ≤ δ
  price : ∀ j : Fin S.p,
    |value n (Storage.read xs (S.N+j.val))-S.priceResidual (observe S n z).1 (observe S n z).2 j| ≤ δ

def Accurate (q : Precision t) (n : Nat) (a : Layout) (extra : Mutable → Prop)
    (residuals : Provider) : Prop :=
  ∀ z, Retained q n a extra z → Live S n a z → Estimates S n (toleranceHalf t) z (residuals z)

private theorem triangle (u v δ η : ℝ) (he : |u-v|≤δ) (hv : |v|≤η-2*δ) :
    |u|≤η-δ := by
  have h := abs_add_le (u-v) v
  rw [sub_add_cancel] at h
  linarith only [h,he,hv]

private theorem triangle_rev (u v δ η : ℝ) (he : |u-v|≤δ) (hu : |u|≤η-δ) :
    |v|≤η := by
  have h := abs_add_le (v-u) u
  rw [sub_add_cancel,abs_sub_comm v u] at h
  linarith only [h,he,hu]

private theorem read_at {xs : List Parts} {i : Nat} (hi : i<xs.length) :
    Storage.read xs i=xs[i] := by simp [Coordinates.read,List.getElem?_eq_getElem hi]

/-- Completeness on a live state with the tighter mathematical
residual test. Every emitted estimate lies within the serialized
half-slack tolerance. -/
theorem accepts {residuals : Provider} (hc : Accurate q n a extra residuals)
    (hn : 0<n) {z : Mutable} (hz : Retained q n a extra z) (hl : Live S n a z)
    (htight : Passes S (t.η-slack t.η t.LF t.s) (observe S n z)) :
    check a (threshold t n) residuals z=true := by
  have h := hc z hz hl
  have hstop : ¬a.stop ≤ z.1.2.2 := not_le.mpr hl.2
  unfold check threshold
  rw [if_neg hstop,Check.true_iff n hn _ (tolerance_nonneg t)]
  intro u hu
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hu
  by_cases hp : i<S.N
  · let c : Fin S.N := ⟨i,hp⟩
    have he := h.primal c
    rw [read_at hi] at he
    have ht := htight.2.1 c
    change |value n ((residuals z)[i])|≤t.η-toleranceHalf t
    apply triangle _ _ _ _ he
    unfold toleranceHalf
    linarith only [ht]
  · let j : Fin S.p := ⟨i-S.N,by have := h.length; omega⟩
    have hj : S.N+j.val=i := by dsimp [j]; omega
    have he := h.price j
    rw [hj,read_at hi] at he
    have ht := htight.1 j
    change |value n ((residuals z)[i])|≤t.η-toleranceHalf t
    apply triangle _ _ _ _ he
    unfold toleranceHalf
    linarith only [ht]

/-- Soundness on a retained interior state. A successful check
implies the live guard, so the error guarantee is available. -/
theorem sound {residuals : Provider} (hc : Accurate q n a extra residuals)
    (hn : 0<n) {z : Mutable} (hz : Retained q n a extra z) (hd : S.Dom (observe S n z).1)
    (hcheck : check a (threshold t n) residuals z=true) : Passes S t.η (observe S n z) := by
  have hl : Live S n a z := by
    refine ⟨hd,?_⟩
    by_contra! hs
    simp [check,hs] at hcheck
  have h := hc z hz hl
  have hstop : ¬a.stop ≤ z.1.2.2 := not_le.mpr hl.2
  unfold check threshold at hcheck
  rw [if_neg hstop,Check.true_iff n hn _ (tolerance_nonneg t)] at hcheck
  refine ⟨?_,?_,hd⟩
  · intro j
    have hj : S.N+j.val < (residuals z).length := by rw [h.length]; omega
    have hm : Storage.read (residuals z) (S.N+j.val) ∈ residuals z := by
      rw [read_at hj]
      exact List.getElem_mem _
    exact triangle_rev _ _ _ _ (h.price j) (hcheck _ hm)
  · intro c
    have hi : c.val < (residuals z).length := by rw [h.length]; omega
    have hm : Storage.read (residuals z) c.val ∈ residuals z := by
      rw [read_at hi]
      exact List.getElem_mem _
    exact triangle_rev _ _ _ _ (h.primal c) (hcheck _ hm)

end BlockFlow.Ipm.Nonlinear.Words.Runtime.FinalCheck
