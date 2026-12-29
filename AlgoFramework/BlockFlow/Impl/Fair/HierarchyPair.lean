import BlockFlow.Impl.Fair.HierarchyCounts
import BlockFlow.Impl.Fair.RoutingCorrect
import BlockFlow.Impl.Fair.RowWork
import BlockFlow.Impl.Fair.PairWith

/-!
# Concrete D26 fair solver with the public hierarchy schedule

Both directed callbacks use the actual sparse-row MWU
implementation over the same stored row data, with the two
fixed accuracies and their independently bounded counts.
The caller supplies represented endpoints/capacities and
fixed-family rows; all numerical routing and correction
is implemented by D12 scalar requests.
-/

namespace BlockFlow.Impl.Fair

open Engine Engine.Library BlockFlow.Spec BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.CutCoords BlockFlow.Approx BlockFlow.Approx.Fair
open BlockFlow.Approx.Level Finset

variable {n m L : ℕ}

/-- Execute the complete fair pair using explicit counts and
the actual represented directed routing implementation. -/
def pairFromCountsM {V : Type} [Inhabited V] (x : Euler.Input n m)
    (d : RowData n m L) (a : FairCounts) (c : Fin m → V)
    (s t : Fin n) (ε q : V) : Method (OpRet V) (Option (Vector Bool n × (Fin m → V))) :=
  pairMWith x c (routingM (storedGraph x) d a.residual)
    (routingM (storedGraph x) d a.correction) s t ε q a.outer

/-- Uniform scalar operations of the fully instantiated fair method.
The separate concrete routed-call budgets retain their actual
sparse membership counts. -/
theorem pairFromCountsM_within {V : Type} [Inhabited V] (x : Euler.Input n m)
    (d : RowData n m L) (a : FairCounts) (c : Fin m → V) (s t : Fin n)
    (ε q : V) (hCost : ℕ) :
    (pairFromCountsM x d a c s t ε q).Within (opFee hCost)
      (pairFeeWith n m a.outer
        (routingFee n m L d.vertexSize d.edgeSize a.residual)
        (routingFee n m L d.vertexSize d.edgeSize a.correction)) :=
  pairMWith_within x c _ _ s t ε q a.outer hCost _ _
    (fun b u caps S η => routingM_within (storedGraph x) d a.residual b u caps S η hCost)
    (fun b u caps S η => routingM_within (storedGraph x) d a.correction b u caps S η hCost)

/-- Exact linked correctness of the concrete provider, with no
directed routing oracle assumption. The numerical count and
represented fixed-family contracts supply all its hypotheses. -/
-- Sketch: Apply the actual routingM correctness theorem at
-- the two assigned accuracies and the represented pair theorem.
theorem pairFromCountsM_correct (x : Euler.Input n m) (d : RowData n m L)
    (a : FairCounts) {c : Fin m → ℝ} {cuts : List (Finset (Fin n))}
    {q ε γ : ℝ} {s t : Fin n} (hL : cuts.length = L) (hd : d.Rep (storedGraph x) cuts hL)
    (ha : a.Valid c ε q γ L)
    (h : BlockFlow.Approx.Fair.Fixed (storedGraph x) c cuts q)
    (hc : ∀ e, 0 ≤ c e) (hq : 1 ≤ q) (hst : s ≠ t)
    (he : 0 < ε) (he1 : ε ≤ 1) (hγ : 0 < γ)
    (hgap : ∀ e, 0 < c e → γ ≤ c e) :
    ∃ S f, evalExact (pairFromCountsM x d a c s t ε q) = some (S, f) ∧
      FairPair (storedGraph x) c s t (1 + ε) (cutSet S) f := by
  have hr := routingM_correctAt (storedGraph x) d cuts hL hd a.residual
    (accuracy ε q a.outer) (by simpa only [Nat.mul_comm] using ha.residual_budget)
  have hcor := routingM_correctAt (storedGraph x) d cuts hL hd a.correction
    (1 / (2 * q)) (by simpa only [Nat.mul_comm] using ha.correction_budget)
  exact pairMWith_correctAt x rfl h hc hq hst he he1 hγ hgap ha.outer_pos
    ha.outer_budget _ _ hr hcor

/-- Actual hierarchy fair call with the common public counts.
The same row data are reused throughout both phases. -/
def hierarchyPairM {V : Type} [Inhabited V] (x : Euler.Input n m)
    (d : RowData n m L) (B r : ℕ) (c : Fin m → V) (s t : Fin n) (ε q : V) :
    Method (OpRet V) (Option (Vector Bool n × (Fin m → V))) :=
  pairFromCountsM x d (publicCounts B r) c s t ε q

/-- Exact correctness on any actual hierarchy auxiliary request
with its common capacity and quality envelopes. The row count
comes from the nonempty sparse family, not from a dense matrix. -/
-- Sketch: Apply the hierarchy numerical-count theorem using
-- its actual sparse overlap, then the concrete provider result.
theorem hierarchyPairM_correct {G : Digraph n m} {c : Fin m → ℝ}
    (p : Params G c) (B r : ℕ) (hn : n ≤ B) (hm : m ≤ B)
    (hW : p.W ≤ (B : ℝ) + 1) (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r)
    (x : Euler.Input (n + 3) (m + (n + (n + n))))
    (d : RowData (n + 3) (m + (n + (n + n))) L)
    (cap : Fin (m + (n + (n + n))) → ℝ) (hcap : ∑ e, cap e ≤ p.auxTotalBound)
    (hc : ∀ e, 0 ≤ cap e) (hgap : ∀ e, 0 < cap e → p.γ ≤ cap e)
    (q : ℝ) (hq : 1 ≤ q) (hq' : q ≤ auxQualityBound B r)
    {cuts : List (Finset (Fin (n + 3)))} {levels : ℕ}
    (hlevels : levels ≤ levelCountBound B) (hoverlap : Overlap cuts (levels + 1))
    (hne : ∀ C ∈ cuts, C.Nonempty) (hL : cuts.length = L)
    (hd : d.Rep (storedGraph x) cuts hL)
    (hfixed : BlockFlow.Approx.Fair.Fixed (storedGraph x) cap cuts q)
    (s t : Fin (n + 3)) (hst : s ≠ t) :
    ∃ S f, evalExact (hierarchyPairM x d B r cap s t p.ε q) = some (S, f) ∧
      FairPair (storedGraph x) cap s t (1 + p.ε) (cutSet S) f := by
  have hrows := fairRows_le_bound B hn hlevels hoverlap hne
  simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
    Fintype.card_bool, hL] at hrows
  have hrows' : 2 * (L + 1) ≤ fairRowsBound B := by simpa [Nat.mul_comm] using hrows
  have ha := publicCounts_valid p B r hn hm hW hδ cap hcap q hq hq' L hrows'
  exact pairFromCountsM_correct x d (publicCounts B r) hL hd ha hfixed hc hq hst
    p.ε_pos (p.ε_le.trans (by norm_num)) p.γ_pos hgap

end BlockFlow.Impl.Fair
