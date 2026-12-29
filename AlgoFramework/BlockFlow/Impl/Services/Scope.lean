import BlockFlow.Impl.Services.Program

/-!
# Restrict graph sampling to a fixed driver shape

A single driver instance uses exactly one graph size and bit length.
The restricted program immediately rejects other requests. This
permits a uniform pathwise price without an assumption on replies.
-/

namespace BlockFlow.Impl.Services

open Engine

structure Scope where
  n : ℕ
  m : ℕ
  ell : ℕ

/-- The dimensions in a numerical request are those of the
reduced problem, before splitting each edge. -/
def Scope.matchesRequest {V : Type} (t : Scope) (r : Online.Request V) : Bool :=
  decide (r.n = t.n ∧ r.m = t.m ∧ r.ell = t.ell)

namespace Program

variable {V : Type} (d : Program V) (t : Scope)

/-- Only shape-compatible graph requests reach the hierarchy. -/
def restrict : Program V where
  rows r := if t.matchesRequest r then d.rows r else pure none
  controls := d.controls

/-- A local fee envelope for a graph sampler, and a uniform bound
for the fixed number of scalar parameter injections. -/
structure Fits (hCost c u : ℕ) : Prop where
  rows : ∀ r, r.n = t.n → r.m = t.m → r.ell = t.ell →
    (d.rows r).Within (Level.queryFee hCost) c
  controls : ∀ x, (d.controls x).Within (Spec.opFee hCost) u

-- Sketch: The mismatch path asks no questions.
theorem restrict_priced {hCost c u : ℕ} (h : d.Fits t hCost c u) :
    (d.restrict t).Priced hCost c u := by
  refine ⟨?_, h.controls⟩
  intro r
  simp only [restrict, Scope.matchesRequest, decide_eq_true_eq]
  split
  · rename_i he
    exact h.rows r he.1 he.2.1 he.2.2
  · exact Method.within_pure _ _

-- Sketch: At the required shape the original method runs verbatim.
theorem restrict_family (p : Program ℝ) (r : Online.Request ℝ)
    (hn : r.n = t.n) (hm : r.m = t.m) (hb : r.ell = t.ell) :
    (p.restrict t).kernel.family r = p.kernel.family r := by
  simp only [kernel, restrict, Scope.matchesRequest, decide_eq_true_eq, hn, hm, hb,
    and_self, if_true]

end Program

end BlockFlow.Impl.Services
