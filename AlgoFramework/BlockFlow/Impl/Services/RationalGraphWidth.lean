import BlockFlow.Impl.Services.RationalGraphSplitMeasure
import BlockFlow.Impl.Hierarchy.RationalConcreteWidth
import BlockFlow.Impl.Level.RationalTraceErasure

/-!
# Width of the actual finite graph-service arithmetic

The dyadic graph scale is integral, so it preserves the common
input denominator. The scaled capacities fit the same public
graph magnitude envelope. The fully measured rounded builder
has the identical scalar requests as its erased specification,
and therefore the checked hierarchy trace bounds its actual
rational execution as well.
-/

namespace BlockFlow.Impl.Services

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx BlockFlow.Approx.Level
open BlockFlow.Impl.Hierarchy BlockFlow.Impl.Sampling

variable {n m D q : ℕ}

/-- Public rational operand width of the graph service. The
incoming common denominator and scaled capacity magnitude fit
the q-bit bounds. -/
def graphOperandBits (ell a q : ℕ) : ℕ :=
  Level.hierarchyWidthPolynomial (Online.bound ell) (gameExponent (a+1)) q

-- Sketch: Multiplication by the integral dyadic scale keeps the
-- original common denominator. Its magnitude follows the scaled
-- input envelope supplied by the trimmed point.
theorem rationalScale_grid (w : Fin m → ℚ) (ell : ℕ)
    (hgrid : ∀ e, Denom D (w e))
    (hcap : ∀ e, |(2:ℚ)^(25*ell)*w e| ≤ (Online.bound ell : ℚ)+1) :
    ∀ e, GridBound D (Online.bound ell+1) (Method.readVector (rationalScalePlan w ell).value e) := by
  rw [rationalScalePlan_value]
  intro e
  have hs : Denom 1 ((2:ℚ)^(25*ell)) := by
    simpa only [Nat.cast_ofNat, Nat.cast_pow] using
      (Denom.natCast (2^(25*ell)) 1)
  exact ⟨by simpa using hs.mul (hgrid e),by simpa using hcap e⟩

-- Sketch: The eager measured builder erases to the existing
-- rounded builder exactly as a scalar/sign method. Its original
-- all-sign-path width theorem therefore transfers by map erasure.
theorem finiteGraphBuilder_trace (G : Digraph n m) (w : Fin m → ℚ) (ell a : ℕ)
    (hfair : Level.FairTraceAvailable (Online.bound ell) (gameExponent (a+1)) q)
    (hn : n ≤ Online.bound ell) (hm : m ≤ Online.bound ell)
    (hD : 0 < D) (hDb : D ≤ 2^q) (hMb : Online.bound ell+1 ≤ 2^q)
    (hgrid : ∀ e, Denom D (w e))
    (hcap : ∀ e, |(2:ℚ)^(25*ell)*w e| ≤ (Online.bound ell : ℚ)+1) :
    Level.WidthTrace (graphOperandBits ell a q)
      (roundedFullMeasuredBuilderM (fun D a => pure (gridFloorRat D a)) G
        (Method.readVector (rationalScalePlan w ell).value) (Online.bound ell) (a+1)) := by
  apply (Level.WidthTrace.map_iff _ _ Prod.fst).mp
  rw [roundedFullMeasuredBuilderM_value]
  exact roundedBuilderRat_trace_checked G _ hfair (rationalScale_grid w ell hgrid hcap)
    hD hDb hMb hn hm

/-- The finite graph service with the supplied compiled rational
reply implementation. Its structural and numerical counters remain
separate and its only remaining requests are fresh sign tapes. -/
def finiteGraphWithReplyM (reply : ∀ q : OpQ ℚ, Option (OpRet ℚ q))
    (G : Digraph n m) (w : Fin m → ℚ) (ell a : ℕ) :
    Method Level.SignRet (Option (Family n) × ℕ × ℕ) := do
  let envelope := dyadicPlan (35*ell)
  let B := envelope.value
  if n ≤ B ∧ m ≤ B then
    let plan := rationalScalePlan w ell
    let out ← Level.rationalSignsMeasuredWith reply (roundedFullMeasuredBuilderM
      (fun D z => pure (gridFloorRat D z)) G (Method.readVector plan.value) B (a+1))
    match out with
    | none => pure (none, plan.cost+envelope.cost+8,0)
    | some ((f,cost),q) => pure (f,cost+plan.cost+envelope.cost+8,q)
  else pure (none,envelope.cost+8,0)

-- Sketch: Out-of-envelope dimensions take the same pure failure
-- branch. Within the envelope the complete eager builder trace
-- proves equality under the supplied width-correct reply service.
theorem finiteGraphWithReplyM_eq (reply : ∀ q : OpQ ℚ, Option (OpRet ℚ q))
    (G : Digraph n m) (w : Fin m → ℚ) (ell a : ℕ)
    (hfair : Level.FairTraceAvailable (Online.bound ell) (gameExponent (a+1)) q)
    (hD : 0 < D) (hDb : D ≤ 2^q) (hMb : Online.bound ell+1 ≤ 2^q)
    (hgrid : ∀ e, Denom D (w e))
    (hcap : ∀ e, |(2:ℚ)^(25*ell)*w e| ≤ (Online.bound ell : ℚ)+1)
    (hr : ∀ x, OpWidth (graphOperandBits ell a q) x → reply x = replyRat x) :
    finiteGraphWithReplyM reply G w ell a = finiteGraphSplitMeasuredM G w ell a := by
  unfold finiteGraphWithReplyM finiteGraphSplitMeasuredM
  simp only [(dyadicPlan_spec _).1]
  by_cases h : n ≤ 2^(35*ell) ∧ m ≤ 2^(35*ell)
  · rw [if_pos h,if_pos h]
    have ht := finiteGraphBuilder_trace G w ell a hfair h.1 h.2 hD hDb hMb hgrid hcap
    rw [show 2 ^ (35 * ell) = Online.bound ell from rfl]
    rw [Level.rationalSignsMeasuredWith_eq _ _ ht reply hr]
    rfl
  · rw [if_neg h,if_neg h]

end BlockFlow.Impl.Services
