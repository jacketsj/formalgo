import BlockFlow.Impl.Services.RationalGraphGridInput
import BlockFlow.Impl.Fair.TraceProvider

/-!
# Concrete certified graph arithmetic width

Instantiate the actual D26 fair callback width theorem, discharging
the final abstract provider premise of the complete hierarchy.
The resulting rational graph trace and reply substitution theorem
apply directly to natural split-weight numerators.
-/

namespace BlockFlow.Impl.Level

open BlockFlow.Impl.Fair

-- Sketch: The actual fair provider has exactly the supplied grid,
-- dimension, count and row-shape hypotheses.
theorem fairTraceAvailable (B r q : ℕ) : FairTraceAvailable B r q := by
  intro k l u x rows D ε quality caps hc hd he hq hn hm hk hj hs
  exact Trace.reply x rows B r ε quality hc hd he hq hn hm hk hj hs

end BlockFlow.Impl.Level

namespace BlockFlow.Impl.Services

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx BlockFlow.Approx.Level
open BlockFlow.Impl.Hierarchy BlockFlow.Impl.Sampling

variable {n m D q : ℕ}

-- Sketch: Instantiate the checked graph trace by the concrete
-- fair provider at the exact public counts.
theorem finiteGraphBuilder_trace_complete (G : Digraph n m) (w : Fin m → ℚ) (ell a : ℕ)
    (hn : n ≤ Online.bound ell) (hm : m ≤ Online.bound ell)
    (hD : 0 < D) (hDb : D ≤ 2^q) (hMb : Online.bound ell+1 ≤ 2^q)
    (hgrid : ∀ e, Denom D (w e))
    (hcap : ∀ e, |(2:ℚ)^(25*ell)*w e| ≤ (Online.bound ell : ℚ)+1) :
    Level.WidthTrace (graphOperandBits ell a q)
      (roundedFullMeasuredBuilderM (fun D z => pure (gridFloorRat D z)) G
        (Method.readVector (rationalScalePlan w ell).value) (Online.bound ell) (a+1)) :=
  finiteGraphBuilder_trace G w ell a (Level.fairTraceAvailable _ _ _) hn hm hD hDb hMb hgrid hcap

-- Sketch: The actual trimmed natural numerator input has the
-- same concrete width proof with its common denominator.
theorem finiteGraphGridBuilder_trace_complete (G : Digraph n m) (num : Fin m → ℕ) (S ell a : ℕ)
    (hn : n ≤ Online.bound ell) (hm : m ≤ Online.bound ell) (hS : 0 < S)
    (hcap : ∀ e, |(2:ℚ)^(25*ell)*((num e:ℚ)/S)| ≤ (Online.bound ell : ℚ)+1) :
    Level.WidthTrace (graphOperandBits ell a (graphInputBits S ell))
      (roundedFullMeasuredBuilderM (fun D z => pure (gridFloorRat D z)) G
        (Method.readVector (rationalScalePlan (fun e => (num e:ℚ)/S) ell).value)
        (Online.bound ell) (a+1)) :=
  finiteGraphGridBuilder_trace G num S ell a (Level.fairTraceAvailable _ _ _) hn hm hS hcap

-- Sketch: A scalar service correct on the public operand bound
-- gives the identical graph-specific sign tree and output meters.
theorem finiteGraphGridWithReply_eq_complete
    (reply : ∀ q : OpQ ℚ, Option (OpRet ℚ q))
    (G : Digraph n m) (num : Fin m → ℕ) (S ell a : ℕ)
    (hS : 0 < S)
    (hcap : ∀ e, |(2:ℚ)^(25*ell)*((num e:ℚ)/S)| ≤ (Online.bound ell : ℚ)+1)
    (hr : ∀ x, OpWidth (graphOperandBits ell a (graphInputBits S ell)) x →
      reply x = replyRat x) :
    finiteGraphWithReplyM reply G (fun e => (num e:ℚ)/S) ell a =
      finiteGraphSplitMeasuredM G (fun e => (num e:ℚ)/S) ell a :=
  finiteGraphGridWithReply_eq reply G num S ell a (Level.fairTraceAvailable _ _ _) hS hcap hr

end BlockFlow.Impl.Services
