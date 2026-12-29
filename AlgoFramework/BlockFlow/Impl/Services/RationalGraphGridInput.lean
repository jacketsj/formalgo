import BlockFlow.Impl.Services.RationalGraphWidth

/-!
# Exact grid input to the finite graph service

Natural numerators from the finite trimmed point share one positive
denominator. The dyadic graph multiplication preserves that
denominator, so it enters the public bit envelope directly.
-/

namespace BlockFlow.Impl.Services

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx BlockFlow.Approx.Level
open BlockFlow.Impl.Hierarchy BlockFlow.Impl.Sampling

variable {n m : ℕ}

/-- Input bit parameter for exact rational split weights. -/
def graphInputBits (S ell : ℕ) : ℕ := Nat.clog 2 S + 35*ell + 1

-- Sketch: The grid and the public scaled magnitude both fit
-- this bit parameter.
theorem graphInputBits_bounds (S ell : ℕ) :
    S ≤ 2^(graphInputBits S ell) ∧ Online.bound ell + 1 ≤ 2^(graphInputBits S ell) := by
  have hs := Nat.le_pow_clog (by decide : 1 < 2) S
  have hB : Online.bound ell + 1 ≤ 2^(35*ell+1) := by
    unfold Online.bound
    rw [pow_succ]
    have hp : 0 < (2:ℕ)^(35*ell) := by positivity
    omega
  exact ⟨hs.trans (Nat.pow_le_pow_right (by decide) (by unfold graphInputBits; omega)),
    hB.trans (Nat.pow_le_pow_right (by decide) (by unfold graphInputBits; omega))⟩

-- Sketch: Every split value has the shared declared denominator.
theorem splitWeights_denom (num : Fin m → ℕ) (S : ℕ) :
    ∀ e, Denom S ((num e : ℚ)/S) := by
  intro e
  simpa only [Int.cast_natCast] using Denom.frac (num e : ℤ) S

-- Sketch: Apply the checked eager builder trace directly to
-- the exact rational grid-input capacities.
theorem finiteGraphGridBuilder_trace (G : Digraph n m) (num : Fin m → ℕ) (S ell a : ℕ)
    (hfair : Level.FairTraceAvailable (Online.bound ell) (gameExponent (a+1))
      (graphInputBits S ell))
    (hn : n ≤ Online.bound ell) (hm : m ≤ Online.bound ell) (hS : 0 < S)
    (hcap : ∀ e, |(2:ℚ)^(25*ell)*((num e:ℚ)/S)| ≤ (Online.bound ell : ℚ)+1) :
    Level.WidthTrace (graphOperandBits ell a (graphInputBits S ell))
      (roundedFullMeasuredBuilderM (fun D z => pure (gridFloorRat D z)) G
        (Method.readVector (rationalScalePlan (fun e => (num e:ℚ)/S) ell).value)
        (Online.bound ell) (a+1)) :=
  finiteGraphBuilder_trace G _ ell a hfair hn hm hS (graphInputBits_bounds S ell).1
    (graphInputBits_bounds S ell).2 (splitWeights_denom num S) hcap

-- Sketch: A width-correct scalar reply implementation returns
-- the same graph family and work counters on every tape.
theorem finiteGraphGridWithReply_eq (reply : ∀ q : OpQ ℚ, Option (OpRet ℚ q))
    (G : Digraph n m) (num : Fin m → ℕ) (S ell a : ℕ)
    (hfair : Level.FairTraceAvailable (Online.bound ell) (gameExponent (a+1))
      (graphInputBits S ell))
    (hS : 0 < S)
    (hcap : ∀ e, |(2:ℚ)^(25*ell)*((num e:ℚ)/S)| ≤ (Online.bound ell : ℚ)+1)
    (hr : ∀ x, OpWidth (graphOperandBits ell a (graphInputBits S ell)) x →
      reply x = replyRat x) :
    finiteGraphWithReplyM reply G (fun e => (num e:ℚ)/S) ell a =
      finiteGraphSplitMeasuredM G (fun e => (num e:ℚ)/S) ell a :=
  finiteGraphWithReplyM_eq reply G _ ell a hfair hS (graphInputBits_bounds S ell).1
    (graphInputBits_bounds S ell).2 (splitWeights_denom num S) hcap hr

end BlockFlow.Impl.Services
