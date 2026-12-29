import BlockFlow.Impl.Hierarchy.RoundedBuilder
import BlockFlow.Impl.Level.RationalSigns

/-!
# Finite graph builder entry point

Use exact reduced rational arithmetic for the supported scalar
operations and dyadic floor for normalized CMG replay. The remaining
interface requests only fresh local sign tapes. The following
transfer theorem composes a representation proof of this actual
builder with the already established rounded hierarchy guarantee.
-/

namespace BlockFlow.Impl.Hierarchy

open Engine BlockFlow.Spec BlockFlow.Approx BlockFlow.Approx.Level
open BlockFlow.Impl.Services BlockFlow.Impl.Sampling
open scoped ENNReal

/-- Explicit finite rational builder. The dyadic floor is a pure
rational/integer calculation and has its separate bit-width bound. -/
def roundedBuilderRat : Builder ℚ :=
  roundedBuilderM (fun D z => pure (gridFloorRat D z))

/-- Execute deterministic rational arithmetic and expose only the
fresh sign tape requests. The outer option detects unsupported
scalar requests; a complete linked execution has none. -/
def finiteBuilder {n m : ℕ} (G : Digraph n m) (c : Fin m → ℚ) (B a : ℕ) :
    Method Level.SignRet (Option (Option (Family n))) :=
  Level.rationalSigns (roundedBuilderRat G c B a)

-- Sketch: A successful representation link with equal row layouts
-- yields equality of the complete sign-query method, and the real
-- sign interpretation is the original hierarchy output law.
theorem finiteBuilder_law {n m : ℕ} (G : Digraph n m) (c : Fin m → ℚ) (B a : ℕ)
    (h : Level.LevelLink Eq (roundedBuilderRat G c B a)
      (roundedBuilderReal G (fun e => (c e : ℝ)) B a)) :
    (finiteBuilder G c B a).interpret Level.signProvide =
      ((roundedBuilderReal G (fun e => (c e : ℝ)) B a).interpret Level.provide).map some := by
  unfold finiteBuilder
  rw [Level.SignLink.eq h]
  change ((Level.realSigns (roundedBuilderReal G (fun e => (c e : ℝ)) B a) >>= fun x => pure (some x)).interpret
    Level.signProvide) = _
  rw [Method.interpret_bind, Level.realSigns_law, PMF.map]
  rfl

-- Sketch: Every successfully coupled sign execution returns the
-- same row layout and inherits the unchanged risk and quality.
theorem finiteBuilder_almost_of_link {n m : ℕ} (G : Digraph n m) (c : Fin m → ℚ) (B a : ℕ)
    (h : Level.LevelLink Eq (roundedBuilderRat G c B a)
      (roundedBuilderReal G (fun e => (c e : ℝ)) B a))
    (hB : 1 ≤ B) (hn : n ≤ B) (hm : m ≤ B)
    (hc : ∀ e, 1 ≤ c e) (hcap : ∀ e, c e ≤ (B : ℚ) + 1) :
    Almost ((finiteBuilder G c B a).interpret Level.signProvide)
      (fun x => ∃ y, x = some y ∧ Constructed G (fun e => (c e : ℝ)) B a y)
      (ENNReal.ofReal (1 / ((B : ℝ) + 1) ^ a)) := by
  rw [finiteBuilder_law G c B a h]
  have hr := roundedBuilderReal_reliable G (fun e => (c e : ℝ)) B a hB hn hm
    (fun e => by exact_mod_cast hc e) (fun e => by exact_mod_cast hcap e)
  exact Almost.map _ (hr.monoOn fun y _ hy => ⟨y, rfl, hy⟩)

end BlockFlow.Impl.Hierarchy
