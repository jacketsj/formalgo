import BlockFlow.MaxFlow.Bridge.FiniteSearchBudget
import BlockFlow.Impl.Finite.OuterGuardedBill
import BlockFlow.Impl.Finite.OuterRetryBudget
import BlockFlow.Impl.Services.RationalGraphPolylog

/-!
# Public work coefficients of the checked provider

The graph coefficient depends on the logarithm of the dimension
envelope. The solver iterations are linear in the active size.
Only logarithmic factors multiply either resource.
-/

namespace BlockFlow.MaxFlow.Input.Resource

open Engine BlockFlow.Gen BlockFlow.Impl BlockFlow.Impl.Services
open BlockFlow.Ipm.Driver BlockFlow.Approx.Level BlockFlow.Impl.Finite.Outer

open BlockFlow.Impl.Finite BlockFlow.Impl.Settings BlockFlow.Impl.Runtime BlockFlow.Impl.Finite.Serialization

theorem dimension : Linear (fun P => P.normalized.n + P.normalized.redEdges) :=
  size.add reduced

theorem graphSize : Linear (fun P => 1 + P.normalized.n + 5*P.normalized.redEdges) :=
  ((fixed 1).add size).add (Linear.left (constant 5) reduced)

set_option maxHeartbeats 1500000 in
-- Keep the hierarchy polynomial folded while matching its online scale.
theorem graphDigits (a : ℕ) :
    Linear (fun P => P.normalized.graphBitBill (ell P) a) := by
  have h := Linear.left (poly (graphCoefficient_polylog a)) graphSize
  unfold graphCoefficient at h
  unfold graphBitBill
  exact h

theorem graphWork (a : ℕ) :
    Linear (fun P => total (P.normalized.graphBill (ell P) a)) := by
  obtain ⟨C,d,h⟩ := finiteGraphWorkPolynomial_poly a
  have hs : Small (fun P => finiteGraphWorkPolynomial (ell P) a) :=
    ((constant C).mul (bits.pow d)).mono fun P =>
      h (ell P) (scaleBits_pos P.normalized.decisionScale_two_le)
  have hg := Linear.left hs graphSize
  exact (hg.add hg).add (fixed 0)

theorem iterations (a : ℕ) :
    Linear (fun P => iterationCap a (ell P) (P.normalized.n + P.normalized.redEdges)) :=
  (Linear.left (constant (iterationCoeffNat a)) dimension).mul (bits.pow 24)

theorem digits (a : ℕ) : Small (fun P => digitCap a (ell P)) :=
  (constant _).mul bits

theorem tape (a : ℕ) :
    Linear (fun P => tapeCap a (ell P) (P.normalized.n + P.normalized.redEdges)) :=
  Linear.left ((constant (a+15)).mul bits)
    ((iterations a).mul ((digits a).add (digits a)))

theorem retries (a : ℕ) :
    Linear (fun P => retryCap a (ell P) (P.normalized.n + P.normalized.redEdges)) := by
  have h := (iterations a).add
    (Linear.left (((constant 112).mul bits).add (constant 7)) dimension)
  exact (Linear.left ((constant 2000).mul (((constant (a+15)).mul bits).add (constant 1)))
    (h.add (fixed 1))).mul (((constant (localCoeff a)).mul bits).pow 2)

theorem count : Linear (fun P => P.normalized.familyCountCap (ell P)) :=
  Linear.left ((constant 112).mul bits) dimension

theorem volume : Linear (fun P =>
    (112*ell P)*(2*P.normalized.n + 5*P.normalized.redEdges)) :=
  Linear.left ((constant 112).mul bits)
    ((Linear.left (constant 2) size).add (Linear.left (constant 5) reduced))

theorem capacity : Linear (fun P => P.normalized.familyCapacity (112*ell P)) :=
  (Linear.left (constant 4) volume).add (Linear.left (constant 4) reduced)

theorem reserve : Linear (fun P => buildReserve P.normalized.n P.normalized.redEdges
    P.normalized.redEdges P.normalized.redEdges (P.normalized.familyCountCap (ell P))
    (112*ell P)) := by
  have h := (size.add (Linear.left (constant 4) reduced)).add reduced
  exact Linear.left (constant 500) ((((h.add count).add reduced).add (fixed 1)).add volume)

theorem serializer (a g : ℕ) : Small (fun P => serializerWidth a (ell P) g) := by
  have hp : Small (fun P => publicWidth a (ell P) g) :=
    ((constant settingsWidthCoeff).mul (((constant 112).mul bits).add
      (constant (Nat.clog 2 (a+1))))).add ((constant (localCoeff a+g+32)).mul bits)
  have hb := (((constant 8).mul hp).add ((constant 101).mul bits)).add (constant 3)
  exact ((constant 128).mul (((constant 16).mul (hb.add (constant 1))).add
    (constant 1))).add (constant 6)

end BlockFlow.MaxFlow.Input.Resource
