import BlockFlow.Impl.Level.RationalWidthPolylog
import BlockFlow.Impl.Level.RationalWidthMono
import BlockFlow.MaxFlow.Online.Distribution

/-! Public graph-guard bit allowance. The original hierarchy
width polynomial is evaluated at the fixed stage scale and
risk exponent. The extra fixed multiplier allows a shared
physical magnitude cap while preserving polynomial bit growth. -/

namespace BlockFlow.Impl.Finite.Outer

open Engine BlockFlow.Gen BlockFlow.Approx.Level BlockFlow.Impl.Level
open BlockFlow.Impl.Services

def graphStageBits (ell g : Nat) := (g+35)*ell+1

def graphCapBits (a ell g : Nat) :=
  1000000*(hierarchyWidthPolynomial (Online.bound ell) (gameExponent (a+1)) (graphStageBits ell g)+1)

theorem graphStageBits_poly (a g : Nat) :
    ∃ C d : Nat, ∀ ell, 1 ≤ ell →
      hierarchyWidthPolynomial (Online.bound ell) (gameExponent (a+1)) (graphStageBits ell g) ≤ C*ell^d := by
  have hq := (PolynomialIn.const logCount (g+36)).mul (PolynomialIn.identity logCount)
  obtain ⟨C,d,h⟩ := (hierarchyWidth_polylog (gameExponent (a+1)) hq).bound
  refine ⟨C*38^d,d,fun ell he => ?_⟩
  let B := Online.bound ell
  have hlow : ell ≤ logCount B := by
    have h := Nat.clog_mono_right 2 (show B ≤ B+1 by omega)
    unfold B Online.bound at h
    rw [Nat.clog_pow 2 _ (by decide)] at h
    unfold B Online.bound logCount
    omega
  have hhigh : logCount B+1 ≤ 38*ell := by
    unfold B Online.bound logCount
    have h : 2^(35*ell)+1 ≤ 2^(35*ell+1) := by
      rw [pow_succ]
      have hp : 0 < (2:Nat)^(35*ell) := by positivity
      omega
    have hc := Nat.clog_le_of_le_pow h
    omega
  have hs : graphStageBits ell g ≤ (g+36)*ell := by
    unfold graphStageBits
    rw [show (g+36)*ell=(g+35)*ell+ell by ring]
    omega
  have hi := hs.trans (Nat.mul_le_mul_left _ hlow)
  calc
    _ ≤ hierarchyWidthPolynomial B (gameExponent (a+1)) ((g+36)*logCount B) :=
      hierarchyWidth_mono B (gameExponent (a+1)) hi
    _ ≤ C*(logCount B+1)^d := h B
    _ ≤ C*(38*ell)^d := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hhigh d)
    _ = _ := by rw [mul_pow]; ring

theorem graphCapBits_poly (a g : Nat) :
    ∃ C d : Nat, ∀ ell, 1 ≤ ell → graphCapBits a ell g ≤ C*ell^d := by
  obtain ⟨C,d,h⟩ := graphStageBits_poly a g
  refine ⟨1000000*(C+1),d,fun ell he => ?_⟩
  unfold graphCapBits
  have h1 : 1 ≤ ell^d := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ 1000000*(C*ell^d+ell^d) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (h ell he) h1)
    _ = _ := by ring

end BlockFlow.Impl.Finite.Outer
