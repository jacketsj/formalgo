import BlockFlow.Ipm.Nonlinear.Words.Runtime.Mount

/-! # Proof-independent packed trial settings

The installed grid depends on public trial numbers and the
dimensions of the saddle system. The exact solution, region and
context correctness proofs are not involved in its construction. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.RawSetup
open BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Rbcd.Budget
open BlockFlow.Ipm.Nonlinear.Cap.Stored BlockFlow.Ipm.Nonlinear.Refine

/-- The numerical parameters read when constructing the packed
program and its common grid. -/
structure Numbers where
  U : ℝ
  s : ℝ
  k : ℝ
  Lc : Nat
  LF : ℝ
  η : ℝ
  ζ : ℝ
  K : Nat

namespace Numbers
variable (u : Numbers)

noncomputable def ofTrial {S : SaddleSystem} {D K : Nat} (t : Trial S D K) : Numbers :=
  ⟨t.U,t.s,t.k,t.Lc,t.LF,t.η,t.ζ,K⟩

noncomputable def magnitude (S : SaddleSystem) := max (cutoff u.U) (S.q : ℝ)

noncomputable def sampleBits (S : SaddleSystem) :=
  scaleBits ((1024*(u.magnitude S)^4+1)*
    ((S.p+S.q:ℝ)*(2*(2048*u.U)^2))/allowance u.ζ u.K)

noncomputable def priceTolerance :=
  min 1 (allowance u.ζ u.K/(4*(priceBound u.U+1)))

noncomputable def predictBits (S : SaddleSystem) :=
  scaleBits (8192*(1+priceBound u.U)*(u.magnitude S)^5/u.priceTolerance)

noncomputable def halfTolerance := slack u.η u.LF u.s/2

noncomputable def priceResidualBits (S : SaddleSystem) :=
  scaleBits (6*u.magnitude S/u.halfTolerance)

noncomputable def primalResidualBits (S : SaddleSystem) :=
  scaleBits (10*u.magnitude S/u.halfTolerance)

noncomputable def gridBits (S : SaddleSystem) :=
  max (max (u.sampleBits S) (u.predictBits S)) (max (u.priceResidualBits S) (u.primalResidualBits S))

noncomputable def correctionTolerance :=
  min 1 (min ((1/4:ℝ)/(16*(2*priceBound u.U)^2))
    (u.priceTolerance/((u.Lc+1:ℝ)*(256*(priceBound u.U)^3))))

noncomputable def correctionBits (S : SaddleSystem) :=
  scaleBits ((1+1024*(u.magnitude S)^4+2*priceBound u.U*S.N)/u.correctionTolerance)

variable {S : SaddleSystem} {D K : Nat} (t : Trial S D K)

-- Sketch: all stored precision settings read precisely these
-- numerical fields of the trial structure.
theorem gridBits_eq : (ofTrial t).gridBits S=Setup.bits t := rfl

theorem correctionBits_eq : (ofTrial t).correctionBits S=Correction.bits t := rfl

end Numbers
end BlockFlow.Ipm.Nonlinear.Words.Runtime.RawSetup
