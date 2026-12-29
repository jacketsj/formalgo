import BlockFlow.Impl.Finite.OuterTapeBudget

/-! Public natural allowance for the guarded finite retry. -/

namespace BlockFlow.Impl.Finite.Outer
open BlockFlow.Gen BlockFlow.Ipm.Driver

/-- Uniform public owned-retry budget. Only the linear graph size
and fixed powers of its scale logarithm enter the bound. -/
def retryCap (a ell size : ℕ) : ℕ :=
  2000*((a+15)*ell+1)*(iterationCap a ell size+(112*ell+7)*size+1)*(localCoeff a*ell)^2

end BlockFlow.Impl.Finite.Outer
