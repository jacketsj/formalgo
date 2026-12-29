import BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup

/-! # Reuse the scheduled driver with the finite trial law

The graph oracle, stage arithmetic and final readout here are those
of Problem.solve. The local obligations concern the block transaction
and evaluation on the chosen grid at each live call. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup
open Engine BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Ipm.Start
open BlockFlow.Gen.Curvature BlockFlow.Spec BlockFlow.Ipm.Saddle
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Nonlinear.Refine

variable {I : BlockInstance} {d : Problem I} {a k : ℕ} {hk : BlockWidth I k}

structure Family (d : Problem I) (a : ℕ) (hk : BlockWidth I k) where
  provide : ∀ c : Call d (cutQuality d.R a) (cutOverlap d.R), Local c hk
  ready : ∀ c, (provide c).Ready

namespace Family
variable (f : Family d a hk)

noncomputable def solver : d.Backend a :=
  backend (chosenRetries d.R a) (fun c => (f.provide c).service (f.ready c))

noncomputable def solve := d.solve f.solver

theorem sound {out : ExitResult I} (ho : some out ∈ f.solve.support) :
    Solved d.ε d.δ out ∧ Margin (exitMargin d.R) out :=
  d.solve_sound f.solver ho

theorem almost :
    Almost f.solve
      (fun out => ∃ sol, out = some sol ∧ Solved d.ε d.δ sol ∧ Margin (exitMargin d.R) sol)
      (ENNReal.ofReal (1 / d.R ^ a)) :=
  d.solve_almost f.solver

end Family
end BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup
