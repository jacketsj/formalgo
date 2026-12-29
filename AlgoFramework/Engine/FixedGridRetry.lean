import Engine.FixedGridBitAttempt
import Engine.SlicedRetry

/-! The shared trial input, bit width and numerical thresholds stay
fixed during retries. Each attempt has its own disjoint bit slice. -/

namespace Engine.FixedGrid.Storage.Retry

abbrev Header := Begin.Input × Nat × Nat × Nat × Residual.CheckControls

abbrev Input := SlicedRetry.Input Header

def trial (x : Header × List Nat) : BitAttempt.Input :=
  ((x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.2), x.1.2.2.2.2)

def call (x : Header × List Nat) := BitAttempt.result (trial x)

def callPlan : Algorithm call := BitAttempt.plan.prepare trial

def result := SlicedRetry.run call

def plan : Algorithm result := SlicedRetry.plan call callPlan

def work := SlicedRetry.work call callPlan

theorem solves : plan.kernel.Solves (fun x y => y = result x) work :=
  SlicedRetry.solves call callPlan

end Engine.FixedGrid.Storage.Retry
