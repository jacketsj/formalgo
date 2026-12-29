import Engine.FixedGridPrepare
import Engine.FixedGridInit
import Engine.FixedGridTrial

/-!
# Preparing and initializing a finite trial

Assemble immutable tables once. Keep the same static data in the
trial environment while initializing the primal, column caches and
mutable top tree. No mutable state is supplied by the caller.
-/

namespace Engine.FixedGrid.Storage.Launch

/-- Arithmetic parameters, dimensions, sampler controls, norm
threshold and number of primal coordinates. -/
abbrev Controls := Params × Shape × SamplerParams × Nat × Nat

abbrev Input := Prepare.Input × Controls
abbrev Start := TrialEnv × Mutable

def split (x : (Static × SamplerTables) × Controls) : TrialEnv × InitInput :=
  ((x.1.1, x.2.1, x.2.2.1, x.1.2, x.2.2.2.1, x.2.2.2.2.1),
    x.1.1, x.2.1, x.2.2.1, x.2.2.2.2.2)

def frame (x : Input) := split (Prepare.build x.1, x.2)

def build (x : Input) : Start :=
  let z := frame x
  (z.1, initState z.2)

def plan : Algorithm build :=
  ((Prepare.plan.first Controls).map split).thenDo (initializePlan.second TrialEnv)

/-- Linear setup plus the initial top-tree point updates. -/
def work (x : Input) : Nat :=
  let p := x.2.2.1.1
  let q := x.2.2.1.2.1
  let h := x.2.2.1.2.2.1
  let N := x.2.2.1.2.2.2
  Prepare.work x.1 + 1 +
    (x.2.2.2.2.2 + 3 * p + 2 * N + (p + q + p) * (2 * (h + 1) + 13) + 17)

-- Sketch: The initialization cost only refers to public dimensions.
-- The one additional operation arranges the shared records.
theorem cost_le (x : Input) : plan.cost x ≤ work x :=
  Nat.add_le_add (Nat.add_le_add (Prepare.plan_cost x.1).le le_rfl)
    (initializePlan_cost_le (frame x).2)

-- Sketch: Compose the two proved plans on their common layout.
theorem solves : plan.kernel.Solves (fun x y => build x = y) work :=
  (plan.solves fun _ => rfl).bound cost_le

end Engine.FixedGrid.Storage.Launch
