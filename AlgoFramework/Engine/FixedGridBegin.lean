import Engine.FixedGridLoadColumns
import Engine.FixedGridLaunch

/-!
# Complete trial initialization from sparse primitive words

The only column fields are keys, integer masses, lengths, offsets
from the system and a common height limit. Both the column forest
and top-level mutable sampler are constructed by the program.
-/

namespace Engine.FixedGrid.Storage.Begin

abbrev Input := ((LoadColumns.Input × List Parts) × Prepare.Rows) × Launch.Controls

def setup (x : Input) : Launch.Input :=
  (((LoadColumns.build x.1.1.1, x.1.1.2), x.1.2), x.2)

def build (x : Input) := Launch.build (setup x)

def plan : Algorithm build :=
  (((LoadColumns.plan.first (List Parts)).first Prepare.Rows).first Launch.Controls).thenDo
    Launch.plan

def work (x : Input) : Nat :=
  let p := x.2.2.1.1
  let q := x.2.2.1.2.1
  let h := x.2.2.1.2.2.1
  let N := x.2.2.1.2.2.2
  LoadColumns.work x.1.1.1 +
    (9 * x.1.1.1.2.1.length + 8 * x.1.1.2.length + 8 * x.1.2.1.1.length + 27 + 1 +
      (x.2.2.2.2.2 + 3 * p + 2 * N + (p + q + p) * (2 * (h + 1) + 13) + 17))

-- Sketch: The two length vectors have the same public length,
-- including when the observed weight payload is too short.
theorem cost_le (x : Input) : plan.cost x ≤ work x := by
  have hl : (LoadColumns.build x.1.1.1).2.1.1.length = x.1.1.1.2.1.length := by
    simp [LoadColumns.build, TreeShape.layout, TreeShape.sizes, TreeShape.table,
      LoadColumns.args]
  apply (Nat.add_le_add (LoadColumns.cost_le x.1.1.1) (Launch.cost_le (setup x))).trans
  simp only [work, Launch.work, Prepare.work, setup, hl]
  change LoadColumns.work _ + (8 * x.1.1.1.2.1.length + _ + _ + _ + _ + _ + _) ≤ _
  omega

theorem solves : plan.kernel.Solves (fun x y => y = build x) work :=
  plan.correct.bound cost_le

end Engine.FixedGrid.Storage.Begin
