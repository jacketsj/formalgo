import Engine.RationalArithmetic
import Engine.MapCallsBound
import Engine.Coordinates

/-!
# Directed interval selection by shared vertex potentials

An edge supplies its two indices, its forward endpoint and the
unsigned magnitude of its reverse endpoint. Read the same potential
array throughout the traversal. Ties choose the reverse direction.
-/

namespace Engine.RationalWords.OrientedBox

abbrev Edge := Nat × Nat × Words × Words
abbrev Input := List Edge × List Words

/-- Canonical negation only swaps the two numerator fields. -/
def opposite (x : Words) : Words := ((x.1.2, x.1.1), x.2)

-- Sketch: Negation preserves the reduced positive denominator.
theorem opposite_encode (a : ℚ) : opposite (encode a) = encode (-a) := by
  simp [opposite, encode, MachineKit.Signed.domain_encode,
    MachineKit.Signed.pos, MachineKit.Signed.neg]

def choose (q : Words × Words × Words × Words) : Words :=
  let a := FixedGrid.scale q.2.1.2 q.1.1
  let b := FixedGrid.scale q.1.2 q.2.1.1
  if a.1 + b.2 ≤ a.2 + b.1 then opposite q.2.2.2 else q.2.2.1

theorem choose_eq (a b u v : Words) :
    choose (a,b,u,v) = if le (a,b) then opposite v else u := by
  simp [choose, le, FixedGrid.le]

def select (p : List Words) (e : Edge) : Words :=
  choose (p.getD e.2.1 zero, p.getD e.1 zero, e.2.2)

def output (x : Input) : List Words := x.1.map (select x.2)

def localPlan : Algorithm (fun x : List Words × Edge => select x.1 x.2) :=
  (Algorithm.act (fun x : List Words × Edge =>
    (x.1.getD x.2.2.1 zero, x.1.getD x.2.1 zero, x.2.2.2))).map choose

def plan : Algorithm output := Algorithm.mapCaptured select localPlan

def work (x : Input) := x.1.length * 5 + 2

-- Sketch: The two shared-array reads and comparison are a pair
-- of fixed expressions per edge in the captured-map compiler.
theorem solves : plan.kernel.Solves (fun x y => y = output x) work :=
  plan.correct.bound fun x => Algorithm.mapCaptured_cost_le localPlan x 2 (fun _ _ => le_rfl)

end Engine.RationalWords.OrientedBox
