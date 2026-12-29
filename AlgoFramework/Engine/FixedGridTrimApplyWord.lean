import Engine.FixedGridTrimApply
import Engine.Tabulate
import MachineKit.FunctionPlans
import MachineKit.WordDispatch

/-! A variable-size word array of updated flows, using the original edge
coefficient / flow table, edge-to-group indices, and multiplier numerators.
The indexed plan allocates the output once. -/

namespace Engine.FixedGridTrim.Apply
open GridBracket FixedGridFraction

abbrev Input := Nat × List Row × List Nat × List Nat

def rowAt (x : Input) (i : Nat) : Row := x.2.1.getD i (0,0)

def multiplier (x : Input) (i : Nat) : Nat := x.2.2.2.getD (x.2.2.1.getD i 0) 0

def entry (x : Input) (i : Nat) : Nat := index x.1 (multiplier x i) (rowAt x i)

def update (x : Input) : List Nat :=
  (List.range x.2.1.length).map (entry x)

theorem update_length (x : Input) : (update x).length = x.2.1.length := by simp [update]

theorem update_entry (x : Input) {i : Nat} (hi : i < x.2.1.length) :
    (update x).getD i 0 = entry x i := by
  simp [update, List.getD_eq_getElem?_getD, List.getElem?_range hi]

/-- The finite output satisfies the exact grid update and its conditional
real-value approximation at every table row. -/
def Valid (x : Input) (rs : List Nat) : Prop :=
  rs = update x ∧ ∀ i < x.2.1.length,
    rs.getD i 0 ≤ (rowAt x i).2 ∧
    ∀ a f ea ef : ℝ, 0 < x.1 → 0 < a → 0 ≤ f →
      |point x.1 (rowAt x i).1 - a| ≤ ea → |point x.1 (rowAt x i).2 - f| ≤ ef →
      |point x.1 (rs.getD i 0) - flow a f (point x.1 (multiplier x i))| ≤
        1 / (x.1 : ℝ) + ef + (f / a) * ea

theorem correct (x : Input) : Valid x (update x) := by
  refine ⟨rfl, fun i hi => ?_⟩
  rw [update_entry x hi]
  refine ⟨index_le _ _ _, ?_⟩
  intro a f ea ef hS ha hf hea hef
  exact apply_error x.1 (multiplier x i) hS (rowAt x i) ha hf hea hef

/-- Each grid update is one scalar action with indexed reads. -/
def plan : Algorithm update :=
  (Algorithm.tabulateAction (fun x : Input => x.2.1.length) entry).congr (fun _ => rfl)

@[simp] theorem plan_cost (x : Input) : plan.cost x = 3 * x.2.1.length + 5 := by
  change (x.2.1.length + 1) + (2 * x.2.1.length + 3) + 1 = _
  omega

theorem solves : plan.kernel.Solves Valid (fun x => 3 * x.2.1.length + 5) := by
  simpa only [← plan_cost] using plan.solves correct

build_word compiled from solves

end Engine.FixedGridTrim.Apply
