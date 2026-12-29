import Engine.FixedGridTrimLowerApply
import Engine.FixedGridTrimApplyWord

/-! Conservative per-edge flow updates on the common grid, with a
machine result predicate containing the one-sided real enclosure. -/

namespace Engine.FixedGridTrim.Apply
open GridBracket

def lowerEntry (x : Input) (i : Nat) : Nat := lowerIndex x.1 (multiplier x i) (rowAt x i)

def lowerUpdate (x : Input) : List Nat := (List.range x.2.1.length).map (lowerEntry x)

theorem lowerUpdate_length (x : Input) : (lowerUpdate x).length = x.2.1.length := by
  simp [lowerUpdate]

theorem lowerUpdate_entry (x : Input) {i : Nat} (hi : i < x.2.1.length) :
    (lowerUpdate x).getD i 0 = lowerEntry x i := by
  simp [lowerUpdate, List.getD_eq_getElem?_getD, List.getElem?_range hi]

def LowerValid (x : Input) (rs : List Nat) : Prop :=
  rs = lowerUpdate x ∧ ∀ i < x.2.1.length,
    rs.getD i 0 ≤ (rowAt x i).2 ∧
    ∀ a f : ℝ, 0 < x.1 → 0 < a → 0 ≤ f →
      |point x.1 (rowAt x i).1 - a| ≤ 1 / (x.1 : ℝ) →
      |point x.1 (rowAt x i).2 - f| ≤ 1 / (x.1 : ℝ) →
      point x.1 (rs.getD i 0) ≤ flow a f (point x.1 (multiplier x i)) ∧
      |point x.1 (rs.getD i 0) - flow a f (point x.1 (multiplier x i))| ≤
        1 / (x.1 : ℝ) + 2 / (x.1 : ℝ) + (f / a) * (2 / (x.1 : ℝ))

theorem lowerCorrect (x : Input) : LowerValid x (lowerUpdate x) := by
  refine ⟨rfl, fun i hi => ?_⟩
  rw [lowerUpdate_entry x hi]
  refine ⟨lowerIndex_le _ _ _, ?_⟩
  intro a f hS ha hf hea hef
  exact lowerIndex_good x.1 (multiplier x i) hS (rowAt x i) ha hf hea hef

def lowerPlan : Algorithm lowerUpdate :=
  (Algorithm.tabulateAction (fun x : Input => x.2.1.length) lowerEntry).congr (fun _ => rfl)

@[simp] theorem lowerPlan_cost (x : Input) : lowerPlan.cost x = 3 * x.2.1.length + 5 := by
  change (x.2.1.length + 1) + (2 * x.2.1.length + 3) + 1 = _
  omega

theorem lowerSolves : lowerPlan.kernel.Solves LowerValid (fun x => 3 * x.2.1.length + 5) := by
  simpa only [← lowerPlan_cost] using lowerPlan.solves lowerCorrect

build_word lowerCompiled from lowerSolves

end Engine.FixedGridTrim.Apply
