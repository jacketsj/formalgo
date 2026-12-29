import BlockFlow.Word.BlockStep.Region.Vectors.Ratio

/-! Price bounds of the indexed fill and fold passes. -/

namespace BlockFlow.Word.BlockStep.Region.Vectors

open Engine

/-- A fold over an index range whose body is one action. -/
def foldPlan {X S : Type} (len : X → ℕ) (step : X → S → ℕ → S) :
    Algorithm (fun x : X × S => (x.1, (List.range (len x.1)).foldl (step x.1) x.2)) :=
  Algorithm.rangeCalls len step
    (Algorithm.act (fun z : X × S × ℕ => step z.1 z.2.1 z.2.2))

theorem foldPlan_cost {X S : Type} (len : X → ℕ) (step : X → S → ℕ → S) (x : X × S) :
    (foldPlan len step).cost x ≤ 4 * len x.1 + 3 := by
  have h := Algorithm.rangeCalls_cost_le len step
    (Algorithm.act (fun z : X × S × ℕ => step z.1 z.2.1 z.2.2))
    (fun _ _ => 1) (fun _ => by rfl) x
  simp only [List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul,
    Nat.cast_id] at h
  unfold foldPlan
  omega

theorem fill_cost {X V : Type} [Inhabited V] (len : X → ℕ) (value : X → ℕ → V) (x : X) :
    (Algorithm.fillRows len value).cost x ≤ 3 * len x + 4 := by
  change len x + 1 + (2 * len x + 3) ≤ _
  omega

end BlockFlow.Word.BlockStep.Region.Vectors
