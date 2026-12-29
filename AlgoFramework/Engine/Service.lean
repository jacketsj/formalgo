import Engine.Plan

/-! Separate the work of preparing an index from the work paid by each reader. -/
namespace Engine

structure Prepared {K V : Type} (R : K → V → Prop) (score : V → Nat) where
  build : Plan (K → Plan (Option V))
  correct : Optimum R (fun x y => score x ≤ score y) (fun k => (build.value k).value)

namespace Prepared
variable {K J V : Type} {R T : K → V → Prop} {score : V → Nat}

def answer (a : Prepared R score) : Answer R score :=
  ⟨fun k => (a.build.value k).value, a.correct⟩

def congr (a : Prepared R score) (h : ∀ k v, R k v ↔ T k v) : Prepared T score :=
  ⟨a.build,a.correct.congr h⟩

/-- Probe every member, then choose among successes. Count one comparison per
candidate after the first. The upper bound needs only the group size. -/
def group (a : Prepared R score) (members : J → List K) (comparePrice : Nat := 1) :
    Prepared (fun j v => ∃ k ∈ members j, R k v) score where
  build := a.build.map fun read j =>
    let xs := members j
    let hits := Plan.traverse read xs
    let vs := hits.value.filterMap id
    ⟨Selection.chooseMin score vs, hits.spent + (vs.length - 1) * comparePrice,
      hits.budget + (xs.length - 1) * comparePrice,
      Nat.add_le_add hits.bound (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right
        (by simp [vs,hits]; exact List.length_filterMap_le _ _) _))⟩
  correct := by
    have eq : ∀ j, ((Plan.traverse a.build.value (members j)).value.filterMap id) =
        (members j).filterMap a.answer.get := by
      intro j
      simp [List.filterMap_map, answer]
    intro j
    simpa only [Plan.map, eq, Optimum.group] using a.answer.correct.grouped members j

@[simp] theorem group_setup (a : Prepared R score) (members : J → List K) (p : Nat) :
    (a.group members p).build.budget = a.build.budget := rfl

@[simp] theorem group_read (a : Prepared R score) (members : J → List K) (p : Nat) (j : J) :
    ((a.group members p).build.value j).budget =
      ((members j).map (fun k => (a.build.value k).budget)).sum +
        ((members j).length - 1) * p := by
  simp only [group, Plan.map, Plan.traverse_budget]

theorem group_answer (a : Prepared R score) (members : J → List K) (p : Nat) :
    (a.group members p).answer.get = (a.answer.group members).get := by
  funext j
  simp [group, Answer.group, Optimum.group, answer, Plan.map, List.filterMap_map]

end Prepared

end Engine
