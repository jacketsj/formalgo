import BlockFlow.Ipm.Nonlinear.Raw.Run

/-! # Certified solve with no cut-quality test

Any successful reference trajectory is covered by the direct sampler.
A last check rules out erroneous answers even on the other trajectories.
-/
namespace BlockFlow.Ipm.Nonlinear.Raw

open Driver Loop Gen.Curvature Engine

variable {I : BlockInstance} (d : Problem I) (a : ℕ)

def output : Option (State I) → Option (ExitResult I)
  | some (.finished out) => some out
  | _ => none

noncomputable def check : Option (ExitResult I) → Option (ExitResult I) := by
  classical
  exact fun o => match o with
  | none => none
  | some out =>
    if I.StrictlyFeasible out.flow then
      if Concrete.exitTest I out d.ε d.δ then some out else none
    else none

noncomputable def solve : PMF (Option (ExitResult I)) :=
  (run d a (actionLimit d.schedule) (Work.initial d).val).map (check d ∘ output)

theorem check_ok {out : ExitResult I} (hc : I.Certified d.ε d.δ out.flow out.price) :
    check d (some out) = some out := by
  have h := (Concrete.exitTest_passes I out d.ε d.δ).mpr hc.2
  simp [check, hc.1, h]

-- Sketch: Every successful output of the reference driver passes
-- the final check. Its distribution is therefore unchanged.
theorem checked_eq : (Block.Capped.law d a).map (check d) = Block.Capped.law d a := by
  classical
  let p := Block.Capped.law d a
  calc
    _ = p.map id := by
      ext x
      rw [PMF.map_apply, PMF.map_apply]
      apply tsum_congr
      intro o
      by_cases h : o ∈ p.support
      · have he : check d o = o := by
          cases o with
          | none => rfl
          | some out => exact check_ok d (Block.Capped.certified d a h)
        simp only [he, id_eq, p]
      · have hz := (p.apply_eq_zero_iff o).mpr h
        unfold p at hz ⊢
        simp [hz]
    _ = _ := PMF.map_id _

-- Sketch: Compare the probability of rejection with the same
-- continuation on the reference states and on their projections.
theorem failure_le : solve d a none ≤ Block.Capped.law d a none := by
  let n := actionLimit d.schedule
  have he : Block.Capped.law d a =
      (runActions d.bounds d.facts (Work.actions d a) n (Work.initial d)).map outputState := by
    change (runActions d.bounds d.facts (Work.actions d a)
      (rank d.schedule (Work.initial d).val) (Work.initial d)).map outputState = _
    rw [show rank d.schedule (Work.initial d).val = n from d.schedule.rank_initial]
  rw [← checked_eq d a, he, PMF.map_comp]
  apply covers_run d a n (Work.initial d)
    (fun s => PMF.pure (check d (outputState s)))
    (fun s => PMF.pure (check d (output s)))
  · exact PMF.pure_apply_self _
  · rintro ⟨s, hs⟩
    cases s <;> exact le_rfl

theorem failure : solve d a none ≤ ENNReal.ofReal (1 / d.R ^ a) :=
  (failure_le d a).trans (Block.Capped.failure d a)

theorem certified {out : ExitResult I} (ho : some out ∈ (solve d a).support) :
    I.Certified d.ε d.δ out.flow out.price := by
  unfold solve at ho
  rw [PMF.support_map] at ho
  obtain ⟨s, _, he⟩ := ho
  change check d (output s) = some out at he
  cases e : output s with
  | none => rw [e] at he; contradiction
  | some t =>
    rw [e] at he
    simp only [check] at he
    split at he
    · split at he
      · cases Option.some.inj he
        exact ⟨‹_›, (Concrete.exitTest_passes I out d.ε d.δ).mp ‹_›⟩
      · contradiction
    · contradiction

end BlockFlow.Ipm.Nonlinear.Raw
