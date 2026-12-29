import CompilerLab.Work

/-! Stuttering simulation for deterministic, ranked job loops. -/

namespace Engine

open CompilerLab

variable {S A : Type}

/-- An active implementation step preserves the projected state or takes one model step.
Each loop has its own rank. The invariant only needs to hold on implementation states. -/
structure LoopSimulation
    (active : S → Bool) (step : S → Job S) (rank : S → ℕ)
    (modelActive : A → Bool) (modelStep : A → Job A) (modelRank : A → ℕ)
    (project : S → A) (invariant : S → Prop) : Prop where
  active_eq : ∀ s, invariant s → modelActive (project s) = active s
  progress : ∀ s, invariant s → active s = true →
    invariant (step s).result ∧ rank (step s).result < rank s ∧
      (project (step s).result = project s ∨
        project (step s).result = (modelStep (project s)).result)
  model_decreases : ∀ s, invariant s → active s = true →
    modelRank (modelStep (project s)).result < modelRank (project s)

namespace LoopSimulation

variable {active : S → Bool} {step : S → Job S} {rank : S → ℕ}
  {modelActive : A → Bool} {modelStep : A → Job A} {modelRank : A → ℕ}
  {project : S → A} {invariant : S → Prop}

private theorem loop_inactive {T : Type} {test : T → Bool} {next : T → Job T}
    (fuel : ℕ) {s : T} (h : test s = false) : (Job.loop test next fuel s).result = s := by
  cases fuel <;> simp [Job.loop, h]

/-- Sufficient fuel on both sides gives equality of the full projected result. -/
theorem result
    (sim : LoopSimulation active step rank modelActive modelStep modelRank project invariant)
    (fuel modelFuel : ℕ) (s : S) (hs : invariant s)
    (hf : rank s ≤ fuel) (hm : modelRank (project s) ≤ modelFuel) :
    project (Job.loop active step fuel s).result =
      (Job.loop modelActive modelStep modelFuel (project s)).result := by
  induction fuel generalizing s modelFuel with
  | zero =>
    have inactive : active s = false := by
      cases ha : active s
      · rfl
      · have := (sim.progress s hs ha).2.1
        omega
    rw [loop_inactive 0 inactive, loop_inactive modelFuel ((sim.active_eq s hs).trans inactive)]
  | succ fuel ih =>
    cases ha : active s with
    | false =>
      rw [loop_inactive (fuel + 1) ha, loop_inactive modelFuel ((sim.active_eq s hs).trans ha)]
    | true =>
      obtain ⟨hp, hr, hstep⟩ := sim.progress s hs ha
      have hnext : rank (step s).result ≤ fuel := by omega
      simp only [Job.loop, ha, if_true, Job.thenDo]
      rcases hstep with hsame | hadvance
      · rw [ih modelFuel _ hp hnext (by simpa only [hsame] using hm), hsame]
      · have hdrop := sim.model_decreases s hs ha
        cases modelFuel with
        | zero => omega
        | succ modelFuel =>
          have hm' : modelRank (project (step s).result) ≤ modelFuel := by
            rw [hadvance]
            omega
          rw [ih modelFuel _ hp hnext hm', hadvance]
          simp [Job.loop, (sim.active_eq s hs).trans ha, Job.thenDo]

/-- Transfer a model postcondition while charging the implementation's own work. -/
theorem meets
    (sim : LoopSimulation active step rank modelActive modelStep modelRank project invariant)
    (credit : S → ℕ)
    (charge : ∀ s, invariant s → active s = true →
      1 + (step s).work + credit (step s).result ≤ credit s)
    (fuel modelFuel : ℕ) (s : S) (hs : invariant s)
    (hf : rank s ≤ fuel) (hm : modelRank (project s) ≤ modelFuel)
    {post : A → Prop} (hout : post (Job.loop modelActive modelStep modelFuel (project s)).result) :
    (Job.loop active step fuel s).Meets (fun t => post (project t)) (credit s + 1) := by
  refine ⟨?_, ?_⟩
  · change post (project (Job.loop active step fuel s).result)
    rw [sim.result fuel modelFuel s hs hf hm]
    exact hout
  · exact (Job.loop_spec active step invariant rank credit
      (fun t ht ha => ⟨(sim.progress t ht ha).1, (sim.progress t ht ha).2.1, charge t ht ha⟩)
      fuel s hs hf).2
end LoopSimulation
end Engine
