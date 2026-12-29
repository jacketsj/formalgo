import BlockFlow.Impl.CMGGame.LocalRunWords

/-! The local game retains the same prepared graph, public controls,
parent volume and external sign reservation throughout its countdown.
Only its removed mask, bounded history and status evolve. -/
namespace BlockFlow.Impl.CMGGame.LocalRunWords
open Engine
open BlockFlow.Impl.CMGPrep

-- Sketch: Every one-round update restores the fixed input arrays,
-- and every balance stop only changes terminal/fuel fields.
theorem step_shape (x : State) : (state (step x)).1=(state x).1 ∧ total (step x)=total x ∧ controls (step x)=controls x ∧
    tape (step x)=tape x ∧ base (step x)=base x ∧
    (n x=NaturalWeightsWords.n (LocalRoundWords.graph (state x)) → n (step x)=n x) := by
  unfold step afterMass
  split
  · exact ⟨rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩
  · exact ⟨rfl,rfl,rfl,rfl,rfl,fun h => h.symm⟩

-- Sketch: The retained-frame equalities compose along the actual
-- bounded countdown, including an early balance termination.
theorem run_shape (x : State) (k : Nat) :
    let y := Countdown.run flag step k x
    (state y).1=(state x).1 ∧ total y=total x ∧ controls y=controls x ∧ tape y=tape x ∧ base y=base x ∧
      (n x=NaturalWeightsWords.n (LocalRoundWords.graph (state x)) → n y=n x) := by
  induction k generalizing x with
  | zero => exact ⟨rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩
  | succ k ih =>
    rw [Countdown.run]
    split
    · obtain ⟨hg,ht,hc,ha,hb,hn⟩ := step_shape x
      obtain ⟨hg',ht',hc',ha',hb',hn'⟩ := ih (step x)
      refine ⟨hg'.trans hg,ht'.trans ht,hc'.trans hc,ha'.trans ha,hb'.trans hb,?_⟩
      intro h
      have h' : n (step x)=NaturalWeightsWords.n (LocalRoundWords.graph (state (step x))) := by rw [hn h]; exact h.trans (congrArg (fun z : LocalRoundWords.Static => NaturalWeightsWords.n z.1) hg).symm
      exact (hn' h').trans (hn h)
    · exact ⟨rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩
end BlockFlow.Impl.CMGGame.LocalRunWords
