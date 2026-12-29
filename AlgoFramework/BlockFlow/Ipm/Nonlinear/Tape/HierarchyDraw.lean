import BlockFlow.Ipm.Nonlinear.Tape.Draw
import BlockFlow.Approx.Level.Choices
import BlockFlow.Gen.SignTape

/-! # Binary draws for the reference hierarchy

The reference hierarchy uses deterministic fair-pair choices
on valid prefixes and explicit independent sign tapes for CMG.
Replaying the same choices on freshly requested signs preserves
the precise reference split law, including its total extension
off the valid-prefix event.
-/
namespace BlockFlow.Ipm.Nonlinear.Tape

open Engine BlockFlow.Gen BinaryReplay BlockFlow.Approx BlockFlow.Approx.Level
open Engine.Stochastic Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

noncomputable def gameM (C : CMGContext G c) (policy : CMGRoundPolicy C) :
    Method Ret (Finset (Fin n)) :=
  (fun xs => ((cmgProcess C policy).run xs (CMGState.initial C)).removed) <$>
    signTape bitDraw n C.T

theorem gameM_law (C : CMGContext G c) (policy : CMGRoundPolicy C) :
    (gameM C policy).interpret (fun _ => PMF.uniformOfFintype (Fin 2)) =
      cmgResultLaw C policy := by
  rw [gameM,Method.interpret_pmf_map, signTape_law]
  · rfl
  · exact Method.interpret_ask (R := Ret) () _

theorem gameM_within (C : CMGContext G c) (policy : CMGRoundPolicy C) :
    (gameM C policy).Within (fun _ => 1) (n * C.T) := by
  have h : bitDraw.Within (fun _ => 1) 1 := Method.within_ask (R := Ret) () _
  exact (signTape_within bitDraw h n C.T).map _

variable (p : Params G c) (s : Prefix n)

noncomputable def playM (A : Finset (Fin n)) : Method Ret (Finset (Fin n)) := by
  classical
  exact if hs : Prefix.Valid G c p.α p.β s then
    let r := p.atPrefix s
    let o := hierarchyChoices p s hs
    if h : Diamond G c r.top A (2 * r.depth * r.K) then
      gameM (r.game A) (.ofFairOracle _ (o.rounds A h))
    else pure ∅
  else pure ∅

noncomputable def repairValue (A R : Finset (Fin n)) : Finset (Fin (n+3)) := by
  classical
  exact if hs : Prefix.Valid G c p.α p.β s then (hierarchyChoices p s hs).cut A R else ∅

theorem playM_law (A : Finset (Fin n)) :
    (playM p s A).interpret (fun _ => PMF.uniformOfFintype (Fin 2)) =
      (chainService p (hierarchyChoices p) s).play A := by
  unfold playM chainService
  split
  · simp only [fairService]
    split
    · exact gameM_law _ _
    · rfl
  · rfl

theorem repairValue_law (A R : Finset (Fin n)) :
    PMF.pure (repairValue p s A R) = (chainService p (hierarchyChoices p) s).repair A R := by
  unfold repairValue chainService
  split <;> rfl

theorem playM_within (A : Finset (Fin n)) :
    (playM p s A).Within (fun _ => 1) (n * p.T) := by
  unfold playM
  split
  · dsimp only
    split
    · exact gameM_within _ _
    · exact Method.within_pure _ _
  · exact Method.within_pure _ _

noncomputable def splitM (A : Finset (Fin n)) : Method Ret (Split n) := by
  classical
  exact do
    let R ← playM p s A
    if (p.atPrefix s).game A |>.balanced R then pure ⟨R,true⟩
    else pure ⟨R ∪ trimB A (repairValue p s A R),false⟩

theorem splitM_law (A : Finset (Fin n)) :
    (splitM p s A).interpret (fun _ => PMF.uniformOfFintype (Fin 2)) =
      splitLaw (p.atPrefix s) (chainService p (hierarchyChoices p) s) A := by
  unfold splitM splitLaw
  rw [Method.interpret_bind,playM_law]
  congr 1
  funext R
  split
  · rfl
  · rw [← repairValue_law, PMF.pure_map]
    rfl

theorem splitM_within (A : Finset (Fin n)) :
    (splitM p s A).Within (fun _ => 1) (n * p.T) := by
  unfold splitM
  exact ((playM_within p s A).bind (m := 0) fun R => by
    split <;> exact Method.within_pure _ _).mono (by omega)

end BlockFlow.Ipm.Nonlinear.Tape
