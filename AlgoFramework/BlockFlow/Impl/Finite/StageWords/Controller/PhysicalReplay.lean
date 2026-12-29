import BlockFlow.Impl.Finite.StageWords.Controller.Loop
import BlockFlow.Impl.Finite.OuterPhysicalCursor
import BlockFlow.Impl.Finite.OuterPhysicalProvider

/-! Replay on reachable physical cursors, including failed
numerical calls. The source width guard supplies preservation
of every continuing state. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller
open Engine Engine.Library BlockFlow.Gen BinaryReplay BlockFlow.MaxFlow.Input
open BlockFlow.Ipm.Driver BlockFlow.Gen.BinaryRounding

variable (P : BlockFlow.MaxFlow.Input)

/-- The numerical replay is required only on a physically reached
cursor, at the common setup and threshold. This is enough for
all ranked stage transitions, including failure. -/
def RefineCall.RealizesPhysical (call : RefineCall) (F : ℕ) (b : P.Setup) (S a g : ℕ) : Prop :=
  ∀ (c : P.FiniteCursor), P.PhysicalCursor a b.ell g c → ∀ q xs i,
    call (sourceState P b S {c with point:=q} xs i)=sourceRefined P b S c q xs
      (run xs ((fun z : FiniteMeter _ => z.value) <$>
        ((P.physicalProvider a g F b S c q).link drawRandom)) i)

@[local simp] private theorem run_link_pure {A : Type} (v : A) (xs : List ℕ) (i : ℕ) :
    run xs ((pure v : Method FiniteRandomRet A).link drawRandom) i = (v,i) := rfl

-- Sketch: Use the physical boundary equality or the checked
-- trim equality. Apply the reached-cursor contract after trim.
theorem step_physicalSource (F : ℕ) (orig : Euler.Input P.n P.m) (ho : storedGraph orig=P.G)
    (b : P.Setup) (hb : BlockFlow.MaxFlow.Input.Setup.Rep P F b) (S : ℕ)
    (call : RefineCall) (a g : ℕ)
    (hcall : call.RealizesPhysical P F b S a g) (c : P.FiniteCursor)
    (hc : P.PhysicalCursor a b.ell g c) (xs : List ℕ) (i : ℕ) :
    Matches P b S xs (step call (sourceState P b S c xs i))
      (run xs ((fun z : FiniteMeter _ => z.value) <$>
        ((P.finiteStep orig b S (P.physicalProvider a g F b S) c).link BlockFlow.MaxFlow.Input.drawRandom)) i) := by
  cases hl : c.left with
  | zero =>
    have h : (sourceState P b S c xs i).1.2.1.2.2=0 := hl
    rw [step,if_pos h]
    simp only [BlockFlow.MaxFlow.Input.finiteStep,hl,Method.link,run_map,run,FiniteMeter.map]
    unfold boundaryReply
    have hb' := Boundary.source_output P F orig ho b hb S c
    change Matches P b S xs
      (let z := Boundary.output (Boundary.sourceInput P b S c); (((z.1,z.2.2.1),xs,i),z.2.1,z.2.2.2))
      ((P.finiteBoundaryPlan orig b S c).value,i)
    rw [hb']
    rcases he : (P.finiteBoundaryPlan orig b S c).value with c' | (a | (f | q))
    all_goals simp [Matches,Boundary.encodeMove,sourceState,Boundary.sourceInput]
  | succ r =>
    have h : (sourceState P b S c xs i).1.2.1.2.2≠0 := by
      change c.left≠0
      omega
    rw [step,if_neg h,activeOutput,trim_source P,Trim.source_output]
    cases ht : (singletonTrimPlan c.point S (75*b.ell+3)).value with
    | none =>
      simp [Trim.encodeReply,BlockFlow.MaxFlow.Input.finiteStep,hl,ht,Method.link,run_map,run,
        Matches,withPoint,sourceState]
    | some q =>
      rw [show withPoint (sourceState P b S c xs i) (Trim.encodeReply c.point (some q)).2 =
        sourceState P b S {c with point:=q} xs i by rfl]
      simp only [Trim.encodeReply,if_pos rfl]
      rw [hcall c hc q xs i]
      simp only [BlockFlow.MaxFlow.Input.finiteStep,hl,ht,Method.link_bind,run_map,run_bind,Method.link,run]
      generalize hr : run xs ((P.physicalProvider a g F b S c q).link BlockFlow.MaxFlow.Input.drawRandom) i = z
      rcases z with ⟨z,j⟩
      cases hz : z.value with
      | none =>
        simp [hz,sourceRefined,afterRefine,Matches,sourceState,FiniteMeter.prepend,FiniteMeter.map]
      | some p =>
        simp [hz,sourceRefined,afterRefine,Matches,sourceState,withLeft,hl,
          FiniteMeter.prepend,FiniteMeter.map,BlockFlow.MaxFlow.Input.FiniteCursor.advance,
          Boundary.sourceInput,encodeCursor]


-- Sketch: Induct on public fuel, using the all-path physical
-- cursor invariant at every continuing source reply.
theorem runStages_physicalSource (F : ℕ) (orig : Euler.Input P.n P.m) (ho : storedGraph orig=P.G)
    (b : P.Setup) (hb : Setup.Rep P F b) (S : ℕ)
    (call : RefineCall) (a g : ℕ)
    (hcall : call.RealizesPhysical P F b S a g) (k : ℕ) (c : P.FiniteCursor)
    (hc : P.PhysicalCursor a b.ell g c) (xs : List ℕ) (i : ℕ) :
    decision (runStages call k (sourceState P b S c xs i)) =
      answerWords P (run xs ((fun z : FiniteMeter _ => z.value) <$>
        ((meterLoop (P.finiteStep orig b S (P.physicalProvider a g F b S)) none k c).link drawRandom)) i) := by
  induction k generalizing c i with
  | zero => rfl
  | succ k ih =>
    have h := step_physicalSource P F orig ho b hb S call a g hcall c hc xs i
    rw [run_map] at h
    simp only [runStages,meterLoop,Method.link_bind,run_map,run_bind]
    generalize hr : run xs ((P.finiteStep orig b S (P.physicalProvider a g F b S) c).link drawRandom) i = z at h ⊢
    rcases z with ⟨z,j⟩
    rcases h with ⟨hoff,hmove⟩
    let y := step call (sourceState P b S c xs i)
    change y.1.2=(xs,j) at hoff
    cases hm : z.value with
    | inl d =>
      change (match z.value with
        | .inl c => y.1=sourceState P b S c xs j ∧ y.2.1=0
        | .inr none => y.2.1=1
        | .inr (some none) => y.2.1=2
        | .inr (some (some f)) => y.2.1=3 ∧ y.2.2=List.ofFn (fun e : Fin P.m => f[e.val])) at hmove
      rw [hm] at hmove
      obtain ⟨hd,hcode⟩ := hmove
      change decision (if y.2.1=0 then runStages call k y.1 else y)=_
      have hnext := P.physicalCursor_step orig b S a g F (P.checkedProvider a g) c hc
      have hphysical := BinaryReplay.sound (hnext.link drawRandom) ((xs.drop i).map digit)
      rw [←run_value,show (P.widthProvider a g (P.checkedProvider a g))=P.physicalProvider a g from rfl,hr] at hphysical
      have hdphysical : P.PhysicalCursor a b.ell g d := by simpa [hm,continues] using hphysical
      rw [hcode,if_pos rfl,hd,ih d hdphysical j]
      simp only [hm,Method.link_bind,run_bind,run_link_pure,FiniteMeter.prepend,run_map]
    | inr r =>
      cases r with
      | none =>
        have hc : y.2.1=1 := by simpa [Matches,hm,y] using hmove
        change decision (if y.2.1=0 then runStages call k y.1 else y)=_
        rw [hc,if_neg (by decide : ¬(1:ℕ)=0)]
        simp [decision,hc,hoff,hm,answerWords]
      | some a =>
        cases a with
        | none =>
          have hc : y.2.1=2 := by simpa [Matches,hm,y] using hmove
          change decision (if y.2.1=0 then runStages call k y.1 else y)=_
          rw [hc,if_neg (by decide : ¬(2:ℕ)=0)]
          simp [decision,hc,hoff,hm,answerWords]
        | some f =>
          have hc : y.2.1=3 ∧ y.2.2=List.ofFn (fun e : Fin P.m => f[e.val]) := by
            simpa [Matches,hm,y] using hmove
          change decision (if y.2.1=0 then runStages call k y.1 else y)=_
          rw [hc.1,if_neg (by decide : ¬(3:ℕ)=0)]
          simp [decision,hc.1,hc.2,hoff,hm,answerWords]


end BlockFlow.Impl.Finite.Outer.StageWords.Controller
