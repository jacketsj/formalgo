import BlockFlow.Impl.Finite.StageWords.Controller.Step

/-! Ranked outer numerical controller, on a single retained raw
tape. The public action budget is a fuel counter. A terminal
numerical or integer decision stops the loop immediately. -/

namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller
open Engine Engine.Library BlockFlow.Gen.BinaryReplay BlockFlow.MaxFlow.Input
open BlockFlow.Gen.BinaryRounding

def runStages (call : RefineCall) : ℕ → State → Reply
  | 0,x => (x,1,[])
  | k+1,x =>
    let z := step call x
    if z.2.1=0 then runStages call k z.1 else z

/-- A stopped reply exposes only the terminal decision, the
witness on acceptance, and the new tape index. -/
abbrev Decision := ℕ × List ℕ × ℕ

def decision (z : Reply) : Decision :=
  (z.2.1,if z.2.1=3 then z.2.2 else [],z.1.2.2)

variable (P : BlockFlow.MaxFlow.Input)

def answerWords : Option P.Answer × ℕ → Decision
  | (none,j) => (1,[],j)
  | (some none,j) => (2,[],j)
  | (some (some f),j) => (3,List.ofFn (fun e : Fin P.m => f[e.val]),j)

@[local simp] private theorem run_link_pure {A : Type} (v : A) (xs : List ℕ) (i : ℕ) :
    run xs ((pure v : Method FiniteRandomRet A).link drawRandom) i = (v,i) := rfl

/-- The complete bounded stage loop realizes the original finite
controller, including failures and the actual tape consumption
at subsequent calls. -/
-- Sketch: Induct on the public fuel. The source step's
-- projected reply agrees with the raw action. A continuing
-- reply supplies exactly the next represented state and tape
-- offset; otherwise the two terminal tags and witness agree.
theorem runStages_source (F : ℕ) (orig : Euler.Input P.n P.m) (ho : storedGraph orig=P.G)
    (b : P.Setup) (hb : Setup.Rep P F b) (S : ℕ)
    (call : RefineCall) (provider : P.FiniteProvider FiniteRandomRet)
    (hcall : call.Realizes P provider) (k : ℕ) (c : P.FiniteCursor) (xs : List ℕ) (i : ℕ) :
    decision (runStages call k (sourceState P b S c xs i)) =
      answerWords P (run xs ((fun z : FiniteMeter _ => z.value) <$>
        ((meterLoop (P.finiteStep orig b S (provider F b S)) none k c).link drawRandom)) i) := by
  induction k generalizing c i with
  | zero => rfl
  | succ k ih =>
    have h := step_source P F orig ho b hb S call provider hcall c xs i
    rw [run_map] at h
    simp only [runStages,meterLoop,Method.link_bind,run_map,run_bind]
    generalize hr : run xs ((P.finiteStep orig b S (provider F b S) c).link drawRandom) i = z at h ⊢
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
      rw [hcode,if_pos rfl,hd,ih]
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
