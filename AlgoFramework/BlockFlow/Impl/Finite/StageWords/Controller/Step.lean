import BlockFlow.Impl.Finite.StageWords.BoundaryCorrect
import BlockFlow.Impl.Finite.StageWords.Controller.TrimCorrect
import BlockFlow.Impl.Finite.OuterDigits
import BlockFlow.Gen.BinaryReplayCursor

/-! Indexed outer controller action. A numerical call receives
the actual already trimmed raw point, its current phase/countdown
and shared static environment, and the original supplied tape
with a read offset. It preserves the environment and returns a
new cursor together with the next offset. The deterministic
boundary branch is the exact complete physical integer exit. -/

namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller
open Engine Engine.Library BlockFlow.Gen BinaryReplay BlockFlow.MaxFlow.Input
open BlockFlow.Ipm.Driver BlockFlow.Gen.BinaryRounding

/-- The tape is one retained array. The last natural word counts
the reads actually made, including any default-padded digit. -/
abbrev State := Boundary.Input × List ℕ × ℕ
abbrev Reply := State × ℕ × List ℕ
abbrev Refined := State × ℕ
abbrev RefineCall := State → Refined

def withPoint (x : State) (p : PointWords) : State :=
  ((x.1.1,(x.1.2.1,p,x.1.2.2.2)),x.2)

def withLeft (x : State) (left : ℕ) : State :=
  ((x.1.1,((x.1.2.1.1,x.1.2.1.2.1,left),x.1.2.2)),x.2)

def trimInput (x : State) : Trim.Input :=
  ((Boundary.m x.1,Boundary.S x.1,75*Boundary.ell x.1+3),x.1.2.2.1)

def boundaryReply (x : State) : Reply :=
  let z := Boundary.output x.1
  (((z.1,z.2.2.1),x.2),z.2.1,z.2.2.2)

def afterRefine (z : Refined) : Reply :=
  if z.2=1 then (withLeft z.1 (z.1.1.2.1.2.2-1),0,[])
  else (z.1,1,[])

def activeOutput (call : RefineCall) (x : State) : Reply :=
  let t := Trim.output (trimInput x)
  let z := withPoint x t.2
  if t.1=1 then afterRefine (call z) else (z,1,[])

def step (call : RefineCall) (x : State) : Reply :=
  if x.1.2.1.2.2=0 then boundaryReply x else activeOutput call x

@[local simp] private theorem run_link_pure {A : Type} (v : A) (xs : List ℕ) (i : ℕ) :
    run xs ((pure v : Method FiniteRandomRet A).link drawRandom) i = (v,i) := rfl

variable (P : BlockFlow.MaxFlow.Input)

def sourceState (b : P.Setup) (S : ℕ) (c : P.FiniteCursor) (xs : List ℕ) (i : ℕ) : State :=
  (Boundary.sourceInput P b S c,xs,i)

def sourceRefined (b : P.Setup) (S : ℕ) (c : P.FiniteCursor)
    (q : PointData P.n P.redEdges P.redEdges) (xs : List ℕ) :
    Option (PointData P.n P.redEdges P.redEdges) × ℕ → Refined
  | (none,j) => (sourceState P b S {c with point:=q} xs j,0)
  | (some p,j) => (sourceState P b S {c with point:=p} xs j,1)

/-- Contract of the flat numerical service. Its result preserves
the exact phase and static data, and reads exactly the digits
consumed by the represented finite numerical callback. -/
def RefineCall.Realizes (call : RefineCall) (provider : P.FiniteProvider FiniteRandomRet) : Prop :=
  ∀ F b S (c : P.FiniteCursor) q xs i, BlockFlow.MaxFlow.Input.Setup.Rep P F b →
    call (sourceState P b S {c with point:=q} xs i) =
      sourceRefined P b S c q xs
        (run xs ((fun z : FiniteMeter _ => z.value) <$> ((provider F b S c q).link BlockFlow.MaxFlow.Input.drawRandom)) i)

/-- Terminal actions need retain only the original tape and its
offset. The discarded cursor is immaterial on a stopped branch.
Continuations must supply the entire encoded source cursor. -/
def Matches (b : P.Setup) (S : ℕ) (xs : List ℕ) (z : Reply) (v : P.FiniteMove × ℕ) : Prop :=
  z.1.2=(xs,v.2) ∧
  match v.1 with
  | .inl c => z.1=sourceState P b S c xs v.2 ∧ z.2.1=0
  | .inr none => z.2.1=1
  | .inr (some none) => z.2.1=2
  | .inr (some (some f)) => z.2.1=3 ∧ z.2.2=List.ofFn (fun e : Fin P.m => f[e.val])

-- Sketch: The actual lower physical slice has the same point
-- data as the represented source. Neither retained stage
-- controls nor the tape offset are changed by deterministic trim.
theorem trim_source (b : P.Setup) (S : ℕ) (c : P.FiniteCursor) (xs : List ℕ) (i : ℕ) :
    trimInput (sourceState P b S c xs i)=Trim.sourceInput c.point S (75*b.ell+3) := rfl

/-- The raw action exactly simulates one finite source controller
step with its actual digit consumption. -/
-- Sketch: Use the physical boundary equality or the checked
-- trim equality. In the latter case thread the raw callback
-- result, decrementing precisely the live refinement counter.
theorem step_source (F : ℕ) (orig : Euler.Input P.n P.m) (ho : storedGraph orig=P.G)
    (b : P.Setup) (hb : BlockFlow.MaxFlow.Input.Setup.Rep P F b) (S : ℕ)
    (call : RefineCall) (provider : P.FiniteProvider FiniteRandomRet)
    (hcall : call.Realizes P provider) (c : P.FiniteCursor) (xs : List ℕ) (i : ℕ) :
    Matches P b S xs (step call (sourceState P b S c xs i))
      (run xs ((fun z : FiniteMeter _ => z.value) <$>
        ((P.finiteStep orig b S (provider F b S) c).link BlockFlow.MaxFlow.Input.drawRandom)) i) := by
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
      rw [hcall F b S c q xs i hb]
      simp only [BlockFlow.MaxFlow.Input.finiteStep,hl,ht,Method.link_bind,run_map,run_bind,Method.link,run]
      generalize hr : run xs ((provider F b S c q).link BlockFlow.MaxFlow.Input.drawRandom) i = z
      rcases z with ⟨z,j⟩
      cases hz : z.value with
      | none =>
        simp [hz,sourceRefined,afterRefine,Matches,sourceState,FiniteMeter.prepend,FiniteMeter.map]
      | some p =>
        simp [hz,sourceRefined,afterRefine,Matches,sourceState,withLeft,hl,
          FiniteMeter.prepend,FiniteMeter.map,BlockFlow.MaxFlow.Input.FiniteCursor.advance,
          Boundary.sourceInput,encodeCursor]

end BlockFlow.Impl.Finite.Outer.StageWords.Controller
