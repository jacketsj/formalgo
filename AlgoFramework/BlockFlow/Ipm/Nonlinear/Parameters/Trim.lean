import BlockFlow.Ipm.Nonlinear.Trim
import BlockFlow.Impl.Runtime.LimitedWork
import BlockFlow.Impl.Stage.Schedule
import Engine.MethodPostprocess

/-! # Opaque scalar trim on a prepared grouped context

The existing measured multiplier and adjustment methods consume
static group membership arrays and the mutable numerical frame.
Here the independent trim also inflates the represented Γ budget
by five, as required by the nonlinear state transition.
-/
namespace BlockFlow.Ipm.Nonlinear.Parameters
open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop
open BlockFlow.Impl BlockFlow.Impl.Runtime BlockFlow.Impl.Stage

variable {V : Type} [Inhabited V] {n m J : Nat}

/-- Set the unused weight field to the common scale, matching the
nonlinear trim frame. Membership and numerical arrays stay shared. -/
def trimContextAt (b : Context V n m J J) (f : Frame V n m J) : Context V n m J J :=
  ⟨{b.base with w := fun _=>f.params.tau},b.index⟩

def multipliersM (b : Context V n m J J) (f : Frame V n m J) (depth : Nat) :
    Method (OpRet V) (Charged (Fin J→V)) :=
  trimLamWork (trimInput (trimContextAt b f) f) depth

theorem multipliersM_erase (b : Context V n m J J) (f : Frame V n m J) (depth : Nat) :
    Charged.value <$> multipliersM b f depth =
      trimLamM (trimInput (trimContextAt b f) f) depth :=
  trimLamWork_erase _ _

/-- Ordinary scalar transition, retained for the semantic equality. -/
def trimStatePlainM (b : Context V n m J J) (f : Frame V n m J) (gamma : V) (depth : Nat) :
    Method (OpRet V) (Frame V n m J × V) := do
  let lam ← trimLamM (trimInput (trimContextAt b f) f) depth
  let g ← adjust b f lam
  let five : V ← Method.ask (R:=OpRet V) (.const 5)
  let u : V ← Method.ask (R:=OpRet V) (.mul five gamma)
  pure (g,u)

/-- Actual measured trim including the nonlinear accuracy budget. -/
def trimStateM (b : Context V n m J J) (f : Frame V n m J) (gamma : V) (depth : Nat) :
    Method (OpRet V) (Charged (Frame V n m J × V)) :=
  Method.bindWork (multipliersM b f depth) fun lam=>
  Method.bindWork (adjustWork b f lam) fun g=>
  Method.bindWork (Method.localWork 1 (Method.ask (R:=OpRet V) (.const 5))) fun five=>
  Method.bindWork (Method.localWork 1 (Method.ask (R:=OpRet V) (.mul five gamma))) fun u=>
    pure (Charged.pay 1 (g,u))

-- Sketch: Project each recorded charge. The resulting methods
-- are exactly the original multiplier and flow adjustment methods.
theorem trimStateM_erase (b : Context V n m J J) (f : Frame V n m J) (gamma : V) (depth : Nat) :
    Charged.value <$> trimStateM b f gamma depth=trimStatePlainM b f gamma depth := by
  simp only [trimStateM,trimStatePlainM,Method.bindWork_erase,multipliersM_erase,
    adjustWork_erase,Method.localWork_erase]
  rfl

variable {I : BlockInstance}

/-- Static source context, built once independently of the state. -/
def trimSourceContext (I : BlockInstance) (w : Fin I.J→ℝ) : Context ℝ I.n I.m I.J I.J :=
  ⟨Layout.base (groupView I) w,
    Layout.build I.G.tail I.G.head I.group id Function.surjective_id⟩

theorem trimSourceContext_sparse (I : BlockInstance) (w : Fin I.J→ℝ) :
    (trimSourceContext I w).Sparse :=
  context_sparse (Layout.base (groupView I) w) Function.surjective_id

-- Sketch: Both representations share the static grouping,
-- all numerical frame projections, and the dynamic tau weight.
theorem trimInput_eq (s : IpmState I) (w : Fin I.J→ℝ) :
    trimInput (trimContextAt (trimSourceContext I w) (view s)) (view s)=trimFrame s := rfl

-- Sketch: Use exact evaluation of the value erasure. This argument
-- needs no invariant, since the source multiplier itself is defined
-- as the exact evaluation of the original method.
theorem multipliersM_eval (s : IpmState I) (R : ℝ) (w : Fin I.J→ℝ) :
    (evalExact (multipliersM (trimSourceContext I w) (view s) (75*scaleBits R))).value=
      multipliers R s := by
  have he := congrArg evalExact (multipliersM_erase (trimSourceContext I w) (view s) (75*scaleBits R))
  simpa only [← bind_pure_comp,evalExact_bind,evalExact_pure,trimInput_eq,multipliers] using he

-- Sketch: One indexed gather evaluates the shifted flow formula;
-- the slack, load, prices and stage unchanged are stored projections.
theorem adjust_eval (s : IpmState I) (w lam : Fin I.J→ℝ) :
    evalExact (adjust (trimSourceContext I w) (view s) lam)=view (trimState s lam) := by
  unfold adjust
  simp only [evalExact_bind,evalExact_ask,evalOp,Rat.cast_one,evalExact_pure,eval_gather]
  have he (e : Fin I.m) :
      evalExact (shrink (trimSourceContext I w) (view s) (1:ℝ) lam e)=
        I.flowOf (trimState s lam).X e := rfl
  simp only [he]
  rfl

-- Sketch: Observe the plain transition after projecting the
-- recorded structural charge. The final two scalar operations
-- evaluate the exact fivefold budget inflation.
theorem trimStateM_eval (s : IpmState I) (R : ℝ) (w : Fin I.J→ℝ) :
    (evalExact (trimStateM (trimSourceContext I w) (view s) s.Γ (75*scaleBits R))).value=
      (view (trimState s (multipliers R s)),(trimState s (multipliers R s)).Γ) := by
  have he := congrArg evalExact (trimStateM_erase (trimSourceContext I w) (view s) s.Γ (75*scaleBits R))
  simp only [← bind_pure_comp,evalExact_bind,evalExact_pure] at he
  rw [he]
  unfold trimStatePlainM
  rw [evalExact_bind,trimInput_eq]
  change evalExact (do
    let g ← adjust (trimSourceContext I w) (view s) (multipliers R s)
    let five : ℝ ← Method.ask (R:=OpRet ℝ) (.const 5)
    let u : ℝ ← Method.ask (R:=OpRet ℝ) (.mul five s.Γ)
    pure (g,u))=_
  simp only [evalExact_bind,adjust_eval,evalExact_ask,evalOp,Rat.cast_ofNat,evalExact_pure,trimState]

end BlockFlow.Ipm.Nonlinear.Parameters
