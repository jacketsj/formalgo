import BlockFlow.Ipm.Nonlinear.Parameters.Dispatch.Price
import BlockFlow.Ipm.Nonlinear.Parameters.Dispatch.Correct
import BlockFlow.Ipm.Nonlinear.Parameters.PublicCounts
import BlockFlow.Ipm.Nonlinear.Execution.Validated.Handler

/-! # Numerical gate after packed structural validation

The structural validator returns a single Boolean for the joint
cut predicates. Reject it before scalar parameter work, otherwise
run the numerical dispatch with both structural bits true. The
quality factor is a natural public constant, the step scale is
evaluated by its scalar method, and the trimmed accuracy budget
is inflated through two scalar requests.
-/
namespace BlockFlow.Ipm.Nonlinear.Execution

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop
open BlockFlow.Ipm.Nonlinear.Raw BlockFlow.Ipm.Nonlinear.Parameters
open BlockFlow.Approx.Level
open scoped Classical

variable {V : Type}

/-- Compute the scalar public quality from its natural count
formula and run the guard after structural validation. All real
arithmetic uses requests, including the trimmed Γ. -/
def gateM (shape : Dispatch.Shape) (n ell a : Nat) (axis : Fin shape.blocks→Nat)
    (gamma curvature epsilon : V) (good : Bool) :
    Method (OpRet V) (Option (Dispatch.Output V)) := do
  if good then
    let five : V ← Method.ask (R:=OpRet V) (.const 5)
    let g : V ← Method.ask (R:=OpRet V) (.mul five gamma)
    let quality : V ← Method.ask (R:=OpRet V)
      (.const (qualityBound (2^(35*ell)) (gameExponent (a+1)):ℚ))
    let sc ← stepCapM n shape.m shape.width ell a curvature
    Dispatch.runM ⟨shape,axis,g,curvature,epsilon,quality,sc,true,true⟩
  else pure none

variable {I : BlockInstance} (d : Problem I) (a : Nat)

/-- Source observation of the actual gate, using the problem's
public shape and static axis counts. -/
noncomputable def gate {s : IpmState I} (h : Ready d s) (cs : Cuts I) (good : Bool) :
    Method (OpRet ℝ) (Option (Dispatch.Output ℝ)) :=
  gateM (Dispatch.publicShape d a cs.length) I.n (scaleBits d.R) a
    (Dispatch.sourceInput d a h cs true true).axis s.Γ d.L d.ε good

-- Sketch: A false structural bit causes immediate rejection.
theorem gate_false {s : IpmState I} (h : Ready d s) (cs : Cuts I) (good : Bool)
    (hg : good≠true) : evalExact (gate d a h cs good)=none := by
  unfold gate gateM
  simp [hg]

-- Sketch: Observe the exact requests for Γ, quality and the
-- step scale. They establish the corresponding source input
-- fields of the numerical dispatch.
theorem gate_true {s : IpmState I} (h : Ready d s) (cs : Cuts I) :
    evalExact (gate d a h cs true)=
      evalExact (Dispatch.runM (Dispatch.sourceInput d a h cs true true)) := by
  unfold gate gateM
  simp only [ite_true,evalExact_bind,evalExact_ask,evalOp,Rat.cast_ofNat,Rat.cast_natCast]
  have hsc := stepCapM_raw d a
  change evalExact (Dispatch.runM ⟨Dispatch.publicShape d a cs.length,
    (Dispatch.sourceInput d a h cs true true).axis,5*s.Γ,d.L,d.ε,
    ((qualityBound (2^(35*scaleBits d.R)) (gameExponent (a+1)):Nat):ℝ),
    evalExact (stepCapM I.n I.m (width I) (scaleBits d.R) a d.L),true,true⟩)=_
  rw [hsc]
  rfl

-- Sketch: Success refutes structural rejection. On the true
-- branch the joint structural validation gives both predicates,
-- so the arbitrary-ready-state dispatch soundness applies.
theorem gate_sound {s : IpmState I} (h : Ready d s) (cs : Cuts I) (good : Bool)
    (hg : good=true ↔ Validated.Structural d cs) (u : Dispatch.Output ℝ)
    (hu : evalExact (gate d a h cs good)=some u) :
    Tape.Funded d a h cs ∧ u.1.parameters=Raw.params d s (cutQuality d.R a) cs ∧
      u.1.mu=(saddle d a h cs).mu ∧ u.2.raw=config d a h cs := by
  by_cases hgood : good=true
  · have ht := hg.mp hgood
    rw [hgood,gate_true] at hu
    exact Dispatch.runM_source_fields d a h cs true true
      (iff_of_true rfl ht.1) (iff_of_true rfl ht.2) u hu
  · rw [gate_false d a h cs good hgood] at hu
    contradiction

-- Sketch: A false validation bit excludes Tape.Funded; a true
-- bit enables the exact scheduled dispatch evaluation.
theorem gate_eval {s : IpmState I} (h : Ready d s) (cs : Cuts I) (good : Bool)
    (hg : good=true ↔ Validated.Structural d cs)
    {p : Phase} {r : Nat} (hs : Reachable.GammaInv d.schedule (.active p r s)) :
    evalExact (gate d a h cs good)=
      if Tape.Funded d a h cs then some (Dispatch.sourceOutput d a s cs) else none := by
  by_cases hgood : good=true
  · have ht := hg.mp hgood
    rw [hgood,gate_true]
    exact Dispatch.runM_source_eval d a h cs hs true true
      (iff_of_true rfl ht.1) (iff_of_true rfl ht.2)
  · rw [gate_false d a h cs good hgood,if_neg]
    exact fun hf=>hgood (hg.mpr ⟨hf.1.sparse,hf.1.live⟩)

/-- The gate's additional scalar work is two requests for the
trimmed budget, one quality literal, and eight step-scale requests. -/
def gateFee (m K degree blockExponent ell : Nat) :=
  11+Dispatch.scaledFee m K degree blockExponent ell

-- Sketch: Pay the three setup requests and the verified eight
-- step-scale requests before the uniformly bounded dispatch.
-- The rejected structural branch has zero scalar work.
theorem gateM_within (shape : Dispatch.Shape) (n ell a : Nat) (axis : Fin shape.blocks→Nat)
    (gamma curvature epsilon : V) (good : Bool) (hCost : Nat) :
    (gateM shape n ell a axis gamma curvature epsilon good).Within (opFee hCost)
      (11+Dispatch.fee shape) := by
  unfold gateM
  split
  · refine ((Method.within_ask (R:=OpRet V) (.const 5) (opFee hCost)).bind
      (m:=1+(1+(8+Dispatch.fee shape))) ?_).mono (by simp only [opFee];omega)
    intro five
    refine (Method.within_ask (R:=OpRet V) (.mul five gamma) (opFee hCost)).bind ?_
    intro g
    refine (Method.within_ask (R:=OpRet V)
      (.const (qualityBound (2^(35*ell)) (gameExponent (a+1)):ℚ)) (opFee hCost)).bind ?_
    intro quality
    exact (stepCapM_within n shape.m shape.width ell a curvature hCost).bind fun sc=>
      Dispatch.runM_within ⟨shape,axis,g,curvature,epsilon,quality,sc,true,true⟩ hCost
  · exact Method.within_pure _ _

theorem gate_within {s : IpmState I} (h : Ready d s) (cs : Cuts I) (good : Bool) (hCost : Nat) :
    (gate d a h cs good).Within (opFee hCost)
      (gateFee I.m I.K (cutDegree a) (Tape.blockExponent I) (scaleBits d.R)) := by
  unfold gate gateFee
  exact (gateM_within _ _ _ _ _ _ _ _ _ hCost).mono
    (Nat.add_le_add_left (Dispatch.publicShape_fee d a cs.length) 11)

end BlockFlow.Ipm.Nonlinear.Execution
