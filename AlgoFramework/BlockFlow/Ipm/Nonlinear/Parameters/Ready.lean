import BlockFlow.Ipm.Nonlinear.Parameters.All
import BlockFlow.Ipm.Nonlinear.Parameters.ShiftedLoad
import BlockFlow.Ipm.Nonlinear.Parameters.Schedule
import BlockFlow.Ipm.Nonlinear.Raw.Input

/-! # Sparse scalar readiness guard

Check every lifted coordinate against the common positive range,
the trimmed budget against zero, and the stage scale against zero.
The group inequalities use one indexed shifted-load scan, followed
by one comparison per group. No group repeats the edge scan.
-/
namespace BlockFlow.Ipm.Nonlinear.Parameters
open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop
open BlockFlow.Ipm.Nonlinear.Concrete BlockFlow.Ipm.Nonlinear.Raw
variable {V : Type} {m J : Nat}

def rangeCellM (lo hi x : V) : Method (OpRet V) Bool := do
  let a : Bool ← Method.ask (R:=OpRet V) (.le lo x)
  let b : Bool ← Method.ask (R:=OpRet V) (.le x hi)
  pure (a && b)

theorem rangeCellM_eval (lo hi x : ℝ) :
    evalExact (rangeCellM lo hi x)=true ↔ lo ≤ x ∧ x ≤ hi := by
  simp only [rangeCellM,evalExact_bind,evalExact_ask,evalOp,evalExact_pure,
    Bool.and_eq_true,decide_eq_true_eq]

theorem rangeCellM_within (lo hi x : V) (hCost : Nat) :
    (rangeCellM lo hi x).Within (opFee hCost) 2 :=
  (Method.within_ask (R:=OpRet V) (.le lo x) (opFee hCost)).bind (m:=1) fun _=>
    (Method.within_ask (R:=OpRet V) (.le x hi) (opFee hCost)).bind (m:=0) fun _=>
      Method.within_pure _ _

def trimCellM (three p load : V) : Method (OpRet V) Bool := do
  let b : V ← Method.ask (R:=OpRet V) (.mul three load)
  Method.ask (R:=OpRet V) (.le p b)

theorem trimCellM_eval (p load : ℝ) :
    evalExact (trimCellM 3 p load)=true ↔ p ≤ 3*load := by
  unfold trimCellM
  simp only [evalExact_bind]
  change decide (p ≤ 3*load)=true ↔ _
  simp only [decide_eq_true_eq]

theorem trimCellM_within (three p load : V) (hCost : Nat) :
    (trimCellM three p load).Within (opFee hCost) 2 :=
  (Method.within_ask (R:=OpRet V) (.mul three load) (opFee hCost)).bind (m:=1) fun b=>
    Method.within_ask (R:=OpRet V) (.le p b) (opFee hCost)

/-- The actual inexpensive readiness checks on a represented trimmed point. -/
def readyGuardM (group : Fin m→Fin J) (coeff flow slack : Fin m→V) (load : Fin J→V)
    (gamma tau lo hi : V) : Method (OpRet V) Bool := do
  let zero : V ← Method.ask (R:=OpRet V) (.const 0)
  let badBudget : Bool ← Method.ask (R:=OpRet V) (.le gamma zero)
  let scale : Bool ← Method.ask (R:=OpRet V) (.le zero tau)
  let f ← allM (fun e=>rangeCellM lo hi (flow e)) (List.finRange m)
  let s ← allM (fun e=>rangeCellM lo hi (slack e)) (List.finRange m)
  let z ← allM (fun j=>rangeCellM lo hi (load j)) (List.finRange J)
  let p ← loadM group (fun _=>zero) coeff flow
  let three : V ← Method.ask (R:=OpRet V) (.const 3)
  let trim ← allM (fun j=>trimCellM three (p j) (load j)) (List.finRange J)
  pure (!badBudget && scale && f && s && z && trim)

-- Sketch: Every list is the finite range of its own coordinate
-- type. The product scan computes the exact shifted load map,
-- then the final conjunction is precisely the four readiness fields.
theorem readyGuardM_eval (I : BlockInstance) (R : ℝ) (t : IpmState I) :
    evalExact (readyGuardM I.group I.coeff (I.flowOf t.X) (I.slackOf t.X) (I.loadOf t.X)
      t.Γ t.st.tau (1/dyadicScale R^25) (dyadicScale R^10))=true ↔
      InRange I R t.X ∧
      (∀ j,I.P (I.flowOf t.X) j ≤ 3*I.loadOf t.X j) ∧ 0 < t.Γ ∧ 0 ≤ t.st.tau := by
  unfold readyGuardM
  simp only [evalExact_bind,evalExact_ask,evalOp,Rat.cast_zero,shiftedLoad_eval,Rat.cast_ofNat,
    evalExact_pure,Bool.and_eq_true,Bool.not_eq_true,decide_eq_false_iff_not,decide_eq_true_eq]
  simp only [allM_eval,List.mem_finRange,forall_true_left,rangeCellM_eval,trimCellM_eval]
  have hg : (!decide (t.Γ ≤ 0))=true ↔ 0 < t.Γ := by
    by_cases h : t.Γ ≤ 0
    · simp [h,not_lt_of_ge h]
    · simp [h,lt_of_not_ge h]
  rw [hg]
  constructor
  · rintro ⟨⟨⟨⟨⟨hΓ,hτ⟩,hf⟩,hs⟩,hz⟩,ht⟩
    refine ⟨?_,ht,hΓ,hτ⟩
    intro i
    rcases i with i|i|i
    · exact hf i
    · exact hs i
    · exact hz i
  · rintro ⟨hr,ht,hΓ,hτ⟩
    exact ⟨⟨⟨⟨⟨hΓ,hτ⟩,fun e=>hr (.inl e)⟩,
      fun e=>hr (.inr (.inl e))⟩,fun j=>hr (.inr (.inr j))⟩,ht⟩

-- Sketch: This is the same predicate on the actual trimmed state.
theorem readyGuardM_raw {I : BlockInstance} (d : Problem I) (s : IpmState I) :
    let t := point d s
    evalExact (readyGuardM I.group I.coeff (I.flowOf t.X) (I.slackOf t.X) (I.loadOf t.X)
      t.Γ t.st.tau (scaleSource d.R).lo (scaleSource d.R).hi)=true ↔ Ready d s := by
  dsimp only
  rw [show (scaleSource d.R).lo=1/dyadicScale d.R^25 by rfl,show (scaleSource d.R).hi=dyadicScale d.R^10 by rfl,
    readyGuardM_eval]
  exact ⟨fun h=>⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,fun h=>⟨h.range,h.trimmed,h.budget,h.scale⟩⟩

-- Sketch: Two comparisons per lifted coordinate, a single
-- edge scan of three requests per edge, two per group, and
-- five scalar setup/comparison requests.
theorem readyGuardM_within (group : Fin m→Fin J) (coeff flow slack : Fin m→V) (load : Fin J→V)
    (gamma tau lo hi : V) (hCost : Nat) :
    (readyGuardM group coeff flow slack load gamma tau lo hi).Within (opFee hCost) (5+7*m+4*J) := by
  unfold readyGuardM
  refine ((Method.within_ask (R:=OpRet V) (.const 0) (opFee hCost)).bind
    (m:=1+(1+(m*2+(m*2+(J*2+(1+3*m+(1+J*2))))))) ?_).mono (by simp only [opFee];omega)
  intro zero
  refine (Method.within_ask (R:=OpRet V) (.le gamma zero) (opFee hCost)).bind ?_
  intro bad
  refine (Method.within_ask (R:=OpRet V) (.le zero tau) (opFee hCost)).bind ?_
  intro scale
  have range {n : Nat} (x : Fin n→V) :
      (allM (fun j=>rangeCellM lo hi (x j)) (List.finRange n)).Within (opFee hCost) (n*2) := by
    simpa using allM_within _ (List.finRange n) hCost 2 (fun j=>rangeCellM_within lo hi (x j) hCost)
  refine (range flow).bind ?_
  intro f
  refine (range slack).bind ?_
  intro s
  refine (range load).bind ?_
  intro z
  refine (loadM_within group (fun _=>zero) coeff flow hCost).bind ?_
  intro p
  refine (Method.within_ask (R:=OpRet V) (.const 3) (opFee hCost)).bind ?_
  intro three
  have h := allM_within (V:=V) (fun j=>trimCellM (V:=V) three (p j) (load j)) (List.finRange J) hCost 2
    (fun j=>trimCellM_within three (p j) (load j) hCost)
  simpa using h.bind (m:=0) (fun _=>Method.within_pure _ _)

end BlockFlow.Ipm.Nonlinear.Parameters
