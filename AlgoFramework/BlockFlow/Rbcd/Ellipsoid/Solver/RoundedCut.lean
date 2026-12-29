import BlockFlow.Rbcd.Ellipsoid.Solver.Normalize
import BlockFlow.Rbcd.Ellipsoid.Solver.RootAccuracy

/-! Actual dense rounded update. Normalize the cut, reuse the
central-cut arithmetic with the finite bisection root, then
multiply the entire new shape by the squared inflation. All
updates use opaque scalar requests and explicit finite gathers. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver.Dense
open Engine BlockFlow.Spec

variable {V : Type} {n : Nat}

def inflationRat (n : Nat) : ℚ := 1+(1/(4*((n:ℚ)+1)))/(n:ℚ)

def inflateM [Inhabited V] (s : Frame V n) : Method (OpRet V) (Frame V n) := do
  let scale : V ← Method.ask (R:=OpRet V) (.const ((inflationRat n)^2))
  let P ← Method.gather (fun i : Fin n=>Method.gather (fun j : Fin n=>Method.ask (R:=OpRet V) (.mul scale (s.2 i j))))
  pure (s.1,P)

def roundedCutM [Inhabited V] (M : Nat) (s : Frame V n) (a : Vec V n) : Method (OpRet V) (Frame V n) := do
  let a' ← normalizeM a
  let s' ← cutM (Root.rootM n M) s a'
  inflateM s'

theorem inflateM_within [Inhabited V] (s : Frame V n) (hCost : Nat) :
    (inflateM s).Within (opFee hCost) (1+n^2) := by
  unfold inflateM
  refine ((Method.within_ask (R:=OpRet V) (.const ((inflationRat n)^2)) (opFee hCost)).bind (m:=n*(n*1)) ?_).mono ?_
  · intro scale
    have hm : (Method.gather (fun i : Fin n=>Method.gather (fun j : Fin n=>Method.ask (R:=OpRet V) (.mul scale (s.2 i j))))).Within (opFee hCost) (n*(n*1)) := by
      apply gather_within
      intro i
      apply gather_within
      intro j
      exact Method.within_ask _ _
    exact hm.bind (m:=0) fun _=>Method.within_pure _ _
  · simp [opFee,pow_two]

-- Sketch: Normalize once, execute the existing priced cut using
-- finitely many bisections, and scale each new matrix cell once.
theorem roundedCutM_within [Inhabited V] (M : Nat) (s : Frame V n) (a : Vec V n) (hCost : Nat) :
    (roundedCutM M s a).Within (opFee hCost) (7*n^2+7*n+9+(3+4*Root.rounds n M)) := by
  unfold roundedCutM
  refine ((normalizeM_within a hCost).bind (m:=(6*n^2+4*n+7+(3+4*Root.rounds n M))+(1+n^2)) ?_).mono ?_
  · intro a'
    exact (cutM_within (Root.rootM n M) s a' hCost _ (fun t=>Root.rootM_within n M t hCost)).bind (fun s'=>inflateM_within s' hCost)
  · ring_nf
    omega

end BlockFlow.Rbcd.Ellipsoid.Solver.Dense
