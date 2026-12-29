import BlockFlow.Applications.Scaling.SmoothClip.Arithmetic.Chain
import BlockFlow.Applications.Scaling.SmoothClip.Flow
import BlockFlow.Applications.Power.Arithmetic.Sum

/-! # Trial value and gradient composition for a base family

Each block's supplied base service is used once. Its output
passes through the scaled clipping chain rule, and the total
cost and gradient use the generic summation service.
-/
namespace BlockFlow.Applications.Scaling.SmoothClip.Arithmetic

open Engine BlockFlow.Spec Gen.Curvature
open BlockFlow.Applications.Power.Arithmetic

variable {n m J K : ℕ} {V : Type} [Inhabited V]

def blockM (p : ℕ) (r : V) (solve : Method (OpRet V) (Pair V J)) :
    Method (OpRet V) (Pair V J) := do
  let a ← solve
  scaledClipM p r a.1 a.2

def familyM (p : ℕ) (r : V) (solve : Fin K → Method (OpRet V) (Pair V J)) :
    Method (OpRet V) (Pair V J) :=
  sumValueGradM (fun B => blockM p r (solve B))

-- Sketch: The represented base output supplies the inner value
-- and gradient of the actual trial cost at the load point.
theorem familyM_exact {P : Partition m J K} (F : BaseFamily P) (N : Network n m)
    (p : ℕ) {r : ℝ} (hr : 0 < r) (x : Fin J → ℝ) (hx : x ∈ posOrthant)
    (solve : Fin K → Method (OpRet ℝ) (Pair ℝ J))
    (hsolve : ∀ B, evalExact (solve B) = (F.value B x, costGrad (F.value B) x)) :
    evalExact (familyM p r solve) =
      ((F.problem N p r hr).totalCost x,costGrad (F.problem N p r hr).totalCost x) := by
  have hs (B : Fin K) : ContDiffAt ℝ 2 (F.value B) x :=
    (F.smooth B).contDiffAt (Filter.mem_of_superset (posOrthant_isOpen.mem_nhds hx)
      (fun _ hx j => (hx j).le))
  have he (B : Fin K) : evalExact (blockM p r (solve B)) =
      (cost (F.value B) p r x,costGrad (cost (F.value B) p r) x) := by
    rw [blockM,evalExact_bind,hsolve]
    exact scaledClipM_correct (hs B) p r
  rw [familyM,sumValueGradM_exact]
  simp only [he]
  refine Prod.ext ?_ ?_
  · exact Prod.fst_sum
  · change (∑ B, (cost (F.value B) p r x,costGrad (cost (F.value B) p r) x)).2 =
      costGrad (fun y => ∑ B,cost (F.value B) p r y) x
    rw [costGrad_sum]
    · exact Prod.snd_sum
    · intro B
      have hf : ContDiffAt ℝ 2 (cost (F.value B) p r) x :=
        (contDiff_clip p).contDiffAt.comp x ((hs B).div_const r)
      exact hf.differentiableAt (by norm_num)

theorem blockM_work (p : ℕ) (r : V) (solve : Method (OpRet V) (Pair V J))
    (hCost B : ℕ) (hsolve : solve.Within (opFee hCost) B) :
    (blockM p r solve).Within (opFee hCost) (B+(2*bits p+J+14)) :=
  hsolve.bind fun a => scaledClipM_work p r a.1 a.2 hCost

theorem familyM_work (p : ℕ) (r : V) (solve : Fin K → Method (OpRet V) (Pair V J))
    (hCost B : ℕ) (hsolve : ∀ i, (solve i).Within (opFee hCost) B) :
    (familyM p r solve).Within (opFee hCost) (1+K*(B+2*bits p+2*J+15)) := by
  apply (sumValueGradM_work (fun i => blockM p r (solve i)) hCost
    (B+(2*bits p+J+14)) (fun i => blockM_work p r (solve i) hCost B (hsolve i))).mono
  have h : B+(2*bits p+J+14)+J+1 = B+2*bits p+2*J+15 := by omega
  rw [h]

end BlockFlow.Applications.Scaling.SmoothClip.Arithmetic
