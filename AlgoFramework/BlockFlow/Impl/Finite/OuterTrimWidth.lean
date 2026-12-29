import BlockFlow.Impl.Finite.OuterPointGuard
import BlockFlow.Impl.Finite.OuterTrimInput

/-! The conservative singleton trim cannot increase any stored
primal numerator. This physical property holds on arbitrary
grid words, independently of the numerical IPM invariant. -/

namespace BlockFlow.Impl.Finite.Outer
open Engine Engine.FixedGridTrim BlockFlow.Impl.Settings

/-- The actual singleton trim retains all signed words and
decreases each unsigned coordinate, on every returned point. -/
-- Sketch: Use lowerUpdate's unconditional per-entry inequality.
-- The other two lists are the old words minus one; loading
-- the lists leaves every signed array untouched.
theorem singletonTrim_fits {n m W : ℕ} (p : PointData n m m) (S nb : ℕ)
    (hp : p.WordFits W) {q : PointData n m m}
    (hq : (singletonTrimPlan p S nb).value=some q) : q.WordFits W := by
  let x := (singletonTrimInput p S nb).value
  let out := LowerComplete.trim x
  have hx : x = (((S,nb,List.ofFn (fun j : Fin m => p.load[j.val]),
      List.ofFn (fun e : Fin m => (S,p.flow[e.val])),List.ofFn (fun _ : Fin m => 1),
      List.ofFn (fun e : Fin m => e.val)),List.ofFn (fun e : Fin m => e.val)),
      List.ofFn (fun e : Fin m => p.slack[e.val])) := by
    simp only [x,singletonTrimInput,Charged.thenDo_value,Charged.pay_value,trimListsPlan_value]
  have hv := LowerComplete.correct x
  have hflow := congrArg List.length hv.2.1.1
  rw [Apply.lowerUpdate_length] at hflow
  have hf : out.2.1.length=m := by
    change out.2.1.length= _ at hflow
    have he : (LowerComplete.applyInput (out.1,LowerComplete.context x)).2.1.length=m := by
      simp [hx,LowerComplete.applyInput,LowerComplete.context,Complete.applyInput,Complete.context]
    exact hflow.trans he
  have hsl : out.2.2.1.length=m := by
    change out.2.2.1.length=m
    rw [show out.2.2.1=x.2.map FixedGrid.lower from hv.2.2.1]
    simp [hx]
  have hz : out.2.2.2.length=m := by
    rw [show out.2.2.2=x.1.1.2.2.1.map FixedGrid.lower from hv.2.2.2]
    simp [hx]
  change (p.loadTrimPlan out).value=some q at hq
  rw [p.loadTrimPlan_value out hf hsl hz] at hq
  have he := Option.some.inj hq
  rw [←he]
  refine ⟨fun i => ?_,hp.2⟩
  rcases i with e | (e | e)
  · change NatFits out.2.1[e.val] W
    have hrow : (LowerComplete.applyInput (out.1,LowerComplete.context x)).2.1.length=m := by
      simp [hx,LowerComplete.applyInput,LowerComplete.context,Complete.applyInput,Complete.context]
    have hu := hv.2.1.2 e.val (by rw [hrow]; exact e.isLt)
    have hindex : e.val<out.2.1.length := by rw [hf]; exact e.isLt
    have hread : (Apply.rowAt (LowerComplete.applyInput (out.1,LowerComplete.context x)) e.val).2 =
        p.flow[e.val] := by
      simp [Apply.rowAt,hx,LowerComplete.applyInput,LowerComplete.context,Complete.applyInput,
        Complete.context,List.getD_eq_getElem?_getD,List.getElem?_ofFn,e.isLt]
    rw [hread] at hu
    have hu' := hu.1
    change out.2.1.getD e.val 0 ≤ p.flow[e.val] at hu'
    have hl : out.2.1[e.val] ≤ p.flow[e.val] := by
      simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hindex,Option.getD_some] using hu'
    exact (hp.1 (.inl e)).of_le hl
  · change NatFits out.2.2.1[e.val] W
    have h : out.2.2.1[e.val] = FixedGrid.lower p.slack[e.val] := by
      have he : out.2.2.1=x.2.map FixedGrid.lower := hv.2.2.1
      have hh := congrArg (fun z : List ℕ => z.getD e.val 0) he
      simp [hx,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw [hsl]; exact e.isLt),
        List.getElem?_map,List.getElem?_ofFn,e.isLt] at hh
      exact hh
    rw [h]
    exact (hp.1 (.inr (.inl e))).of_le (Nat.sub_le _ _)
  · change NatFits out.2.2.2[e.val] W
    have h : out.2.2.2[e.val] = FixedGrid.lower p.load[e.val] := by
      have he : out.2.2.2=x.1.1.2.2.1.map FixedGrid.lower := hv.2.2.2
      have hh := congrArg (fun z : List ℕ => z.getD e.val 0) he
      simp [hx,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw [hz]; exact e.isLt),
        List.getElem?_map,List.getElem?_ofFn,e.isLt] at hh
      exact hh
    rw [h]
    exact (hp.1 (.inr (.inr e))).of_le (Nat.sub_le _ _)

end BlockFlow.Impl.Finite.Outer
