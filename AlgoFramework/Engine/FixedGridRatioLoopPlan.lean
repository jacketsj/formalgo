import Engine.FixedGridRatioPlan
import Engine.Library.DivisionLoop

/-! The same finite ratio encoders and public cost bounds,
using stackless binary division for retained machine regions. -/

namespace Engine.NatFraction

def scaleFloorLoopPlan : Algorithm (fun x : ScaleInput => scaleFloor x.1 x.2) :=
  Library.DivisionLoop.quotient.prepare (fun x => (floorDividend x, x.2.2))

def scaleCeilLoopPlan : Algorithm (fun x : ScaleInput => scaleCeil x.1 x.2) :=
  Library.DivisionLoop.quotient.prepare (fun x => (ceilDividend x, x.2.2))

theorem scaleFloorLoopPlan_cost (x : ScaleInput) : scaleFloorLoopPlan.cost x ≤ floorWork x := by
  have h := Library.DivisionLoop.quotient_cost_le (floorDividend x) x.2.2
  change 1 + Library.DivisionLoop.quotient.cost (floorDividend x, x.2.2) ≤ _
  unfold floorWork
  omega

theorem scaleCeilLoopPlan_cost (x : ScaleInput) : scaleCeilLoopPlan.cost x ≤ ceilWork x := by
  have h := Library.DivisionLoop.quotient_cost_le (ceilDividend x) x.2.2
  change 1 + Library.DivisionLoop.quotient.cost (ceilDividend x, x.2.2) ≤ _
  unfold ceilWork
  omega

end Engine.NatFraction

namespace Engine.FixedGrid

def ofRatioLoopPlan : Algorithm (fun x : RatioInput => ofRatio x.1 x.2.1 x.2.2) :=
  ((((Library.DivisionLoop.quotient.first Parts).prepare
      (fun x => ((ratioDividend x, x.2.2), x.2.1))).map
    (fun z => Dyadic.signed z.2 z.1))).congr
    (fun x => (ofRatio_eq_signed x.1 x.2.1 x.2.2).symm)

theorem ofRatioLoopPlan_cost (x : RatioInput) : ofRatioLoopPlan.cost x ≤ ofRatioWork x := by
  have h := Library.DivisionLoop.quotient_cost_le (ratioDividend x) x.2.2
  change 1 + Library.DivisionLoop.quotient.cost (ratioDividend x, x.2.2) + 1 ≤ _
  unfold ofRatioWork
  omega

end Engine.FixedGrid
