import Engine.FixedGridUpdates

/-! Regression for the actual compiled sparse update including both
integer sampler leaves and exact column cache replacement. -/

namespace FixedGridUpdatesTest
open Engine.FixedGrid Engine.FixedGrid.Price Engine.FixedGrid.Updates

#machine_check blockCompiled
#machine_check priceCompiled

private def row : Row := (7,(1000,0),(0,0),(0,0),1000,((0,0),1000000))
private def common : Common := (1000,64,10000000,(0,0),(1000,0),(200000,0),(0,0))

-- The primal coordinate changes by one and the supported price by -0.005.
-- Both exact squared-grid cache totals and both price leaves change.
example : blockUpdate ([row],common) =
    ([(7,(0,5),((1000000,0),2000000),601000000,201000000)],400000000) := by rfl

example : blockUpdate ([],common) = ([],400000000) := by rfl

-- The price-only option leaves the primal cache intact.
example : priceUpdate (7,(64,(1000,(0,0),(0,0),(0,0)),((0,0),1000000)),1000) =
    (7,(0,0),((0,0),1000000),400000000,200000000) := by rfl

end FixedGridUpdatesTest
