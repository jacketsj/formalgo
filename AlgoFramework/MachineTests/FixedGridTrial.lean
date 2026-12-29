import Engine.FixedGridTrialWord

/-! A complete flat tape drives repeated selected block and price
updates through the same state and heap. The second-level column draw
also reaches the selected block, and a later tick is absorbed at the
cutoff. An incomplete trailing draw word is ignored. -/

namespace FixedGridTrialTest
open Engine.FixedGrid Engine.FixedGrid.Storage

#machine_check flatTrialCompiled

private def data : Static := ([(0,0,1,(0,0),(1000,0))],[(0,(1000,0))],[((0,0),1000)])
private def params : Params := (1000,(1000,0),8,1000,(1000,0),4,2,2,16)
private def shape : Shape := (1,1,2,4)
private def st : Mutable :=
  (([(0,0)],[((1000,0),((1000000,0),2000000))],1000),
    [0,1400000000,1000000000,400000000,800000000,200000000,400000000,0])
private def table : SamplerTables := ([(0,1,0,0,1)],[0],[0,1000])
private def env (cut : Nat) : TrialEnv :=
  (data,params,shape,table,(1500000000,1500000000,0),cut)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
-- A selected block followed by a selected price changes the shared cache and tree.
example : flatTrial (([800000000,0,0,0],env 10000),st) =
    (([(1,0)],[((998,0),((1001000,0),2001000))],999),
      [0,1399600000,1000000000,399600000,799800000,200200000,399600000,0]) := by rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
-- The column sampler selects the block, then the norm stopping condition absorbs the rest.
example : flatTrial (([1000000000,0,0,0,123],env 1001),st) =
    (([(1,0)],[((1000,0),((1001000,0),2001000))],1001),
      [0,1400400000,1000400000,400000000,800200000,200200000,400000000,0]) := by rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
-- A second active block sees the first one's updated primal and cache.
example : flatTrial (([800000000,0,800500000,0],env 10000),st) =
    (([(2,0)],[((1000,0),((1002000,0),2002000))],1002),
      [0,1400800000,1000800000,400000000,800400000,200400000,400000000,0]) := by rfl

example : flatTrial (([],env 10000),st)=st := by rfl

end FixedGridTrialTest
