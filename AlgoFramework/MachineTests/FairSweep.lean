import Engine.RationalSweepWord

/-! First-hit preservation, tied potentials, and empty input. -/
namespace FairSweepTest
open Engine.RationalWords.Sweep

#machine_check compiled

def tied : Input :=
  (([((1,0),1), ((0,0),1), ((0,0),1)],4),
   ([((0,1),2), ((0,1),2), ((1,0),2)],2))

example : output tied = (1,(0,1),[1,1,1]) := by decide

example : output (tied.1, ([((3,0),2), ((0,1),2), ((0,1),2)],2)) =
    (1,(1,0),[0,1,1]) := by decide

example : output (tied.1, ([((0,0),1), ((0,1),2), ((1,0),2)],2)) =
    (0,(0,0),[1,1,1]) := by decide

example : output (([],4),([],2)) = (0,(0,0),[]) := by decide

end FairSweepTest
