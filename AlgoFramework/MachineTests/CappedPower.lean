import Engine.Library.CappedPower
import MachineKit.FunctionPlans
import MachineKit.WordDispatch

namespace CappedPowerTest
open Engine

build_word compiled from Library.cappedPowerPlan.correct
#machine_check compiled
build_word compiledLog from Library.cappedPowerLogPlan.correct
#machine_check compiledLog

example : Library.cappedPower 0 0 = 0 := rfl
example : Library.cappedPower 0 5 = 1 := rfl
example : Library.cappedPower 5 100 = 32 := rfl
example : Library.cappedPower 10 31 = 31 := rfl

end CappedPowerTest
