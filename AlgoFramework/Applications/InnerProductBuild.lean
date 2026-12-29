import Applications.InnerProduct
import MachineKit.FunctionPlans

namespace InnerProduct
open Engine

build_all automatic for value from agrees

def serial : Algorithm value := .fold addTerm 0

build_all chosen from agrees using serial

end InnerProduct
