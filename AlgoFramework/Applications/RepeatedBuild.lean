import Applications.Repeated
import Engine.Library.Table
import MachineKit.FunctionPlans

namespace Applications.Repeated

build_all single within (fun xs => xs.length) from totals.stream
build_all many within (fun x => x.val.2 + x.val.1.length) from totals.table
build_all cascade within (fun xs => xs.length) from (totals.actions totals).stream

end Applications.Repeated
