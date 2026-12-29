import BlockFlow.Ipm.Nonlinear.Reachable.Validation
import MachineKit.RealExpanded.Expose

/-!
# Recover the actual sparse validation program

The previous word publication already contains the checked portable
certificate of the guard. Name its exact source program so the new
real backend executes the same sparse counting and row-checking
implementation, without repeating quotation.
-/
namespace BlockFlow.Ipm.Nonlinear.Reachable.Validation

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
expose_portable realGuard from compiled

end BlockFlow.Ipm.Nonlinear.Reachable.Validation
