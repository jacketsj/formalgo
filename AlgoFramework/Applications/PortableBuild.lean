import Engine.Portable
import Applications.GraphBuild
import Applications.OpenArithmeticBuild
import Applications.Inference
import Applications.MethodStorage
import Applications.HistoryBuild
import Applications.Reverse

/-! Reuse the existing application proofs unchanged. Each declaration
publishes three Formalgo time theorems with the same input / output relation.
The choice of arithmetic in the provider matters. Natural subtraction is
portable here, while a remainder needs an implementation on the real RAM. -/
namespace Applications.Portable
open Engine

build_all repeated from OpenArithmetic.correct using OpenArithmetic.elementary
build_all adaptive from (History.correct.link History.twice) using History.capped
build_all exchange from MethodStorage.stores using MethodStorage.copy
build_all bounded for Inference.conditional.spec
build_all visits for Successor.p.spec
build_all reversal from Reverse.reversal_refines
build_all forest from GraphInput.depth_correct
build_all hops from GraphInput.breadth_correct

end Applications.Portable
