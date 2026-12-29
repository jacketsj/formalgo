import Formalgo.Algorithms.Flow.MaxFlow
import Formalgo.Algorithms.Flow.MinCostFlow
import Formalgo.Algorithms.Flow.MinCongestionFlow
import Formalgo.Algorithms.Flow.MaxMultiflow
import Formalgo.Algorithms.DirectedSpectralCuts.VertexExpansion
import Formalgo.Algorithms.DirectedSpectralCuts.EdgeConductance
import Formalgo.Algorithms.GraphSeparators.Statement

/-! # Axiom audit for all 13 public top-level theorems -/

-- 1. Flow (4 theorems)
#print axioms Formalgo.Algorithms.Flow.maxFlowInNearLinearTime
#print axioms Formalgo.Algorithms.Flow.minCostFlowInNearLinearTime
#print axioms Formalgo.Algorithms.Flow.minCongestionFlowInNearLinearTime
#print axioms Formalgo.Algorithms.Flow.maxMultiflowInNearLinearTime

-- 2. Directed cuts (2 theorems)
#print axioms Formalgo.Algorithms.DirectedSpectralCuts.directedVertexExpansionInNearLinearTime
#print axioms Formalgo.Algorithms.DirectedSpectralCuts.directedEdgeConductanceInNearLinearTime

-- 3. Graph separators (7 per-class theorems)
#print axioms Formalgo.Algorithms.GraphSeparators.boundedGenusSeparator
#print axioms Formalgo.Algorithms.GraphSeparators.cliqueMinorFreeSeparator
#print axioms Formalgo.Algorithms.GraphSeparators.inducedMinorFreeSeparator
#print axioms Formalgo.Algorithms.GraphSeparators.regionIntersectionSeparator
#print axioms Formalgo.Algorithms.GraphSeparators.mixedBallSphereSeparator
#print axioms Formalgo.Algorithms.GraphSeparators.knnSeparator
#print axioms Formalgo.Algorithms.GraphSeparators.plyBallSeparator
