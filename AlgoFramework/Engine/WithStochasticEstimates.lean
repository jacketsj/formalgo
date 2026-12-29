import Engine.WithEstimates
import Engine.BasicChance
import Engine.AdaptiveBounds
import Engine.AdaptiveDrift
import Engine.AdaptiveEvents
import Engine.WeightedLaw
import Engine.ThresholdAgreement
import Engine.FactorBudget
import Engine.Library.Tickets

/-! Joint surface for finite draws, weighted sums and sparse observations.
All sampling and numeric work remains charged to the client. -/
