import Engine.Basic
import Engine.AnswerDomain
import Engine.Balance
import Engine.CenteredSums
import Engine.Collisions
import Engine.ColumnTotals
import Engine.Dilations
import Engine.Coordinates
import Engine.Enclosure
import Engine.FiniteCoordinates
import Engine.FiniteExtrema
import Engine.ExtremalAverage
import Engine.FinitePairing
import Engine.Grid
import Engine.Grouped
import Engine.History
import Engine.HistoryBounds
import Engine.HistoryRead
import Engine.InvariantGain
import Engine.IncidenceWalk
import Engine.IndexChoice
import Engine.IndexCut
import Engine.IndexFold
import Engine.MatrixDomain
import Engine.PrefixExtrema
import Engine.ProjectedSums
import Engine.QuadraticHistory
import Engine.Relative
import Engine.Rescale
import Engine.Running
import Engine.ScaledFamily
import Engine.Seek
import Engine.Staged
import Engine.StoppedHistory
import Engine.PhaseHistory
import Engine.Visits
import Engine.VisitPairing
import Engine.WeightedAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An optional mathematical surface for estimates on indexed families,
finite sums, and sequences of updates. These laws refer to ordinary
numbers, functions, lists and finite types. They supply no optimization
procedure, data structure or machine implementation. -/
