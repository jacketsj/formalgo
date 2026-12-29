import BlockFlow.Approx.Level.HierarchyLaw
import BlockFlow.Approx.Level.Service
import BlockFlow.Approx.Level.BoundsLevels

/-!
# L10: hierarchy of conditional clustering services

LRW §5.1 and §5.4. All levels use the same global depth and
congestion budgets. The top partition, game and repair providers
are updated from the prefix. No bound on unconditional failure of
an arbitrary service outside the valid prefixes is required.
-/

namespace BlockFlow.Approx.Level

open Engine
open scoped ENNReal

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

namespace Params

variable (p : Params G c)

/-- Number of levels including the initial singleton partition. -/
noncomputable def levels : ℕ := levelBudget p.M

/-- Uniform mixing congestion budget. -/
noncomputable def α : ℝ := max 1 (p.depth * p.mixCost)

/-- Uniform routing congestion budget. -/
noncomputable def β : ℝ := max 1 (2 * p.depth * p.K)

/-- Only the current top partition changes between levels. -/
def atPrefix (s : Prefix n) : Params G c := { p with top := s.top }

-- Sketch: The singleton level is present even for an edgeless graph.
theorem levels_pos : 0 < p.levels := levelBudget_pos _

-- Sketch: The initial volume is bounded by n m W. The halving
-- theorem then eliminates every crossing at the last level.
theorem no_cross {P : ℕ → Fin n → ℕ} (h : Hyp G c P p.levels p.α p.β) :
    ∀ e, ¬ CrossP G (P (p.levels - 1)) e := by
  have hm : 0 ≤ p.M := by
    have := p.W_nonneg
    unfold M
    positivity
  exact top_no_cross_of_budget p.lower hm
    (partitionVolume_le G c (fun e => (p.pos e).le) _ _ p.upper) h le_rfl

end Params

variable (p : Params G c) (provider : Prefix n → Service n)

/-- Conditional contract of a prefix-dependent clustering provider. -/
def Available (gameRisk repairRisk : ℝ≥0∞) : Prop :=
  ∀ s, Prefix.Valid G c p.α p.β s → s.length < p.levels →
    Reliable (p.atPrefix s) (provider s) gameRisk repairRisk

/-- Draw one partition from its own game and repair calls. -/
noncomputable def drawPartition (s : Prefix n) : PMF (Fin n → ℕ) :=
  levelLaw (p.atPrefix s) (splitLaw (p.atPrefix s) (provider s))

variable {p provider} {δ ε : ℝ≥0∞}

-- Sketch: All numerical parameters are unchanged by atPrefix.
-- Apply the clustering result to the current split service.
theorem Available.step (h : Available p provider δ ε) :
    StepGuarantee (drawPartition p provider) G c p.α p.β p.levels
      (↑(p.depth * n) * (δ + ε)) := by
  intro s hv hl
  exact levelLaw_almost _ _ (splitLaw_guarantee _ _ (h s hv hl))

-- Sketch: Compose the conditional level errors over the allocated slots.
theorem Available.almost (h : Available p provider δ ε) :
    Almost (hierarchyLaw (drawPartition p provider) p.levels)
      (fun P => Hyp G c P p.levels p.α p.β)
      (↑(p.levels - 1) * (↑(p.depth * n) * (δ + ε))) :=
  hierarchyLaw_almost h.step (le_max_left ..) (le_max_left ..) p.levels_pos

end BlockFlow.Approx.Level
