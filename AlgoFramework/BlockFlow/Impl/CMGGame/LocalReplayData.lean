import BlockFlow.Impl.CMGGame.LocalHistoryExact
import BlockFlow.Impl.CMGGame.LocalSelectBudget
import BlockFlow.Impl.CMGGame.LocalCapsSource
import BlockFlow.Impl.CMGGame.LocalSeedExact

/-! Local physical state observation. The immutable fields identify
one compact source parent throughout the game, while its arena
represents only the executed prefix and its removal bits. -/

namespace BlockFlow.Impl.CMGGame
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Impl.CMGPrep NaturalDegree BlockFlow.Impl.Projection
open LocalSetupWords

/-- A fixed local graph and its prepared rational and natural columns. -/
structure LocalReplayData (n m : Nat) where
  G : Digraph n m
  ctl : Control
  u : Fin m → Nat
  P : Fin n → Nat
  on : Fin n → Bool
  sh : Shared
  prepared : Prepared ℚ n
  width : GameWidth
  bits : Nat
  φ : ℚ
  ε : ℚ

namespace LocalReplayData
variable {n m : Nat} (d : LocalReplayData n m)

def actual := NaturalWeightsWords.actualNum d.G (LocalSetupWords.D d.ctl) d.u d.P d.on
def total := NaturalWeightsWords.totalNum d.G (LocalSetupWords.D d.ctl) d.u d.P d.on
def c : Fin m → ℚ := numValue (LocalSetupWords.D d.ctl) ∘ d.u
def static := LocalSeedWords.sourceStatic d.G d.ctl d.u d.P d.on d.sh

/-- Only numerical and source-preparation facts, independent of
the changing local state or the outcomes of the game. -/
structure Valid : Prop where
  grid_pos : 0<LocalSetupWords.D d.ctl
  capGrid : d.width.capGrid=LocalSetupWords.D d.ctl
  rounds : d.width.rounds=T d.ctl
  floor : d.width.projectionGrid=F d.ctl
  floor_pos : 0<F d.ctl
  guard : cap d.ctl=2^d.bits
  phi : LocalSetupWords.φ d.ctl=encode d.φ
  eps : LocalSetupWords.ε d.ctl=encode d.ε
  phi_nonneg : 0≤d.φ
  phi_pos : 0<T d.ctl → 0<d.φ
  eps_nonneg : 0≤d.ε
  phi_width : RatWidth d.width.parameterBits d.φ
  eps_width : RatWidth d.width.parameterBits d.ε
  fair_pos : 0<d.width.fair.grid
  fair_mass : d.width.fair.mass=fairMass d.ctl
  caps : ∀ e, GridBound d.width.capGrid d.width.capMass (d.c e)
  prep : d.prepared.Bound d.width.capGrid d.width.capMass m d.width.rounds
  actual_eq : ∀ v, d.prepared.weights.actual v=numValue (LocalSetupWords.D d.ctl) (d.actual v)
  total_eq : d.prepared.weights.total=numValue (LocalSetupWords.D d.ctl) d.total
  threshold : d.prepared.threshold=d.prepared.weights.total/(6*T d.ctl:ℚ)
  positive : ∀ v, d.prepared.positive v=decide (0<d.prepared.weights.actual v)
  select : d.width.selectBits n m d.φ≤d.bits
  replay : ReplayWords.guardWidth d.width.capGrid (d.width.recordGrid d.φ) d.width.projectionGrid
    (d.width.weights m) (d.width.recordMass m) (m+2*n)
    ((replayGrowth d.width.capGrid (d.width.weights m) (d.width.recordMass m) (m+2*n))^d.width.rounds)≤d.bits
  matching : matchingWidth d.width.fair.grid d.width.capGrid m d.width.parameterBits d.width.fair.mass
    (d.width.weights m) d.φ≤d.bits
  vertices : n≤2^d.bits

/-- The same static graph/parameters, canonical occupied prefix,
and current removal mask. A represented successful state has
status one. -/
def Rep (s : State ℚ n m) (x : LocalSeedWords.SeedState) : Prop :=
  x.1=d.static ∧ HistoryRep d.prepared s d.width d.bits x.2.1 ∧
    x.2.2.1=LocalFlagsWords.source d.actual d.on s.removedBit ∧ x.2.2.2=1 ∧
    s.Bound (d.width.recordGrid d.φ) (d.width.recordMass m)

-- Sketch: The represented initial history and removal bits are
-- exactly the empty physical prefix and all-clear local mask.
theorem initial_rep (h : d.Valid) :
    d.Rep (State.initial ℚ n m)
      (d.static,LocalSeedWords.sourceHistory (m₀ := m) d.ctl d.prepared,
        LocalSeedWords.sourceFlags d.G d.ctl d.u d.P d.on,1) := by
  refine ⟨rfl,?_,?_,rfl,State.initial_bound⟩
  · unfold LocalSeedWords.sourceHistory
    rw [h.guard,← h.floor,← h.rounds]
    exact HistoryRep.initial d.prepared d.width d.bits
  · have hr : (State.initial ℚ n m).removedBit=(fun _=>false) := by funext v; simp [State.initial,State.removedBit,Method.readVector]
    rw [hr]; rfl

-- Sketch: A physical live frame has the same exact rational
-- balance predicate on its masked natural degree column.
theorem balance (h : d.Valid) {s : State ℚ n m} {x : LocalSeedWords.SeedState} (hx : d.Rep s x) :
    evalRat (balancedM d.prepared s.removedBit)=some
      (decide (LocalFlagsWords.balanced (T d.ctl) d.total (LocalFlagsWords.mass x.2.2.1))) := by
  rw [hx.2.2.1]
  exact LocalFlagsWords.balance_source d.prepared _ _ _ d.actual d.on s.removedBit
    h.grid_pos h.prep.zero h.actual_eq (h.threshold.trans (by rw [h.total_eq]))

end LocalReplayData
end BlockFlow.Impl.CMGGame
