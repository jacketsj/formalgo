import BlockFlow.Impl.CMGGame.RoundedRound
import BlockFlow.Impl.CMGPrep.RationalMatchingBound
import BlockFlow.Impl.Projection.RationalHistoryBound
import BlockFlow.Impl.CMGSelector.RationalSelectBound

/-!
# Width of stored CMG matchings and rounded selection

The history stores one deterministic matching grid per node. Every
round can append bounded records on that same grid. The selector's
actual replay uses its public dyadic projection grid and all-path
magnitude bound, then checks all weighted scans.
-/

namespace BlockFlow.Impl.CMGGame

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx BlockFlow.Impl.CMGPrep
open BlockFlow.Impl.Projection BlockFlow.Impl.CMGSelector

variable {n m D E F M N L T : ℕ}

/-- Common amount grid and magnitude of every retained matching. -/
def State.Bound (E M : ℕ) (s : State ℚ n m) : Prop :=
  ∀ r ∈ s.history, ∀ a ∈ r.records, GridBound E M a.amount

-- Sketch: Initially the history is empty.
theorem State.initial_bound : (State.initial ℚ n m).Bound E M := by
  simp [State.initial,State.Bound]

-- Sketch: Appending and truncating a checked matching preserves
-- the history invariant for every previously retained record.
theorem State.advance_bound {s : State ℚ n m} (h : s.Bound E M)
    (blocked : Fin n → Bool) (r : BlockFlow.Impl.Shortcut.DecompositionReply ℚ n)
    (hr : ∀ a ∈ r.records, GridBound E M a.amount) :
    (s.advance blocked r).Bound E M := by
  intro out ho a ha
  rcases List.mem_append.mp ho with hh | hh
  · exact h out hh a ha
  · obtain rfl := List.mem_singleton.mp hh
    exact hr a (List.mem_of_mem_take ha)

-- Sketch: The record conversion retains the exact scalar field.
theorem State.Bound.replay {s : State ℚ n m} (h : s.Bound E M) :
    ∀ es ∈ s.replayHistory, ∀ e ∈ es, GridBound E M e.amount := by
  intro es he e he'
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he'
  exact h r hr a ha

/-- Bit parameter for the scalar selector after rounded replay. -/
def selectInputBits (D F L Z n : ℕ) : ℕ :=
  Nat.clog 2 D + Nat.clog 2 F + Nat.clog 2 L + Nat.clog 2 Z + Nat.clog 2 n

/-- The complete normalized replay and selector width. -/
def roundSelectBits (D E F L M R n T : ℕ) : ℕ :=
  historyWidth D E F L M R T +
    selectorBits (selectInputBits D F L (historyMass D L M R T) n)

-- Sketch: The replay checks at most T bounded matchings, and
-- every final projection entry has retained grid F and magnitude
-- growth^T. Each selector input grid, magnitude and active length
-- is bounded by the supplied sum of logarithms.
theorem roundedSelect_trace (p : Prepared ℚ n) (s : State ℚ n m)
    (σ : Fin n → Bool) (active : List (Fin n))
    (hp : ∀ v, GridBound D L (p.weights.padded v)) (hs : s.Bound E M)
    (hT : s.count ≤ T) (hlen : active.length ≤ n)
    (hD : 0 < D) (hE : 0 < E) (hF : 0 < F) :
    RatWidthTrace (roundSelectBits D E F L M (m+2*n) n T)
      (roundedSelectM (fun a => pure (gridFloorRat F a)) p s σ active) := by
  unfold roundedSelectM roundSelectBits
  let R := m+2*n
  let Z := historyMass D L M R T
  let k := selectInputBits D F L Z n
  have hhist := normalizedReplay_bound (T := T) (R := R) p.weights.padded s.replayHistory σ hp hs.replay
    (fun es he => s.replayHistory_bounded es he) (by rwa [s.replayHistory_length]) hD hE hF
  refine (ratWidthTrace_mono hhist.1 (Nat.le_add_right _ _)).bind hhist.2 fun proj hproj => ?_
  have hbit (a : ℕ) (ha : Nat.clog 2 a ≤ k) : a ≤ 2^k :=
    (Nat.le_pow_clog (by decide : 1 < 2) a).trans (Nat.pow_le_pow_right (by decide) ha)
  have hDb := hbit D (by unfold k selectInputBits; omega)
  have hFb := hbit F (by unfold k selectInputBits; omega)
  have hLb := hbit L (by unfold k selectInputBits; omega)
  have hZb := hbit Z (by unfold k selectInputBits; omega)
  have hnb := hbit n (by unfold k selectInputBits; omega)
  exact ratWidthTrace_mono (select_trace p.weights.padded proj active hp hproj hD hF
    hDb hFb hLb hZb hlen hnb) (Nat.le_add_left _ _)

end BlockFlow.Impl.CMGGame
