import BlockFlow.Approx.CMGAlmost

/-!
# L10: common budgets for a clustering level

LRW §5.4 with the D19 and D22 routing constants. Take the game
budget for volume n m W, so recursive calls have one round count.
Choose the depth budget before φ. The congestion per split and sink
factor are uniform for the two branches of the split rule.
-/

namespace BlockFlow.Approx.Level

open BlockFlow.Gen BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

/-- The fixed parameters of a level. The capacity lower bound implies
the unit gap on positive degrees required by each game. -/
structure Params (G : Digraph n m) (c : Fin m → ℝ) where
  top : Fin n → ℕ
  W : ℝ
  W_nonneg : 0 ≤ W
  lower : ∀ e, 1 ≤ c e
  upper : ∀ e, c e ≤ W
  δ : ℝ
  δ_pos : 0 < δ

namespace Params

variable (p : Params G c)

/-- Maximum volume of any parent in the level. -/
noncomputable def M : ℝ := n * (m : ℝ) * p.W

/-- Common game length with per-game sign failure at most δ. -/
noncomputable def T : ℕ := cmgRoundBudget n p.M p.δ

/-- After this many strict refinements every remaining cell has zero weight. -/
noncomputable def depth : ℕ := 12 * p.T * halvingsFor p.M (1 / 2)

/-- Per-game sparsity parameter. -/
noncomputable def φ : ℝ := 1 / (208 * (p.depth + 1) * p.T)

/-- Sink factor per split, including the balanced case. -/
noncomputable def η : ℝ := 52 * p.φ * p.T

/-- Congestion of routing the two endpoints of each new boundary. -/
noncomputable def K : ℝ := 4 * p.T + 1

/-- Congestion of mixing the completed child of a repaired cut. -/
noncomputable def mixCost : ℝ := 2 + (1 + 24 * p.φ) * (2 * p.T / p.φ)

/-- Fraction of the parent mass lost per recursive step. -/
noncomputable def loss : ℝ := 1 / (12 * p.T)

-- Sketch: Immediate from the lower bound on capacities and game length.
include p in
theorem pos (e : Fin m) : 0 < c e := lt_of_lt_of_le zero_lt_one (p.lower e)

theorem rounds : 3 ≤ p.T := cmgRoundBudget_ge _ _ _

theorem rounds_real : 3 ≤ (p.T : ℝ) := by exact_mod_cast p.rounds

theorem φ_pos : 0 < p.φ := by
  have := p.rounds_real
  unfold φ
  positivity

theorem η_pos : 0 < p.η := by
  have := p.rounds_real
  have := p.φ_pos
  unfold η
  positivity

theorem K_pos : 0 < p.K := by unfold K; positivity

theorem mixCost_pos : 0 < p.mixCost := by
  have := p.φ_pos
  unfold mixCost
  positivity

-- Sketch: The depth correction in φ only decreases the allowed cut size.
theorem φ_le_loss : p.φ ≤ p.loss := by
  have := p.rounds_real
  apply one_div_le_one_div_of_le (by positivity : 0 < 12 * (p.T : ℝ))
  exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) p.depth])
    (by positivity)

theorem loss_pos : 0 < p.loss := by
  have := p.rounds_real
  unfold loss
  positivity

theorem loss_le : p.loss ≤ 1 / 36 := by
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [p.rounds_real])

-- Sketch: The factors T cancel and the accumulated factor is D/(4(D+1)).
theorem depth_sink : (p.depth : ℝ) * p.η ≤ 1 / 4 := by
  have ht : 0 < (p.T : ℝ) := by linarith [p.rounds_real]
  unfold η φ
  field_simp
  linarith

/-- The game context of any recursive parent. -/
noncomputable def game (A : Finset (Fin n)) : CMGContext G c where
  Ptop := p.top
  A := A
  T := p.T
  φ := p.φ
  cap_pos := p.pos
  degree_gap := cmg_degree_gap_of_cap_one G c p.lower p.top A
  rounds_ge := p.rounds
  phi_pos := p.φ_pos

-- Sketch: Bound every vertex degree by mW, then sum over the parent.
theorem volume_le (A : Finset (Fin n)) : (p.game A).volume A ≤ p.M :=
  cmg_volume_le (p.game A) p.W p.W_nonneg p.upper

-- Sketch: The round count is monotone in the volume argument. The
-- potentially vanishing initial mass also needs at least three rounds.
theorem game_budget (A : Finset (Fin n)) :
    cmgRoundBudget n ((p.game A).volume A) p.δ ≤ (p.game A).T := by
  unfold game T cmgRoundBudget halvingsFor
  have := cmgZeta_pos n
  have := p.δ_pos
  refine max_le_max le_rfl (Nat.mul_le_mul_left _ (Nat.clog_mono_right _ (Nat.ceil_mono ?_)))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (p.volume_le A)
    (Nat.cast_nonneg _)) (by positivity)

end Params
end BlockFlow.Approx.Level
