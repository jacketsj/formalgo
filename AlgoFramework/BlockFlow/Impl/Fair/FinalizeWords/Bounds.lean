import BlockFlow.Impl.Fair.FinalizeWords.Data

/-! # Common-grid obligations inherited from the finalization bound -/

namespace BlockFlow.Impl.Fair.FinalizeWords
open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen WeightLoop
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute
open CMGPrep.EndpointCells

variable {n m L d w l r : ℕ} {p : Data n m L} {a : IterationData ℚ n m}

namespace Valid
variable (h : Valid p a d w l r)
include h

theorem room : d ≤ p.B ∧ Trace.errBits l w ≤ p.B ∧ l+6 ≤ p.B := by
  have hg := h.denominator
  have hw := h.magnitude
  unfold Trace.finalBits Trace.corrBits at hw
  omega

theorem seed_size : GridSize (d+(l+5)) p.seedGrid :=
  h.grid.mul ((show GridSize l p.ε.den from ⟨p.ε.den_pos,h.epsilon.2.le⟩).mul
    (show GridSize 5 24 by constructor <;> decide))

theorem common_size : GridSize p.B p.common :=
  (h.seed_size.mul ((show GridSize (1+l) (Grid.factor p.k) from
    ⟨Grid.factor_pos _,Grid.factor_bound h.rounds⟩).pow (Data.depth m))).mono h.denominator

theorem corr_valid : CorrectionWords.Valid p.corr l r := by
  have hi := h.room.2.2
  exact ⟨h.common_size,(rate_width h.quality).mono (by change 2+l ≤ p.B; omega),
    h.vertices,h.edges,h.rounds,h.shape,h.space,h.solver⟩

theorem scaled : Trace.Scaled p.seedGrid (Trace.errBits l w) p.base (p.ε/24) := by
  have hk : GridValue (p.ε.den*24) l (p.ε/24) := by
    simpa using (GridValue.ofWidth h.epsilon).div_nat 24
  refine ⟨h.capacity.relax (dvd_mul_right _ _) (by unfold Trace.errBits; omega),
    (hk.enlarge (dvd_mul_left _ _)).mono (by unfold Trace.errBits; omega),?_⟩
  intro i
  dsimp only
  rw [mul_comm (p.ε/24)]
  exact ((h.capacity i).mul hk).mono (by unfold Trace.errBits; omega)

theorem corr_room {b : Fin n → ℚ} (hb : evalRat (p.residual a) = some b) :
    CorrectionWords.Room p.corr (p.point b) p.seedGrid (d+(l+5))
      (Trace.errBits l w) l (Data.depth m) := by
  obtain ⟨hd,hw,_⟩ := h.room
  have hs := h.space
  have ht := BalancePass.demand_grid p.s p.t a.value h.state.2
  have hr := Trace.remainder p.G ht h.state.1 h.grid h.edges (W := p.W) (by omega)
  refine ⟨h.scaled,(hr.post _ hb).relax (dvd_mul_right _ _) le_rfl,
    fun _ => GridValue.zero,h.seed_size,dvd_refl _,h.denominator,?_⟩
  have hv := h.magnitude
  unfold Trace.finalBits at hv
  change _ ≤ p.B
  omega

end Valid

end BlockFlow.Impl.Fair.FinalizeWords
