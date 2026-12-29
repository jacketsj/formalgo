import BlockFlow.Impl.Fair.CorrectionWords.Bounds
import BlockFlow.Impl.Fair.BalanceExact

/-! # The live invariant after one successful contraction

One factor pays for both the directed mean and halving. The
residual scan uses the public denominator, while its semantic
output and accumulated total keep the tighter current grid.
-/

namespace BlockFlow.Impl.Fair.CorrectionWords
open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen WeightLoop
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable {n m L D d w l r j : ℕ} {p : Data n m L} {a : Point n m}

def Point.next (a : Point n m) (f : Fin m → ℚ) (b : Fin n → ℚ) : Point n m :=
  ⟨a.scale/2,b,a.total+f⟩

namespace Room

variable (h : Room p a D d w l (j+1)) (v : Valid p l r)
include h

theorem space : d+(1+l) ≤ p.B ∧ Trace.errBits l w ≤ p.B := by
  have hd := h.denominator
  have hw := h.magnitude
  unfold Trace.corrBits at hw
  rw [Nat.mul_succ] at hd hw
  unfold Trace.errBits
  omega

theorem divides_step : D * Grid.factor p.k ∣ p.D := by
  have hd := h.divides
  rw [pow_succ',← Nat.mul_assoc] at hd
  exact (dvd_mul_right _ _).trans hd

include v

theorem grid_step : GridSize (d+(1+l)) (D * Grid.factor p.k) :=
  h.grid.mul (show GridSize (1+l) (Grid.factor p.k) from
    ⟨Grid.factor_pos _,Grid.factor_bound v.rounds⟩)

theorem balance {f : Fin m → ℚ} (hf : Trace.Cells (D*Grid.factor p.k) w f) :
    ∃ b, evalRat (remainderM p.G a.demand f) = some b ∧
      (Balance.output (BalanceWords.input p.G a.demand f p.D p.B p.W)).2 =
        (1,List.ofFn (encode ∘ b)) := by
  have hs := v.space
  obtain ⟨_,hw⟩ := h.room
  exact BalanceWords.exact_output _ _ _ (h.demand.relax h.divides_now (by omega))
    (hf.relax h.divides_step (by omega)) v.grid v.edges (by unfold Trace.errBits; omega)

theorem advance {f : Fin m → ℚ} (hf : Trace.Cells (D*Grid.factor p.k) w f)
    {b : Fin n → ℚ} (hb : evalRat (remainderM p.G a.demand f) = some b) :
    Room p (a.next f b) (D*Grid.factor p.k) (d+(1+l)) (Trace.errBits l w) l j := by
  have hd := h.denominator
  have hw := h.magnitude
  unfold Trace.corrBits at hw
  rw [Nat.mul_succ] at hd hw
  have he := h.space.2
  have hs := v.space
  have hb' := Trace.remainder p.G (h.demand.relax (dvd_mul_right _ _) le_rfl)
    hf (h.grid_step v) v.edges (W := p.W) (by omega)
  refine ⟨h.scaled.halve _,hb'.post _ hb,?_,h.grid_step v,?_,?_,?_⟩
  · intro i
    exact (((h.total i).enlarge (dvd_mul_right _ _)).add (hf i)).mono
      (by unfold Trace.errBits; omega)
  · simpa only [pow_succ',← Nat.mul_assoc] using h.divides
  · omega
  · unfold Trace.corrBits Trace.errBits
    omega

end Room

end BlockFlow.Impl.Fair.CorrectionWords
