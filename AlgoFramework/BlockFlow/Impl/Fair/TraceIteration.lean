import BlockFlow.Impl.Fair.TraceStep

/-!
# Width of the outer fair-cut iteration

The multiplicative grid factor is fixed before the computation.
The accumulated number of bits therefore grows linearly in
the public step budget, including on early exits.
-/

namespace BlockFlow.Impl.Fair.Trace

open Engine BlockFlow.Spec BlockFlow.Gen

variable {n m L D E w v d l W : ℕ}

variable {B K : ℕ} (G : Digraph n m)
    {p : RouteCall ℚ n m} {c : Fin m → ℚ} {θ η : ℚ}

-- Sketch: Allocate one factor and one magnitude increment
-- per available round, retaining unused increments on early exit.
theorem iterate (hp : Routes W B K p) (s t : Fin n)
    (ht : RatWidth B θ) (he : RatWidth B η)
    (hm : m ≤ 2 ^ l) (hk : K ≤ 2 ^ l) (hw : 4*B + 6 ≤ W)
    (j : ℕ) (hc : Cells D w c) {a : IterationData ℚ n m} (ha : State D w a)
    (hd : GridSize d D)
    (hg : d + (1+l)*j ≤ B) (hv : w + advanceBits l*j ≤ B) :
    RatRun W (iterateM G c s t θ η p j a)
      (fun y => ∀ z, y = some z →
        State (D * Grid.factor K ^ j) (w + advanceBits l*j) z) := by
  induction j generalizing D w d a with
  | zero =>
    rw [iterateM]
    exact RatRun.pure (by simpa using ha)
  | succ j ih =>
    rw [Nat.mul_succ] at hg hv
    rw [iterateM, pow_succ', ← Nat.mul_assoc, Nat.mul_succ,
      Nat.add_comm (advanceBits l * j), ← Nat.add_assoc]
    refine (step G hp s t ht he hc ha hd hm hk (by omega) (by omega) hw).bind fun y hy => ?_
    rcases y with _ | (b | b)
    · exact RatRun.pure (by simp)
    · have hb : State (D * Grid.factor K) (w + advanceBits l) b := hy (.inl b) rfl
      have hz := hb.relax (dvd_mul_right _ (Grid.factor K ^ j))
        (Nat.le_add_right _ (advanceBits l * j))
      exact RatRun.pure (by simpa using hz)
    · have hd' := hd.mul (show GridSize (1+l) (Grid.factor K) from
        ⟨Grid.factor_pos _, Grid.factor_bound hk⟩)
      exact ih (hc.relax (dvd_mul_right _ _) (Nat.le_add_right _ _))
        (hy (.inr b) rfl) hd' (by omega) (by omega)

theorem iteration (hp : Routes W B K p) (s t : Fin n)
    (ht : RatWidth B θ) (he : RatWidth B η)
    (hm : m ≤ 2 ^ l) (hk : K ≤ 2 ^ l) (hw : 4*B + 6 ≤ W)
    (j : ℕ) (hc : Cells D w c) (hd : GridSize d D)
    (hg : d + (1+l)*j ≤ B) (hv : w + advanceBits l*j ≤ B) :
    RatRun W (iterationM G c s t θ η p j)
      (fun y => ∀ z, y = some z →
        State (D * Grid.factor K ^ j) (w + advanceBits l*j) z) := by
  unfold iterationM
  refine literal (zero_width (by omega)) ?_
  exact iterate G hp s t ht he hm hk hw j hc
    ⟨fun _ => GridValue.zero, GridValue.zero⟩ hd hg hv

end BlockFlow.Impl.Fair.Trace
