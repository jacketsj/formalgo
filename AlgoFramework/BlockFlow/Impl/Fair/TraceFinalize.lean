import BlockFlow.Impl.Fair.TraceCorrection
import BlockFlow.Impl.Fair.TraceIteration

/-!
# Operand and flow bounds at final correction

The reserved fraction is introduced once. Correction uses
the resulting shared denominator and one explicit factor per
level. The final rescaling contributes a single denominator
from the accuracy parameter.
-/

namespace BlockFlow.Impl.Fair.Trace

open Engine BlockFlow.Spec BlockFlow.Gen

variable {n m L D E w v d l W : ℕ}

open Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable {ε q : ℚ} {B K : ℕ}

theorem divide {a b : ℚ} (ha : RatWidth w a) (hb : RatWidth v b) (hw : w + v ≤ W) :
    RatRun W (Method.ask (R := OpRet ℚ) (.div a b)) (RatWidth (w + v)) :=
  RatRun.ask (q := .div a b) ⟨ha.mono (by omega),hb.mono (by omega)⟩ rfl
    (by rw [div_eq_mul_inv]; exact ha.mul_tight hb.inv)

-- Sketch: Keep the reciprocal's exact denominator, even if the
-- original parameter is zero or the denominator vanishes.
theorem rescale (he : RatWidth l ε) {f r : Fin m → ℚ} (hf : Cells D w f)
    (hr : Cells D w r) (hd : GridSize d D) (hs : l + 6 ≤ W) (hw : d+w+2 ≤ W) :
    RatRun W (rescaleM ε f r) (Cells (D * (Grid.shrink ε).den) ((w+1)+(l+6))) := by
  unfold rescaleM
  have h8 : RatWidth 4 8 := by unfold RatWidth; decide
  have ho := RatWidth.one.mono (show 1 ≤ W by omega)
  refine literal ho ?_
  refine literal (h8.mono (by omega)) ?_
  have hpart : RatWidth (l+4) (ε/8) := by
    rw [div_eq_mul_inv]
    exact he.mul_tight h8.inv
  refine RatRun.atValue (ratWidthTrace_ask W (.div ε 8)
    ⟨he.mono (by omega), h8.mono (by omega)⟩) (ε/8 : ℚ) rfl ?_
  have hden := RatWidth.one.add_tight hpart
  refine RatRun.atValue (ratWidthTrace_ask W (.add 1 (ε/8))
    ⟨ho, hpart.mono (by omega)⟩) (1+ε/8 : ℚ) rfl ?_
  have hsh : RatWidth (l+6) (Grid.shrink ε) := by
    rw [Grid.shrink, one_div]
    exact hden.inv.mono (by omega)
  refine RatRun.atValue (ratWidthTrace_ask W (.div 1 (1+ε/8))
    ⟨ho, hden.mono (by omega)⟩) (Grid.shrink ε) rfl ?_
  refine RatRun.gather cell_zero fun e => ?_
  refine (add (hf e) (hr e) hd (W := W) (by omega)).bind fun (a : ℚ) ha => ?_
  refine RatRun.ask (q := .mul (Grid.shrink ε) a)
    ⟨hsh.mono hs, (ha.width hd).mono (by omega)⟩ rfl ?_
  rw [mul_comm (Grid.shrink ε)]
  exact ha.mul (GridValue.ofWidth hsh)

def finalBits (l w j : ℕ) := corrBits l (errBits l w) j + 1 + (l+6)

-- Sketch: Introduce the reserved fraction on the product grid,
-- keeping the accumulated flow and residual on that same grid.
theorem finalize (x : Euler.Input n m) (tree : Postorder n m)
    {c : Fin m → ℚ} (hc : Cells D w c) {p : RouteCall ℚ n m} (hp : Routes W B K p)
    (s t : Fin n) (he : RatWidth l ε) (hq : RatWidth l q)
    {a : IterationData ℚ n m} (ha : State D w a) (hd : GridSize d D)
    (hn : n ≤ 2^l) (hm : m ≤ 2^l) (hk : K ≤ 2^l)
    (hg : d + (l+5) + (1+l)*Nat.clog 2 m ≤ B)
    (hv : finalBits l w (Nat.clog 2 m) ≤ B) (hw : 4*B + 6 ≤ W) :
    RatRun W (finalizeM x tree c p s t ε q a)
      (fun y => ∀ f, y = some f →
        Cells (Grid.finalGrid D K m ε) (finalBits l w (Nat.clog 2 m)) f) := by
  have hlow : w ≤ corrBits l (errBits l w) (Nat.clog 2 m) := by
    unfold corrBits errBits
    omega
  unfold finalBits at hv
  unfold finalizeM
  refine (target s t ha.2 hd (W := W) (by omega)).bind fun b hb => ?_
  refine (remainder (storedGraph x) hb ha.1 hd hm (W := W)
    (by unfold errBits; omega)).bind fun u hu => ?_
  have h24 : RatWidth 5 24 := by unfold RatWidth; decide
  refine literal (h24.mono (by omega)) ?_
  refine RatRun.atValue (ratWidthTrace_ask W (.div ε 24)
    ⟨he.mono (by omega), h24.mono (by omega)⟩) (ε/24 : ℚ) rfl ?_
  have hgε : GridSize l ε.den := ⟨ε.den_pos, he.2.le⟩
  have hds := hd.mul (hgε.mul (show GridSize 5 24 by constructor <;> decide))
  have hκ : GridValue (ε.den * 24) l (ε / 24) := by
    simpa using (GridValue.ofWidth he).div_nat 24
  have hdiv := dvd_mul_right D (ε.den * 24)
  have hs : Scaled (D * (ε.den * 24)) (errBits l w) c (ε / 24) := by
    refine ⟨hc.relax hdiv (by unfold errBits; omega),
      (hκ.enlarge (dvd_mul_left _ _)).mono (by unfold errBits; omega), ?_⟩
    intro i
    dsimp only
    rw [mul_comm (ε / 24)]
    exact ((hc i).mul hκ).mono (by unfold errBits; omega)
  refine (correct x tree hp hq (by omega) hn hm hk hw (Nat.clog 2 m) hs
    (hu.relax hdiv le_rfl) hds hg (by omega)).bind fun y hy => ?_
  cases y with
  | none => exact RatRun.pure (by simp)
  | some r =>
    have hfg : GridSize (1+l) (Grid.factor K) := ⟨Grid.factor_pos _, Grid.factor_bound hk⟩
    have hd' := hds.mul (hfg.pow (Nat.clog 2 m))
    have hf := ha.1.relax (hdiv.trans (dvd_mul_right _ (Grid.factor K ^ Nat.clog 2 m))) hlow
    refine (rescale he hf (hy r rfl) hd' (W := W) (by omega) (by omega)).bind fun f h => ?_
    exact RatRun.pure (by simpa [Grid.finalGrid,finalBits] using h)

end BlockFlow.Impl.Fair.Trace
