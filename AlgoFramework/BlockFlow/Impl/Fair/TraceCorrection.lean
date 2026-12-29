import BlockFlow.Impl.Fair.TraceForest
import BlockFlow.Impl.Fair.TraceStep
import BlockFlow.Impl.Fair.GridCorrection

/-!
# Width of geometric residual correction

Each contraction preserves the input magnitude bound for its
selected flow. Computing the next demand adds the logarithm
of the edge count, and combining corrections adds one bit.
At depth zero the postorder mass bound pays for the final route.
-/

namespace BlockFlow.Impl.Fair.Trace

open Engine BlockFlow.Spec BlockFlow.Gen

variable {n m L D E w v d l W : ℕ}

open Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable {c : Fin m → ℚ} {κ η : ℚ} {B K : ℕ} {p : RouteCall ℚ n m}

structure Scaled (D w : ℕ) (c : Fin m → ℚ) (κ : ℚ) : Prop where
  cap : Cells D w c
  factor : GridValue D w κ
  product : Cells D w (fun i => κ * c i)

-- Sketch: Divide each scaled capacity on the current grid
-- by two. The action count is an extra common multiple.
theorem Scaled.halve (h : Scaled D w c κ) (k : ℕ) :
    Scaled (D * Grid.factor k) (errBits l w) c (κ / 2) := by
  have hd : D * 2 ∣ D * Grid.factor k := by
    rw [Grid.factor, ← Nat.mul_assoc]
    exact dvd_mul_right _ _
  have hm : w ≤ errBits l w := by unfold errBits; omega
  have hhalf : ∀ {a : ℚ}, GridValue D w a →
      GridValue (D * Grid.factor k) (errBits l w) (a/2) := by
    intro a ha
    simpa using ((ha.div_nat 2).enlarge hd).mono hm
  refine ⟨h.cap.relax (dvd_mul_right _ _) hm, hhalf h.factor, ?_⟩
  intro i
  dsimp only
  rw [div_mul_eq_mul_div]
  exact hhalf (h.product i)

theorem contract (hp : Routes W B K p) (hc : Scaled D w c κ) (he : RatWidth B η)
    {b : Fin n → ℚ} (hb : Cells D w b) (hd : GridSize B D)
    (hv : w ≤ B) (hw : 4*B + 6 ≤ W) :
    RatRun W (contractM p c κ η b)
      (fun y => ∀ f, y = some f → Cells (D * Grid.factor K) w f) := by
  have hscale : RatRun W (scaleCapsM κ c) (Cells D w) := by
    refine RatRun.gather cell_zero fun e => ?_
    exact RatRun.ask (q := .mul κ (c e))
      ⟨(hc.factor.width hd).mono (by omega), ((hc.cap e).width hd).mono (by omega)⟩
      rfl (hc.product e)
  unfold contractM
  refine hscale.bind fun u hu => ?_
  refine (hp (u := ⟨u,u⟩) (Vector.replicate n false) hd hv hb ⟨hu,hu⟩ hu he).bind
    fun r hr => ?_
  rcases r with _ | (S | f)
  · exact RatRun.pure (by simp)
  · exact RatRun.pure (by simp)
  · have hm : D * Grid.rounds K ∣ D * Grid.factor K := by
      rw [Grid.factor, Nat.mul_comm 2, ← Nat.mul_assoc]
      exact dvd_mul_right _ _
    exact RatRun.pure (by simpa using (hr f rfl).relax hm le_rfl)

def corrBits (l w j : ℕ) := l+w+(l+3)*j

variable (x : Euler.Input n m) (tree : Postorder n m)

-- Sketch: Recurse on the residual after the returned flow,
-- increasing its shared denominator by one stage factor.
theorem correctLoop (hp : Routes W B K p) (he : RatWidth B η)
    (hn : n ≤ 2 ^ l) (hm : m ≤ 2 ^ l) (hk : K ≤ 2 ^ l) (hw : 4*B + 6 ≤ W)
    (j : ℕ) (hc : Scaled D w c κ) {b : Fin n → ℚ} (hb : Cells D w b)
    (hd : GridSize d D) (hg : d + (1+l)*j ≤ B) (hv : corrBits l w j ≤ B) :
    RatRun W (correctLoopM x tree c p 2 η j κ b)
      (fun y => ∀ f, y = some f →
        Cells (D * Grid.factor K ^ j) (corrBits l w j) f) := by
  induction j generalizing D κ w b d with
  | zero =>
    simp only [correctLoopM, pow_zero, Nat.mul_one, corrBits, Nat.mul_zero, Nat.add_zero] at *
    refine (route x tree hb hd hn (W := W) (by omega)).bind fun z hz => ?_
    exact RatRun.pure (by simpa using (show Cells D (l+w) (vectorFn z.value) from hz))
  | succ j ih =>
    have hfg : GridSize (1+l) (Grid.factor K) :=
      ⟨Grid.factor_pos _, Grid.factor_bound hk⟩
    have hd' := hd.mul hfg
    have ht : corrBits l w (j+1) = corrBits l (errBits l w) j + 1 := by
      unfold corrBits errBits
      rw [Nat.mul_succ]
      omega
    rw [Nat.mul_succ] at hg
    rw [ht] at hv
    have hlow : w ≤ corrBits l (errBits l w) j := by unfold corrBits errBits; omega
    rw [correctLoopM, pow_succ', ← Nat.mul_assoc, ht]
    refine (contract hp hc he hb (hd.mono (by omega)) (by omega) hw).bind fun y hy => ?_
    cases y with
    | none => exact RatRun.pure (by simp)
    | some f =>
      have hf := hy f rfl
      have hw' : d + (1+l) + errBits l w ≤ W := by
        unfold corrBits errBits at *
        omega
      refine (remainder (storedGraph x) (hb.relax (dvd_mul_right _ _) le_rfl)
        hf hd' hm hw').bind fun u hu => ?_
      have h2 : RatWidth W 2 := RatWidth.mono (w := 2) (by unfold RatWidth; decide) (by omega)
      refine RatRun.atValue (ratWidthTrace_ask W (.div κ 2)
        ⟨(hc.factor.width hd).mono (by omega), h2⟩) (κ / 2) rfl ?_
      refine (ih (hc.halve K) hu hd' (by omega) (by omega)).bind fun r hr => ?_
      cases r with
      | none => exact RatRun.pure (by simp)
      | some g =>
        have hf' := hf.relax (dvd_mul_right _ (Grid.factor K ^ j)) hlow
        have hfine := hd'.mul (hfg.pow j)
        have hW : d + (1+l) + (1+l)*j + corrBits l (errBits l w) j + 1 ≤ W := by omega
        refine (RatRun.gather cell_zero fun e =>
          add (hf' e) (hr g rfl e) hfine hW).bind fun z hz => ?_
        exact RatRun.pure (by simpa [Cells] using hz)

theorem correct (hp : Routes W B K p) {q : ℚ} (hq : RatWidth v q) (hparam : v+3 ≤ B)
    (hn : n ≤ 2 ^ l) (hm : m ≤ 2 ^ l) (hk : K ≤ 2 ^ l) (hw : 4*B + 6 ≤ W)
    (j : ℕ) (hc : Scaled D w c κ) {b : Fin n → ℚ} (hb : Cells D w b)
    (hd : GridSize d D) (hg : d + (1+l)*j ≤ B) (hv : corrBits l w j ≤ B) :
    RatRun W (correctFlowM x tree c p q κ j b)
      (fun y => ∀ f, y = some f →
        Cells (D * Grid.factor K ^ j) (corrBits l w j) f) := by
  unfold correctFlowM
  have h2 : RatWidth 2 2 := by unfold RatWidth; decide
  refine literal (h2.mono (by omega)) ?_
  refine literal (RatWidth.one.mono (by omega)) ?_
  refine (times h2 hq (W := W) (by omega)).bind fun (den : ℚ) hden => ?_
  have heta : RatWidth B (1 / den) := by
    rw [one_div]
    exact hden.inv.mono (by omega)
  refine (RatRun.ask (q := .div 1 den)
    ⟨RatWidth.one.mono (by omega), hden.mono (by omega)⟩ (w := W) rfl heta).bind fun η he => ?_
  exact correctLoop x tree hp he hn hm hk hw j hc hb hd hg hv

end BlockFlow.Impl.Fair.Trace
