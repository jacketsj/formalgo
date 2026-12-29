import BlockFlow.Impl.Fair.TraceBox
import BlockFlow.Impl.Fair.TraceRoutes
import BlockFlow.Impl.Fair.GridWidth

/-!
# Growth in one outer fair iteration

The same width bound handles a cut, an updated flow, a stopped
iteration, or a failed request. Only the flow branch can increase
the stored magnitudes.
-/

namespace BlockFlow.Impl.Fair.Trace

open Engine BlockFlow.Spec BlockFlow.Gen

variable {n m L D E w v d l W : ℕ}

variable {B K : ℕ}

def State (D w : ℕ) (a : IterationData ℚ n m) :=
  Cells D w a.flow ∧ GridValue D w a.value

theorem State.relax {a : IterationData ℚ n m} (h : State D w a)
    (he : D ∣ E) (hv : w ≤ v) : State E v a :=
  ⟨h.1.relax he hv, (h.2.enlarge he).mono hv⟩

theorem Box.relax {u : BoxData ℚ m} (h : Box D w u)
    (he : D ∣ E) (hv : w ≤ v) : Box E v u :=
  ⟨h.1.relax he hv, h.2.relax he hv⟩

theorem half {a : ℚ} (ha : GridValue D w a) (hd : GridSize d D)
    (hw : d + w + 2 ≤ W) :
    RatRun W (Method.ask (R := OpRet ℚ) (.div a 2)) (GridValue (D * 2) w) :=
  RatRun.ask (q := .div a 2)
    ⟨(ha.width hd).mono (by omega), RatWidth.mono (w := 2)
      (by unfold RatWidth; decide) (by omega)⟩ rfl
    (by simpa using ha.div_nat 2)

variable (G : Digraph n m)

-- Sketch: An uncrossing only changes the cut. A routed action
-- adds one same-grid term to each cell and the retained value.
theorem advance {a : IterationData ℚ n m} (ha : State D w a) {u : BoxData ℚ m}
    (hu : Box D w u) {τ : ℚ} (ht : GridValue D w τ)
    (y : Sum (Vector Bool n) (Fin m → ℚ))
    (hy : ∀ f, y = .inr f → Cells D w f)
    (hd : GridSize d D) (hm : m ≤ 2 ^ l) (hw : d + (l+w) + 1 ≤ W) :
    RatRun W (advanceM G a u τ y) (State D (w+1)) := by
  cases y with
  | inl X =>
    rw [advanceM]
    refine RatRun.next (uncross G hu a.cut X hd hm hw) fun _ => ?_
    exact RatRun.pure ⟨ha.1.relax dvd_rfl (Nat.le_succ _), ha.2.mono (Nat.le_succ _)⟩
  | inr f =>
    rw [advanceM]
    have hW : d + w + 1 ≤ W := by omega
    refine (RatRun.gather cell_zero fun e =>
      add (ha.1 e) (hy f rfl e) hd hW).bind fun _ hf => ?_
    exact (add ha.2 ht hd hW).bind fun _ hv => RatRun.pure ⟨hf, hv⟩

variable {p : RouteCall ℚ n m} {c : Fin m → ℚ} {θ η : ℚ}

/-- A residual cut sum gains l bits, the box and the state
addition each cost one further bit. -/
def advanceBits (l : ℕ) := l+2

-- Sketch: Promote the demand, box and capacities to the doubled
-- grid and apply the uniform routing theorem. Lift a stopped
-- state by divisibility into the same final grid.
theorem step (hp : Routes W B K p) (s t : Fin n)
    (ht : RatWidth B θ) (he : RatWidth B η)
    (hc : Cells D w c) {a : IterationData ℚ n m} (ha : State D w a)
    (hd : GridSize d D) (hm : m ≤ 2 ^ l) (hk : K ≤ 2 ^ l)
    (hg : d + (1+l) ≤ B) (hv : w + advanceBits l ≤ B) (hw : 4*B + 6 ≤ W) :
    RatRun W (stepM G c s t θ η p a)
      (fun y => ∀ z, y = some z →
        State (D * Grid.factor K) (w + advanceBits l) (Sum.elim id id z)) := by
  unfold advanceBits at *
  unfold stepM
  have h1 : D ∣ D * Grid.factor K := dvd_mul_right _ _
  refine (box G hc ha.1 hd ht a.cut (W := W) (by omega)).bind fun u hu => ?_
  refine (residual G hu a.cut hd hm (W := W) (by omega)).bind fun res hres => ?_
  refine literal (zero_width (by omega)) ?_
  refine RatRun.next (ratWidthTrace_ask W (.le res 0)
    ⟨(hres.width hd).mono (by omega), zero_width (by omega)⟩) fun stopped => ?_
  split
  · have hz := ha.relax h1 (show w ≤ w + (l+2) by omega)
    exact RatRun.pure (by simpa using hz)
  · refine literal (RatWidth.mono (w := 2) (by unfold RatWidth; decide) (by omega)) ?_
    refine (half hres hd (W := W) (by omega)).bind fun τ hτ => ?_
    have hd' := hd.mul (show GridSize 1 2 by constructor <;> decide)
    refine (target s t hτ hd' (W := W) (by omega)).bind fun b hb => ?_
    let z := l+(w+1)
    have hu' := hu.relax (dvd_mul_right D 2) (show w+1 ≤ z by unfold z; omega)
    have hc' := hc.relax (dvd_mul_right D 2) (show w ≤ z by unfold z; omega)
    refine (hp a.cut (hd'.mono (by omega)) (by unfold z; omega : z ≤ B)
      hb hu' hc' he).bind fun y hy => ?_
    cases y with
    | none => exact RatRun.pure (by simp)
    | some out =>
      have h2 : D * 2 ∣ D * Grid.factor K := by
        rw [Grid.factor, ← Nat.mul_assoc]
        exact dvd_mul_right _ _
      have hd'' := hd.mul (show GridSize (1+l) (Grid.factor K) from
        ⟨Grid.factor_pos _, Grid.factor_bound hk⟩)
      have hout : ∀ f, out = .inr f → Cells (D * Grid.factor K) z f := by
        intro f hf
        rw [Grid.factor, ← Nat.mul_assoc]
        exact hy f (congrArg some hf)
      refine (advance G (ha.relax h1 (show w ≤ z by unfold z; omega))
        (hu'.relax h2 le_rfl) (hτ.enlarge h2) out hout hd'' hm
        (W := W) (by unfold z; omega)).bind fun v hv' => ?_
      rw [show w + (l+2) = z+1 by unfold z; omega]
      exact RatRun.pure (by simpa using hv')

end BlockFlow.Impl.Fair.Trace
