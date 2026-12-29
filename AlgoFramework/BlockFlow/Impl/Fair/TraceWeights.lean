import BlockFlow.Impl.Fair.TraceSums
import BlockFlow.Impl.Fair.Weights

/-!
# Adaptive operand bounds for multiplicative weights

Each update multiplies the current weight by a factor determined
by the fresh error and fixed inverse. The factor width is independent
of the weight width. Potentials may be wider but only guide choices.
-/

namespace BlockFlow.Impl.Fair.Trace

open Engine BlockFlow.Spec BlockFlow.Gen

variable {n m L D E w v d l W : ℕ}

def Pair (w : ℕ) (z : ℚ × ℚ) := RatWidth w z.1 ∧ RatWidth w z.2

theorem default_width (h : 1 ≤ w) : RatWidth w default :=
  RatWidth.mono (w := 1) (by unfold RatWidth; decide) h

variable {a b : ℚ}

theorem times (ha : RatWidth w a) (hb : RatWidth v b) (hw : w + v ≤ W) :
    RatRun W (Method.ask (R := OpRet ℚ) (.mul a b)) (RatWidth (w + v)) :=
  RatRun.ask (q := .mul a b) ⟨ha.mono (by omega), hb.mono (by omega)⟩ rfl
    (ha.mul_tight hb)

theorem minus (ha : RatWidth w a) (hb : RatWidth v b) (hw : w + v + 1 ≤ W) :
    RatRun W (Method.ask (R := OpRet ℚ) (.sub a b)) (RatWidth (w + v + 1)) :=
  RatRun.ask (q := .sub a b) ⟨ha.mono (by omega), hb.mono (by omega)⟩ rfl
    (by simpa only [sub_eq_add_neg] using ha.add_tight hb.neg)

theorem plus (ha : RatWidth w a) (hb : RatWidth v b) (hw : w + v + 1 ≤ W) :
    RatRun W (Method.ask (R := OpRet ℚ) (.add a b)) (RatWidth (w + v + 1)) :=
  RatRun.ask (q := .add a b) ⟨ha.mono (by omega), hb.mono (by omega)⟩ rfl
    (ha.add_tight hb)

-- Sketch: Each vertex reads only its own transposed membership list.
theorem potential (rows : RowData n m L) (ms : Vector (List (Fin L)) n)
    {inv : Fin L → ℚ} {z : Fin L → ℚ × ℚ} (hi : ∀ i, RatWidth v (inv i))
    (hz : ∀ i, Pair w (z i)) (hc : w+w+1+v ≤ W)
    (hs : ∀ u : Fin n, 1 + (Buckets.row ms u).length * (w+w+1+v+1) ≤ W) :
    RatRun W (potentialM rows ms 0 inv z) (fun p => ∀ u, RatWidth W (p u)) := by
  have h : ∀ i, RatRun W (coeffM (z i) (inv i)) (RatWidth (w+w+1+v)) := by
    intro i
    unfold coeffM
    refine (minus (hz i).2 (hz i).1 (by omega : w+w+1 ≤ W)).bind fun x hx => ?_
    exact times hx (hi i) hc
  unfold potentialM
  refine (RatRun.gather (default_width (by omega)) h).bind fun f hf => ?_
  exact RatRun.gather (default_width (by omega)) fun u => sparse _ hf (hs u)

/-- Per-round width increment with a common bound for the
inverse and rate, and logarithmic row lengths. -/
def growth (d l w v : ℕ) := d + (l + w) + 1 + 2*v + 2

-- Sketch: The error sum keeps the same grid. Multiply by the cached
-- inverse and rate, then form both signed factors independently.
theorem updateCell {ρ inv : ℚ} (hr : RatWidth v ρ) (hi : RatWidth v inv)
    {f : Fin n → ℚ} (hf : Cells D w f) (hd : GridSize d D)
    (vs : List (Fin n)) (hl : vs.length ≤ 2 ^ l)
    {z : ℚ × ℚ} {k : ℕ} (hz : Pair k z) (hW : k + growth d l w v ≤ W) :
    RatRun W (updateRow 0 1 ρ inv f vs z) (Pair (k + growth d l w v)) := by
  unfold growth at *
  unfold updateRow
  refine (common vs hf hd hl (by omega : d + (l+w) + 1 ≤ W)).bind fun e he => ?_
  have he' := he.width hd
  refine (times he' hi (W := W) (by omega)).bind fun g hg => ?_
  refine (times hr hg (W := W) (by omega)).bind fun q hq => ?_
  refine (minus RatWidth.one hq (W := W) (by omega)).bind fun a ha => ?_
  refine (plus RatWidth.one hq (W := W) (by omega)).bind fun b hb => ?_
  refine (times hz.1 ha (W := W) (by omega)).bind fun x hx => ?_
  refine (times hz.2 hb (W := W) (by omega)).bind fun y hy => ?_
  exact RatRun.pure ⟨hx.mono (by omega), hy.mono (by omega)⟩

-- Sketch: Apply the one-row bound with a shared width.
theorem update (rows : RowData n m L) {ρ : ℚ} {inv : Fin L → ℚ}
    (hr : RatWidth v ρ) (hi : ∀ i, RatWidth v (inv i))
    {f : Fin n → ℚ} (hf : Cells D w f) (hd : GridSize d D)
    (hl : ∀ i, (Buckets.row rows.vertices i).length ≤ 2 ^ l)
    {z : Fin L → ℚ × ℚ} {k : ℕ} (hz : ∀ i, Pair k (z i))
    (hW : k + growth d l w v ≤ W) :
    RatRun W (updateM rows 0 1 ρ inv f z)
      (fun y => ∀ i, Pair (k + growth d l w v) (y i)) := by
  have hp : 1 ≤ k + growth d l w v := by unfold growth; omega
  exact RatRun.gather ⟨default_width hp, default_width hp⟩ fun i =>
    updateCell hr (hi i) hf hd _ (hl i) (hz i) hW

end BlockFlow.Impl.Fair.Trace
