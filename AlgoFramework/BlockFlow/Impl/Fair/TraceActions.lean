import BlockFlow.Impl.Fair.TraceInflow
import BlockFlow.Impl.Fair.TraceSweep
import BlockFlow.Impl.Fair.TraceWeights
import BlockFlow.Impl.Fair.MWU

/-!
# All-path bounds for directed routing actions

Potentials affect comparisons, while the selected flows always
come from the supplied box. The update factors therefore have a
uniform width even when no successful cut or routing is returned.
-/

namespace BlockFlow.Impl.Fair.Trace

open Engine BlockFlow.Spec BlockFlow.Gen

variable {n m L D E w v d l W : ℕ}

def Box (D w : ℕ) (u : BoxData ℚ m) := Cells D w u.fwd ∧ Cells D w u.back

variable {u : BoxData ℚ m} {b : Fin n → ℚ} {inv : Fin L → ℚ}
    {z : Fin L → ℚ × ℚ} {ρ : ℚ} {r k K : ℕ}

-- Sketch: The comparison selects either the forward capacity
-- or the negated reverse capacity with no arithmetic on potentials.
theorem optimizer (G : Digraph n m) (hu : Box D w u)
    (hd : GridSize d D) (hw : d + w + 1 ≤ W)
    {p : Fin n → ℚ} (hp : ∀ i, RatWidth W (p i)) :
    RatRun W (optimizerM G u 0 p) (Cells D w) := by
  unfold optimizerM
  refine RatRun.gather cell_zero fun e => ?_
  refine RatRun.next (ratWidthTrace_ask W (.le (p (G.head e)) (p (G.tail e)))
    ⟨hp _,hp _⟩) fun h => ?_
  split
  · exact RatRun.ask (q := .sub 0 (u.back e))
      ⟨zero_width (by omega), ((hu.2 e).width hd).mono hw⟩ rfl
      (by simpa only [zero_sub] using (hu.2 e).neg)
  · exact RatRun.pure (hu.1 e)

/-- The small number of rows touching any one vertex controls
the potential sum. The other bounds pay for long grid scans. -/
def responseBits (d l w v r k : ℕ) :=
  (r+1) * (k+k+1+v+1) + d + (l + errBits l w) + 1

variable (G : Digraph n m) (rows : RowData n m L) (ms : Vector (List (Fin L)) n)
    (hu : Box D w u) (hb : Cells D w b) (hi : ∀ i, RatWidth v (inv i))
    (hd : GridSize d D) (hn : n ≤ 2 ^ l) (hm : m ≤ 2 ^ l)
    (hs : ∀ i, (Buckets.row ms i).length ≤ r)

include hu hb hi hd hn hm hs

-- Sketch: Bound the potential first. All subsequent arithmetic
-- uses the chosen box values and the original demand.
theorem response (hz : ∀ i, Pair k (z i)) (hw : responseBits d l w v r k ≤ W) :
    RatRun W (responseM G rows ms u b 0 inv z) (fun y =>
      ∀ a, y = .inr a → Cells D w a.flow ∧ Cells D (errBits l w) a.error) := by
  unfold responseM
  unfold responseBits at hw
  rw [Nat.succ_mul] at hw
  have hl : ∀ i, 1 + (Buckets.row ms i).length * (k+k+1+v+1) ≤ W := by
    intro i
    have h := Nat.mul_le_mul_right (k+k+1+v+1) (hs i)
    omega
  refine (potential rows ms hi hz (by omega) hl).bind fun p hp => ?_
  refine (optimizer G hu hd (by unfold errBits at hw; omega) hp).bind fun f hf => ?_
  refine (remainder G hb hf hd hm (W := W) (by omega)).bind fun err he => ?_
  refine RatRun.next (sweep hp he hd hn (by omega)) fun cut => ?_
  cases cut with
  | some S => exact RatRun.pure (by simp)
  | none => exact RatRun.pure (by simpa using And.intro hf he)

/-- Upper bound with a fixed total width budget for the accumulated
weights across the remaining updates. -/
def weightBits (d l w v r k K : ℕ) :=
  responseBits d l w v r (k + K * growth d l (errBits l w) v)

-- Sketch: Debit one factor width per row at a successful update.
-- Early termination drops the unused budget.
theorem actions (hr : RatWidth v ρ) (hl : ∀ i, (Buckets.row rows.vertices i).length ≤ 2 ^ l)
    (K : ℕ) (hz : ∀ i, Pair k (z i)) (hw : weightBits d l w v r k K ≤ W) :
    RatRun W (runWeightsM G rows ms u b 0 1 ρ inv K z)
      (fun y => ∀ xs, y = .inr xs → xs.length = K ∧ ∀ f ∈ xs, Cells D w f) := by
  induction K generalizing k z with
  | zero =>
    rw [runWeightsM]
    exact RatRun.pure (by simp)
  | succ K ih =>
    rw [runWeightsM]
    let c := growth d l (errBits l w) v
    let t := k + (K+1)*c
    have ht : k + c ≤ t := by unfold t; rw [Nat.succ_mul]; omega
    have hbnd : k + c ≤ W := by
      change responseBits d l w v r t ≤ W at hw
      unfold responseBits at hw
      rw [Nat.succ_mul] at hw
      omega
    have hz' : ∀ i, Pair t (z i) :=
      fun i => ⟨(hz i).1.mono (by omega), (hz i).2.mono (by omega)⟩
    refine (response G rows ms hu hb hi hd hn hm hs hz' hw).bind fun y hy => ?_
    cases y with
    | inl S => exact RatRun.pure (by simp)
    | inr a =>
      obtain ⟨hf, he⟩ := hy a rfl
      refine (update rows hr hi he hd hl hz hbnd).bind fun z' hz' => ?_
      have hnext : weightBits d l w v r (k+c) K ≤ W := by
        unfold weightBits at *
        rw [Nat.succ_mul] at hw
        unfold c
        convert hw using 2
        omega
      refine (ih hz' hnext).bind fun out hout => ?_
      cases out with
      | inl S => exact RatRun.pure (by simp)
      | inr xs =>
        obtain ⟨hl', he'⟩ := hout xs rfl
        exact RatRun.pure (by simpa [hl', hf] using he')

end BlockFlow.Impl.Fair.Trace
