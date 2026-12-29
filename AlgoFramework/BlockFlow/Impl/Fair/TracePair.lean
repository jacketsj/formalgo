import BlockFlow.Impl.Fair.TraceBudget
import BlockFlow.Impl.Fair.TraceFinalize

/-!
# Explicit fair pair width bound

The operand allowance depends on the two public action counts,
the number of outer stages, row overlap and input bit bound.
No success predicate or real-valued capacity invariant is needed.
-/

namespace BlockFlow.Impl.Fair.Trace

open Engine BlockFlow.Spec BlockFlow.Gen

variable {n m L D E w v d l W : ℕ}

open Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable {B N r : ℕ} {ε q : ℚ}

-- Sketch: Widths of the integer constants are fixed. The count
-- field fits in N+1 bits even without a separate count bound.
theorem params (he : RatWidth w ε) (hq : RatWidth w q)
    (hb : 2*w + N + 6 ≤ B) (hw : B ≤ W) :
    RatRun W (pairParamsM ε q N) (Pair B) := by
  have h4 : RatWidth 3 4 := by unfold RatWidth; decide
  have h24 : RatWidth 5 24 := by unfold RatWidth; decide
  have hn := RatWidth.ofNat (Nat.lt_two_pow_self (n := N)).le
  unfold pairParamsM
  refine literal (h4.mono (by omega)) ?_
  refine (divide he h4 (W := W) (by omega)).bind fun θ ht => ?_
  refine literal (h24.mono (by omega)) ?_
  refine literal (hn.mono (by omega)) ?_
  refine (times h24 hn (W := W) (by omega)).bind fun a ha => ?_
  refine (times ha hq (W := W) (by omega)).bind fun den hd => ?_
  refine (divide he hd (W := W) (by omega)).bind fun η hη => ?_
  exact RatRun.pure ⟨ht.mono (by omega),hη.mono (by omega)⟩

-- Sketch: The forest only compares original capacities.
theorem forest (x : Euler.Input n m) {c : Fin m → ℚ} (hc : ∀ e, RatWidth W (c e)) :
    RatWidthTrace W (maxForestM x c) := by
  unfold maxForestM Method.sortPlanM
  refine RatTrace.next ?_ fun _ => RatTrace.pure _
  refine (sortSized_trace _ ?_ _ _).next fun _ => RatTrace.pure _
  intro i j
  exact ratWidthTrace_ask _ (.le (c j) (c i)) ⟨hc j, hc i⟩

-- Sketch: Each correction level adds a linear number of bits
-- in w and there are at most w levels.
theorem budget (a : FairCounts) (hm : m ≤ 2^w) :
    2*w + a.outer + 6 ≤ fairMassBits w a ∧
    w + (1+w)*a.outer + (w+5) + (1+w)*Nat.clog 2 m ≤ fairMassBits w a ∧
    finalBits w (w + advanceBits w * a.outer) (Nat.clog 2 m) ≤ fairMassBits w a := by
  have hj := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr hm
  have hj' := Nat.mul_le_mul_left w hj
  unfold fairMassBits finalBits corrBits errBits advanceBits
  ring_nf at *
  omega

-- Sketch: Apply both directed bounds with the same shape proof.
-- The two counts can differ. The intermediate forest sees only
-- original inputs and the correction starts on the iteration grid.
theorem pair (x : Euler.Input n m) (rows : RowData n m L) (a : FairCounts)
    {c : Fin m → ℚ} (hc : Cells D w c) (s t : Fin n) (hd : GridSize w D)
    (he : RatWidth w ε) (hq : RatWidth w q) (hn : n ≤ 2^w) (hm : m ≤ 2^w)
    (hk : a.residual ≤ 2^w) (hj : a.correction ≤ 2^w)
    (hs : ∀ S, Shape (rows.extend (storedGraph x) S) w r) :
    RatRun (fairBits w r a) (pairFromCountsM x rows a c s t ε q)
      (fun y => ∀ S f, y = some (S,f) →
        Cells (Grid.outputGrid D m a ε) (fairMassBits w a) f) := by
  let B := fairMassBits w a
  let W := fairBits w r a
  have hw : 4*B+6 ≤ W := by dsimp only [W, fairBits, B]; omega
  have h1 : Routes W B a.residual (routingM (storedGraph x) rows a.residual) := routes (storedGraph x) rows hs hn hm hk
    (B := B) (W := W) (by dsimp only [W, fairBits, B]; omega)
  have h2 : Routes W B a.correction (routingM (storedGraph x) rows a.correction) := routes (storedGraph x) rows hs hn hm hj
    (B := B) (W := W) (by dsimp only [W, fairBits, B]; omega)
  obtain ⟨hp,hg,hv⟩ := budget a hm
  have hmag : w + advanceBits w * a.outer ≤ B := by
    unfold finalBits corrBits errBits at hv
    unfold B
    omega
  have hsize : w + (1+w)*a.outer ≤ B := by unfold B; omega
  have hfg : GridSize (1+w) (Grid.factor a.residual) :=
    ⟨Grid.factor_pos _,Grid.factor_bound hk⟩
  have hd' := hd.mul (hfg.pow a.outer)
  have hc' := hc.relax (dvd_mul_right _ (Grid.factor a.residual ^ a.outer))
    (Nat.le_add_right w (advanceBits w * a.outer))
  unfold pairFromCountsM pairMWith
  refine (params he hq hp (W := W) (by unfold B at hw; omega)).bind fun z hz => ?_
  refine (iteration (storedGraph x) h1 s t hz.1 hz.2 hm hk hw a.outer hc hd
    hsize hmag).bind fun y hy => ?_
  cases y with
  | none => exact RatRun.pure (by simp)
  | some u =>
    refine RatRun.next (forest x (W := W) (fun i =>
      ((hc i).width hd).mono (by unfold B at hw; omega))) fun tree => ?_
    refine (finalize x tree.value hc' h2 s t he hq (hy u rfl) hd' hn hm hj hg hv hw).bind
      fun z h => ?_
    cases z with
    | none => exact RatRun.pure (by simp)
    | some f =>
      have hf := (h f rfl).relax dvd_rfl hv
      exact RatRun.pure (by simpa [Grid.outputGrid] using hf)

end BlockFlow.Impl.Fair.Trace
