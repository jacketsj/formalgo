import BlockFlow.Impl.Fair.TraceRouting
import BlockFlow.Impl.Fair.Advance

/-!
# Directed residual boxes and cut sums

A threshold multiplication is only compared against the current
flow. Both orientations of the resulting box have at most one
additional magnitude bit and use the current grid.
-/

namespace BlockFlow.Impl.Fair.Trace

open Engine BlockFlow.Spec BlockFlow.Gen

variable {n m L D E w v d l W : ℕ}

variable {a b : ℚ}

/-- Same-grid addition. -/
theorem add (ha : GridValue D w a) (hb : GridValue D w b)
    (hd : GridSize d D) (hw : d + w + 1 ≤ W) :
    RatRun W (Method.ask (R := OpRet ℚ) (.add a b)) (GridValue D (w+1)) :=
  RatRun.ask (q := .add a b) ⟨(ha.width hd).mono hw, (hb.width hd).mono hw⟩ rfl (ha.add hb)

/-- Same-grid subtraction. -/
theorem sub (ha : GridValue D w a) (hb : GridValue D w b)
    (hd : GridSize d D) (hw : d + w + 1 ≤ W) :
    RatRun W (Method.ask (R := OpRet ℚ) (.sub a b)) (GridValue D (w+1)) :=
  RatRun.ask (q := .sub a b) ⟨(ha.width hd).mono hw, (hb.width hd).mono hw⟩ rfl (ha.sub hb)

theorem negate (ha : GridValue D w a) (hd : GridSize d D) (hw : d + w + 1 ≤ W) :
    RatRun W (Method.ask (R := OpRet ℚ) (.sub 0 a)) (GridValue D w) :=
  RatRun.ask (q := .sub 0 a) ⟨zero_width (by omega), (ha.width hd).mono hw⟩ rfl
    (by simpa using ha.neg)

-- Sketch: A frozen edge can only contribute zero. Both branches
-- of the decision use at most one threshold multiplication.
theorem edge (ha : GridValue D w a) (hb : GridValue D w b)
    (hd : GridSize d D) {k : ℚ} (hk : RatWidth v k)
    (s t : Bool) (hw : v + (d + w + 1) ≤ W) :
    RatRun W (boxEdge a b 0 k s t)
      (fun y => GridValue D (w+1) y.1 ∧ GridValue D (w+1) y.2) := by
  have hW : d + w + 1 ≤ W := by omega
  have hm := times hk (ha.width hd) hw
  have hf : RatWidthTrace W (frozenM a b 0 k s t) := by
    unfold frozenM
    split
    · exact hm.trace.bind hm.post fun z hz =>
        ratWidthTrace_ask _ (.le z b) ⟨hz.mono hw,(hb.width hd).mono hW⟩
    · split
      · refine hm.trace.bind hm.post fun z hz => ?_
        have hn := negate hb hd hW
        exact hn.trace.bind hn.post fun y hy =>
          ratWidthTrace_ask _ (.le z y) ⟨hz.mono hw, (hy.width hd).mono hW⟩
      · exact RatTrace.pure _
  unfold boxEdge
  refine RatRun.next hf fun frozen => ?_
  split
  · exact RatRun.pure ⟨GridValue.zero, GridValue.zero⟩
  · refine (sub ha hb hd hW).bind fun x hx => ?_
    exact (add ha hb hd hW).bind fun y hy => RatRun.pure ⟨hx,hy⟩

variable (G : Digraph n m)

theorem box {c f : Fin m → ℚ} (hc : Cells D w c) (hf : Cells D w f)
    (hd : GridSize d D) {θ : ℚ} (ht : RatWidth v θ)
    (S : Vector Bool n) (hw : 1 + v + 1 + (d + w + 1) ≤ W) :
    RatRun W (boxM G c f S θ) (Box D (w+1)) := by
  unfold boxM
  refine literal (zero_width (by omega)) ?_
  refine literal (RatWidth.one.mono (by omega)) ?_
  refine (minus RatWidth.one ht (W := W) (by omega)).bind fun k hk => ?_
  refine (RatRun.gather (P := fun y : ℚ × ℚ =>
    GridValue D (w+1) y.1 ∧ GridValue D (w+1) y.2) ⟨cell_zero, cell_zero⟩
    (fun e => edge (hc e) (hf e) hd hk S[(G.tail e).val] S[(G.head e).val] hw)).bind
    fun y hy => ?_
  exact RatRun.pure ⟨fun e => (hy e).1, fun e => (hy e).2⟩

theorem residual {u : BoxData ℚ m} (hu : Box D w u) (S : Vector Bool n)
    (hd : GridSize d D) (hm : m ≤ 2 ^ l) (hw : d + (l+w) + 1 ≤ W) :
    RatRun W (residualM G u S) (GridValue D (l+w)) := by
  unfold residualM
  refine literal (zero_width (by omega)) ?_
  refine common (List.finRange m) (f := residualVal G u S 0) ?_ hd (by simpa) hw
  intro e
  unfold residualVal
  split_ifs
  · exact hu.1 e
  · exact hu.2 e
  · exact GridValue.zero

theorem uncross {u : BoxData ℚ m} (hu : Box D w u) (S X : Vector Bool n)
    (hd : GridSize d D) (hm : m ≤ 2 ^ l) (hw : d + (l+w) + 1 ≤ W) :
    RatWidthTrace W (uncrossM G u S X) := by
  unfold uncrossM
  have hi := residual G hu (intersect S X) hd hm hw
  have hj := residual G hu (unite S X) hd hm hw
  refine hi.trace.bind hi.post fun x hx => hj.trace.bind hj.post fun y hy => ?_
  exact (ratWidthTrace_ask _ (.le x y)
    ⟨(hx.width hd).mono hw, (hy.width hd).mono hw⟩).next fun _ => RatTrace.pure _

theorem target (s t : Fin n) (ha : GridValue D w a)
    (hd : GridSize d D) (hw : d + w + 1 ≤ W) :
    RatRun W (targetM s t a) (Cells D w) := by
  unfold targetM
  refine literal (zero_width (by omega)) ?_
  refine (negate ha hd hw).bind fun y hy => RatRun.pure ?_
  intro i
  dsimp only
  split_ifs <;> first | exact GridValue.zero | exact hy | exact ha

end BlockFlow.Impl.Fair.Trace
