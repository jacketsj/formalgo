import BlockFlow.Impl.BuildRat.CutWidthBounds
import BlockFlow.Impl.Build.Width

/-! Trace of the original cut width and residual-numerator scan.
The proof charges every visited incidence and member, including
repetitions and skipped crossings. Membership flags are arbitrary;
the common-denominator invariant needs no geometric cut guarantee. -/

namespace BlockFlow.Impl.BuildRat.CutWidth
open Engine BlockFlow.Gen BlockFlow.Spec

variable {n m J L K P D W V : Nat}
variable {x : IpmIn ℚ n m J L K} (h : SourceWidth x P D W)
variable {bal : Fin n → ℚ} {cap : Fin m → ℚ} {loads : Fin J → ℚ}
variable (hr : ResidualCaps x P D W bal cap loads)
variable (mark : Fin (n+m) → Bool)

private theorem source_mag {a : ℚ} (ha : RatWidth W a) : |a| ≤ (residualMagnitude W : Nat) := by
  apply ha.abs_le.trans
  exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (show W ≤ 10*W+6 by omega))

include h hr in
theorem incidence_checked (v : Fin n) (es : List (Fin m)) (b : Nat) (s : Totals)
    (hs : Bound P D W b s) (hb : b+3*es.length ≤ 2^V) :
    RatChecked (traceWidth W V) (Build.widthInc x cap mark v s.1 s.2.1 s.2.2 es)
      (Bound P D W (b+3*es.length)) := by
  induction es generalizing b s with
  | nil => simpa [Build.widthInc] using (RatChecked.pure (w := traceWidth W V) hs)
  | cons e es ih =>
    have hb₁ : b+1 ≤ 2^V := by simp at hb; omega
    have hb₂ : b+2 ≤ 2^V := by simp at hb; omega
    have hb₃ : b+3 ≤ 2^V := by simp at hb; omega
    have hg := Grids.of_source h
    rw [Build.widthInc]
    try dsimp only
    have hn : RatChecked (traceWidth W V)
        (l3a_cond (decide (x.head e=v)) (l3a_sub s.2.1 (cap e)) s.2.1)
        (fun a => Bound P D W (b+1) (s.1,a,s.2.2)) :=
      checkedCond _ _ (checkedNumSub hg hs hb₁ ((hr.cap_den e).mono (Nat.dvd_mul_right _ _))
        (hr.cap_mag e)) (hs.mono (by omega))
    refine hn.bind ?_
    intro num hn'
    have hw : RatChecked (traceWidth W V)
        (l3a_cond (decide (x.tail e=v) && !mark (l3a_midIdx e))
          (do let a ← l3a_add s.1 (x.flow e); pure (a,true)) (s.1,s.2.2))
        (fun a => Bound P D W (b+2) (a.1,num,a.2)) :=
      checkedCond _ _ (checkedWidthAdd hg hn' (by omega : (b+1)+1 ≤ 2^V) (h.flow_den e)
        (source_mag (h.flow_width e))) (hn'.mono (by omega))
    refine hw.bind ?_
    intro w hw'
    have hsl : RatChecked (traceWidth W V)
        (l3a_cond (decide (x.head e=v) && !mark (l3a_midIdx e))
          (do let a ← l3a_add w.1 (x.slack e); pure (a,true)) w)
        (fun a => Bound P D W (b+3) (a.1,num,a.2)) := by
      have h := checkedWidthAdd hg hw' (by omega : (b+2)+1 ≤ 2^V) (h.slack_den e)
        (source_mag (h.slack_width e))
      exact checkedCond _ _ h (hw'.mono (by omega))
    refine hsl.bind ?_
    intro z hz
    exact (ih (b+3) (z.1,num,z.2) hz (by simp at hb; omega)).weaken fun _ h => h.mono (by simp; omega)

def memberFee (x : IpmIn ℚ n m J L K) (u : Fin (n+m)) : Nat :=
  match finSumFinEquiv.symm u with
  | .inl v => 1+3*(x.inc v).length
  | .inr _ => 3

def fee (x : IpmIn ℚ n m J L K) (us : List (Fin (n+m))) : Nat :=
  (us.map (memberFee x)).sum

include h hr in
theorem scan_checked (us : List (Fin (n+m))) (b : Nat) (s : Totals)
    (hs : Bound P D W b s) (hb : b+fee x us ≤ 2^V) :
    RatChecked (traceWidth W V) (Build.width x bal cap mark s.1 s.2.1 s.2.2 us)
      (Bound P D W (b+fee x us)) := by
  induction us generalizing b s with
  | nil => simpa [fee,Build.width] using (RatChecked.pure (w := traceWidth W V) hs)
  | cons u us ih =>
    have hg := Grids.of_source h
    cases hu : finSumFinEquiv.symm u with
    | inl v =>
      have hble : b+1+3*(x.inc v).length+fee x us ≤ 2^V := by
        simpa [fee,memberFee,hu,Nat.add_assoc] using hb
      rw [Build.width,hu]
      try dsimp only
      refine (checkedNumAdd hg hs (by omega : b+1 ≤ 2^V) (hr.bal_den v) (hr.bal_mag v)).bind ?_
      intro num hn
      refine (incidence_checked h hr mark v (x.inc v) (b+1) (s.1,num,s.2.2) hn (by omega)).bind ?_
      intro z hz
      exact (ih (b+1+3*(x.inc v).length) z hz hble).weaken fun _ h => h.mono (by
        simp [fee,memberFee,hu]; omega)
    | inr e =>
      have hble : b+3+fee x us ≤ 2^V := by simpa [fee,memberFee,hu,Nat.add_assoc] using hb
      rw [Build.width,hu]
      try dsimp only
      refine (checkedNumAdd hg hs (by omega : b+1 ≤ 2^V)
        ((hr.cap_den e).mono (Nat.dvd_mul_right _ _)) (hr.cap_mag e)).bind ?_
      intro num hn
      have hf := checkedWidthAdd hg hn (by omega : (b+1)+1 ≤ 2^V) (h.flow_den e)
        (source_mag (h.flow_width e))
      refine (checkedCond (!mark (l3a_origIdx (x.tail e))) (s.1,s.2.2) hf (hn.mono (by omega))).bind ?_
      intro w hw
      have hsl := checkedWidthAdd hg hw (by omega : (b+1+1)+1 ≤ 2^V) (h.slack_den e)
        (source_mag (h.slack_width e))
      refine (checkedCond (!mark (l3a_origIdx (x.head e))) w hsl (hw.mono (by omega))).bind ?_
      intro z hz
      exact (ih (b+3) (z.1,num,z.2) hz hble).weaken fun _ h => h.mono (by simp [fee,memberFee,hu]; omega)

end BlockFlow.Impl.BuildRat.CutWidth
