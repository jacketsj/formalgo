import BlockFlow.Impl.BuildRat.SweepWidthTrace

/-! Common-denominator bounds for records created by one exact cut,
independently of the state invariant or the eventual prefix arrays. -/

namespace BlockFlow.Impl.BuildRat
open Engine BlockFlow.Gen BlockFlow.Spec

variable {n m J L K : Nat}
variable {x : IpmIn ℚ n m J L K}
variable {P D W V : Nat}

/-- All magnitudes in one forward column share a denominator. -/
def ColumnOK {N p q : Nat} (s : Build.Tables ℚ N p q) (j : Fin p) (den C : Nat) : Prop :=
  ∀ z ∈ s.view.2 j, Denom den z.2 ∧ |z.2| ≤ (2^C : Nat)

/-- Each column has its own bounded common denominator. -/
def ColumnCaps {N p q : Nat} (s : Build.Tables ℚ N p q) (C : Nat) : Prop :=
  ∀ j, ∃ den, 0 < den ∧ den ≤ 2^C ∧ ColumnOK s j den C

/-- A sequence of inserts preserves the active column's denominator
and leaves every other column untouched. -/
def ColumnStep {N p q : Nat} (j : Fin p) (den C : Nat)
    (s t : Build.Tables ℚ N p q) : Prop :=
  ColumnOK t j den C ∧ ∀ k, k ≠ j → t.view.2 k = s.view.2 k

namespace ColumnStep
variable {N p q : Nat} {s t u : Build.Tables ℚ N p q} {j : Fin p} {den C : Nat}

theorem refl (h : ColumnOK s j den C) : ColumnStep j den C s s := ⟨h,fun _ _ => rfl⟩

theorem trans (h : ColumnStep j den C s t) (ht : ColumnStep j den C t u) :
    ColumnStep j den C s u :=
  ⟨ht.1,fun k hk => (ht.2 k hk).trans (h.2 k hk)⟩

theorem push (h : ColumnOK s j den C) (i : Fin N) (b : Fin q) (v a : ℚ)
    (hd : Denom den a) (hm : |a| ≤ (2^C : Nat)) :
    ColumnStep j den C s (s.push i j b v a) := by
  constructor
  · intro z hz
    simp only [Build.Tables.view_push,Function.update_self] at hz
    rcases List.mem_append.mp hz with hz | hz
    · exact h z hz
    · have he : z = (b,a) := List.mem_singleton.mp hz
      subst z
      exact ⟨hd,hm⟩
  · intro k hk
    simp only [Build.Tables.view_push,Function.update_of_ne hk]

end ColumnStep

private theorem postCond {A : Type} {a : A} {m : Method (OpRet ℚ) A} {Q : A → Prop}
    (b : Bool) (h : RatPost m Q) (ha : Q a) : RatPost (l3a_cond b m a) Q := by
  cases b
  · exact RatPost.pure ha
  · exact h

private theorem cross_post {C den : Nat} (s : Build.Entries ℚ m J L K) (k : Fin L)
    (a d : ℚ) (ha : Denom P a) (hd : Denom den d⁻¹)
    (hm : |a/d| ≤ (2^C : Nat)) (hs : ColumnOK s (l3a_pCut k) (P*den) C)
    (i : Fin (m+(m+J))) (b : Fin (m+(m+K))) :
    RatPost (do
      let v ← l3a_div a d
      let av ← l3a_abs v
      pure (s.push i (l3a_pCut k) b v av)) (ColumnStep (l3a_pCut k) (P*den) C s) := by
  refine RatPost.atValue (p := l3a_div a d) (a/d) rfl ?_
  refine RatPost.atValue (p := l3a_abs (a/d)) |a/d| rfl ?_
  refine RatPost.pure (ColumnStep.push hs i b _ _ ?_ ?_)
  · rw [div_eq_mul_inv]
    exact (ha.mul hd).abs
  · simpa using hm

private theorem scatterInc_post {C den : Nat} (h : SourceWidth x P D W)
    (k : Fin L) (mark : Fin (n+m)→Bool) (d : ℚ) (hd : Denom den d⁻¹)
    (hf : ∀ e, |x.flow e/d| ≤ (2^C : Nat)) (hl : ∀ e, |x.slack e/d| ≤ (2^C : Nat))
    (v : Fin n) (s : Build.Entries ℚ m J L K) (es : List (Fin m))
    (hs : ColumnOK s (l3a_pCut k) (P*den) C) :
    RatPost (Build.scatterInc x k mark d v s es) (ColumnStep (l3a_pCut k) (P*den) C s) := by
  induction es generalizing s with
  | nil => exact RatPost.pure (ColumnStep.refl hs)
  | cons e es ih =>
    rw [Build.scatterInc]
    refine (postCond _ (cross_post s k _ _ (h.flow_den e) hd (hf e) hs _ _) (ColumnStep.refl hs)).bind ?_
    intro a ha
    refine (postCond _ (cross_post a k _ _ (h.slack_den e) hd (hl e) ha.1 _ _) (ColumnStep.refl ha.1)).bind ?_
    intro b hb
    exact (ih b hb.1).mono (fun _ ht => (ha.trans hb).trans ht)

theorem scatter_post {C den : Nat} (h : SourceWidth x P D W)
    (k : Fin L) (mark : Fin (n+m)→Bool) (w d : ℚ) (hw : Denom den w⁻¹) (hd : Denom den d⁻¹)
    (hf : ∀ e, |x.flow e/w| ≤ (2^C : Nat)) (hl : ∀ e, |x.slack e/w| ≤ (2^C : Nat))
    (hfd : ∀ e, |x.flow e/d| ≤ (2^C : Nat)) (hld : ∀ e, |x.slack e/d| ≤ (2^C : Nat))
    (s : Build.Entries ℚ m J L K) (us : List (Fin (n+m)))
    (hs : ColumnOK s (l3a_pCut k) (P*den) C) :
    RatPost (Build.scatter x k mark w d s us) (ColumnStep (l3a_pCut k) (P*den) C s) := by
  induction us generalizing s with
  | nil => exact RatPost.pure (ColumnStep.refl hs)
  | cons u us ih =>
    rw [Build.scatter]
    split
    · refine (scatterInc_post h k mark d hd hfd hld _ s _ hs).bind ?_
      intro a ha
      exact (ih a ha.1).mono (fun _ ht => ha.trans ht)
    · rename_i e he
      refine (postCond _ (cross_post s k _ _ (h.flow_den e) hw (hf e) hs _ _) (ColumnStep.refl hs)).bind ?_
      intro a ha
      refine (postCond _ (cross_post a k _ _ (h.slack_den e) hw (hl e) ha.1 _ _) (ColumnStep.refl ha.1)).bind ?_
      intro b hb
      exact (ih b hb.1).mono (fun _ ht => (ha.trans hb).trans ht)

/-- One newly visited cut creates a bounded common-denominator column.
All previously visited columns retain their precise values. -/
theorem cut_column (h : SourceWidth x P D W) {bal : Fin n→ℚ} {cap : Fin m→ℚ} {loads : Fin J→ℚ}
    (hr : ResidualCaps x P D W bal cap loads) (k : Fin L) (mark : Fin (n+m)→Bool)
    (s : Build.Entries ℚ m J L K) (hfee : CutWidth.fee x (x.cuts k) ≤ 2^V)
    (he : s.view.2 (l3a_pCut k) = []) :
    RatPost (Build.cut x bal cap k 0 mark s) (fun z =>
      ∃ den, 0 < den ∧ den ≤ 2^(sweepTraceWidth W V) ∧
        ColumnStep (l3a_pCut k) den (sweepTraceWidth W V) s z.2) := by
  let C := CutWidth.traceWidth W V
  let T := sweepTraceWidth W V
  have hWC : W ≤ C := by unfold C CutWidth.traceWidth; omega
  have h0 : CutWidth.Bound P D W 0 (0,0,false) :=
    ⟨Denom.zero _,Denom.zero _,by simp [CutWidth.Magnitude],by simp [CutWidth.Magnitude]⟩
  have hs := CutWidth.scan_checked h hr mark (x.cuts k) 0 (0,0,false) h0 (by simpa using hfee)
  unfold Build.cut
  refine hs.result.bind ?_
  intro st hst
  have hw : RatWidth C st.1 := hst.widthWidth (CutWidth.Grids.of_source h) (by omega)
  apply RatPost.next
  intro _
  cases hb : (x.cuts k).isEmpty
  · simp only [Bool.not_false,l3a_cond,if_true]
    refine RatPost.atValue (p := l3a_sub 0 st.1) (0-st.1) rfl ?_
    let den := st.1⁻¹.den
    have hd : Denom den st.1⁻¹ := dvd_rfl
    have hd' : Denom den (0-st.1)⁻¹ := by
      rw [zero_sub, inv_neg]
      exact hd.neg
    have hden : P*den ≤ 2^T := by
      have hh : den ≤ 2^C := hw.inv.2.le
      apply (show P*den ≤ 2^(W+C) by rw [Nat.pow_add]; exact Nat.mul_le_mul h.grid_le hh).trans
      exact Nat.pow_le_pow_right (by decide) (by unfold T sweepTraceWidth C CutWidth.traceWidth; omega)
    have hmag (a : ℚ) (ha : RatWidth W a) (d : ℚ) (hd : RatWidth C d) : |a/d| ≤ (2^T : Nat) :=
      ((ha.div hd).mono (by unfold T sweepTraceWidth C CutWidth.traceWidth; omega)).abs_le
    have hn : RatWidth C (0-st.1) := by simpa using hw.neg
    refine (scatter_post h k mark _ _ hd hd' (fun e => hmag _ (h.flow_width e) _ hw)
      (fun e => hmag _ (h.slack_width e) _ hw) (fun e => hmag _ (h.flow_width e) _ hn)
      (fun e => hmag _ (h.slack_width e) _ hn) s _ (by intro z hz; rw [he] at hz; exact False.elim (List.not_mem_nil hz))).bind ?_
    intro a ha
    exact RatPost.pure ⟨P*den,Nat.mul_pos h.grid_pos (Rat.den_pos _),hden,ha⟩
  · simp only [Bool.not_true,l3a_cond,Bool.false_eq_true,if_false,pure_bind]
    apply RatPost.pure
    exact ⟨1,by decide,Nat.one_le_two_pow,ColumnStep.refl (by intro z hz; rw [he] at hz; exact False.elim (List.not_mem_nil hz))⟩

end BlockFlow.Impl.BuildRat
