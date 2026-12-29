import BlockFlow.Impl.BuildRat.CutColumnCaps

/-! The cut and load sweeps leave bounded common denominators in every
column, on the actual rational execution. The load-column denominator
includes the fixed quarter; all flow entries share the same normalization. -/

namespace BlockFlow.Impl.BuildRat
open Engine BlockFlow.Gen BlockFlow.Spec

variable {n m J L K : Nat}
variable {x : IpmIn ℚ n m J L K}
variable {P D W V : Nat}

theorem ColumnCaps.empty {N p q C : Nat} :
    ColumnCaps (Build.Tables.empty : Build.Tables ℚ N p q) C := by
  intro j
  refine ⟨1,by decide,Nat.one_le_two_pow,?_⟩
  intro z hz
  simp only [Build.Tables.view,Build.Tables.empty,Buckets.forward_empty] at hz
  exact False.elim (List.not_mem_nil hz)

theorem ColumnStep.caps {N p q C den : Nat} {s t : Build.Tables ℚ N p q} {j : Fin p}
    (h : ColumnStep j den C s t) (hd : 0 < den) (hD : den ≤ 2^C)
    (hs : ColumnCaps s C) : ColumnCaps t C := by
  intro k
  by_cases hk : k = j
  · subst k
    exact ⟨den,hd,hD,h.1⟩
  · obtain ⟨d,hp,hw,hcol⟩ := hs k
    refine ⟨d,hp,hw,?_⟩
    unfold ColumnOK at *
    rw [h.2 k hk]
    exact hcol

private theorem cut_inj : Function.Injective (l3a_pCut (J := J) : Fin L → Fin (L+J)) := by
  intro a b h
  have he := congrArg finSumFinEquiv.symm h
  simpa [l3a_pCut] using he

private theorem load_ne_cut (j : Fin J) (k : Fin L) :
    l3a_pLoad j ≠ l3a_pCut k := by
  intro h
  have he := congrArg finSumFinEquiv.symm h
  simp [l3a_pLoad,l3a_pCut] at he

private theorem load_inj : Function.Injective (l3a_pLoad (L := L) : Fin J → Fin (L+J)) := by
  intro a b h
  have he := congrArg finSumFinEquiv.symm h
  simpa [l3a_pLoad] using he

theorem cuts_columns (h : SourceWidth x P D W) {bal : Fin n→ℚ} {cap : Fin m→ℚ} {loads : Fin J→ℚ}
    (hr : ResidualCaps x P D W bal cap loads) (hcap : Build.capacity x ≤ 2^V)
    (ks : List (Fin L)) (scratch : Vector Bool (n+m)) (s : Build.State ℚ m J L K)
    (hn : ks.Nodup) (hs : ColumnCaps s.1 (sweepTraceWidth W V))
    (he : ∀ k ∈ ks, s.1.view.2 (l3a_pCut k) = []) :
    RatPost (Build.cuts x bal cap 0 ks scratch s) (fun t =>
      ColumnCaps t.1 (sweepTraceWidth W V) ∧
      ∀ j : Fin J, t.1.view.2 (l3a_pLoad j) = s.1.view.2 (l3a_pLoad j)) := by
  induction ks generalizing scratch s with
  | nil => exact RatPost.pure ⟨hs,fun _ => rfl⟩
  | cons k ks ih =>
    rw [Build.cuts]
    refine (cut_column h hr k _ s.1 ((cutFee_le_capacity x k).trans hcap)
      (he k (by simp))).bind ?_
    intro z hz
    obtain ⟨den,hp,hw,hz⟩ := hz
    have hnf := List.nodup_cons.mp hn
    have he' (j : Fin L) (hj : j ∈ ks) : z.2.view.2 (l3a_pCut j) = [] := by
      have hjk : j ≠ k := fun h => hnf.1 (h ▸ hj)
      rw [hz.2 _ (fun h => hjk (cut_inj h))]
      exact he j (List.mem_cons_of_mem _ hj)
    exact (ih _ _ hnf.2 (hz.caps hp hw hs) he').mono (fun t ht =>
      ⟨ht.1,fun j => (ht.2 j).trans (hz.2 _ (load_ne_cut j k))⟩)

/-- Shared denominator for all inserted entries of one load column. -/
def loadDen (x : IpmIn ℚ n m J L K) (P : Nat) (j : Fin J) : Nat :=
  4*P*((4*x.load j)⁻¹).den

private theorem loadDen_pos (h : SourceWidth x P D W) (j : Fin J) : 0 < loadDen x P j := by
  unfold loadDen
  exact Nat.mul_pos (Nat.mul_pos (by decide) h.grid_pos) (Rat.den_pos _)

private theorem loadDen_le (h : SourceWidth x P D W) (j : Fin J) :
    loadDen x P j ≤ 2^(sweepTraceWidth W V) := by
  have h4 : RatWidth 3 (4 : ℚ) := by norm_num [RatWidth]
  have hi := (h4.mul (h.load_width j)).inv
  have hp : 4*P*((4*x.load j)⁻¹).den ≤ 2^(2+W+(2*(3+W)+1)) := by
    simp only [Nat.pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by decide : 4 ≤ 2^2) h.grid_le) hi.2.le
  exact hp.trans (Nat.pow_le_pow_right (by decide) (by unfold sweepTraceWidth CutWidth.traceWidth; omega))

private theorem loadFlow_post (h : SourceWidth x P D W) (s : Build.Entries ℚ m J L K) (e : Fin m)
    (hs : ColumnOK s (l3a_pLoad (x.group e)) (loadDen x P (x.group e)) (sweepTraceWidth W V)) :
    RatPost (Build.flowLoad x 0 4 s e)
      (ColumnStep (l3a_pLoad (x.group e)) (loadDen x P (x.group e)) (sweepTraceWidth W V) s) := by
  let d : ℚ := 4*x.load (x.group e)
  let q : ℚ := x.flow e/d
  unfold Build.flowLoad
  refine RatPost.atValue (p := l3a_mul 4 (x.load (x.group e))) d rfl ?_
  refine RatPost.atValue (p := l3a_mul (x.flow e) (x.coeff e)) (x.flow e*x.coeff e) rfl ?_
  rw [h.coeff_one,mul_one]
  refine RatPost.atValue (p := l3a_div (x.flow e) d) q rfl ?_
  refine RatPost.atValue (p := l3a_sub 0 q) (0-q) rfl ?_
  refine RatPost.atValue (p := l3a_abs (0-q)) |0-q| rfl ?_
  apply RatPost.pure
  refine ColumnStep.push hs _ _ _ _ ?_ ?_
  · have hq : Denom (P*d⁻¹.den) q := by
      unfold q
      rw [div_eq_mul_inv]
      exact (h.flow_den e).mul (show Denom d⁻¹.den d⁻¹ from dvd_rfl)
    have ha : Denom (P*d⁻¹.den) |0-q| := ((Denom.zero _).sub hq).abs
    apply ha.mono
    unfold loadDen d
    rw [Nat.mul_assoc]
    exact Nat.dvd_mul_left _ _
  · have h4 : RatWidth 3 (4 : ℚ) := by norm_num [RatWidth]
    have hq := (h.flow_width e).div (h4.mul (h.load_width (x.group e)))
    have hq' : RatWidth (sweepTraceWidth W V) q := hq.mono (by unfold sweepTraceWidth CutWidth.traceWidth; omega)
    rw [abs_abs,zero_sub,abs_neg]
    exact hq'.abs_le

private theorem load_post (_h : SourceWidth x P D W) (loads : Fin J→ℚ) (s : Build.State ℚ m J L K)
    (j : Fin J) (hs : ColumnOK s.1 (l3a_pLoad j) (loadDen x P j) (sweepTraceWidth W V)) :
    RatPost (Build.load x 4 (1/4) loads s j)
      (fun t => ColumnStep (l3a_pLoad j) (loadDen x P j) (sweepTraceWidth W V) s.1 t.1) := by
  unfold Build.load
  refine RatPost.atValue (p := l3a_abs (1/4 : ℚ)) |(1/4 : ℚ)| rfl ?_
  apply RatPost.next
  intro _
  apply RatPost.next
  intro _
  apply RatPost.next
  intro _
  apply RatPost.pure
  refine ColumnStep.push hs _ _ _ _ ?_ ?_
  · have ha : Denom 4 (1/4 : ℚ) := by simpa using Denom.frac 1 4
    exact ha.abs.mono (by unfold loadDen; rw [Nat.mul_assoc]; exact Nat.dvd_mul_right _ _)
  · have hw : RatWidth 3 (1/4 : ℚ) := by norm_num [RatWidth]
    rw [abs_abs]
    exact (hw.mono (show 3 ≤ sweepTraceWidth W V by unfold sweepTraceWidth CutWidth.traceWidth; omega)).abs_le

/-- Load columns retain their designated common denominator through
both passes. Already completed cut columns keep their own witnesses. -/
def LoadCaps (x : IpmIn ℚ n m J L K) (P C : Nat) (s : Build.Entries ℚ m J L K) : Prop :=
  ColumnCaps s C ∧ ∀ j, ColumnOK s (l3a_pLoad j) (loadDen x P j) C

private theorem loadStep_caps (h : SourceWidth x P D W) {s t : Build.Entries ℚ m J L K}
    (j : Fin J) (hs : LoadCaps x P (sweepTraceWidth W V) s)
    (ht : ColumnStep (l3a_pLoad j) (loadDen x P j) (sweepTraceWidth W V) s t) :
    LoadCaps x P (sweepTraceWidth W V) t := by
  refine ⟨ht.caps (loadDen_pos h j) (loadDen_le h j) hs.1,?_⟩
  intro k
  by_cases hk : k = j
  · subst k
    exact ht.1
  · unfold ColumnOK
    rw [ht.2 _ (fun h => hk (load_inj h))]
    exact hs.2 k

theorem sweeps_columns (h : SourceWidth x P D W) {bal : Fin n→ℚ} {cap : Fin m→ℚ} {loads : Fin J→ℚ}
    (hr : ResidualCaps x P D W bal cap loads) (hcap : Build.capacity x ≤ 2^V) :
    RatPost (Build.sweeps x 0 4 (1/4) bal cap loads)
      (fun s => ColumnCaps s.1 (sweepTraceWidth W V)) := by
  unfold Build.sweeps
  refine (cuts_columns h hr hcap _ _ _ (List.nodup_finRange _) ColumnCaps.empty
    (fun k _ => by simp only [Build.Tables.view,Build.Tables.empty,Buckets.forward_empty])).bind ?_
  intro s hs
  have hg : LoadCaps x P (sweepTraceWidth W V) s.1 := by
    refine ⟨hs.1,?_⟩
    intro j z hz
    rw [hs.2 j] at hz
    simp only [Build.Tables.view,Build.Tables.empty,Buckets.forward_empty] at hz
    exact False.elim (List.not_mem_nil hz)
  have hf : RatPost ((List.finRange m).foldlM (Build.flowLoad x 0 4) s.1)
      (LoadCaps x P (sweepTraceWidth W V)) :=
    RatPost.fold (fun a e ha => (loadFlow_post h a e (ha.2 _)).mono (fun _ ht =>
      loadStep_caps h _ ha ht)) hg _
  refine hf.bind ?_
  intro a ha
  have hl : RatPost ((List.finRange J).foldlM (Build.load x 4 (1/4) loads) (a,s.2))
      (fun t => LoadCaps x P (sweepTraceWidth W V) t.1) :=
    RatPost.fold (fun t j ht => (load_post h loads t j (ht.2 j)).mono (fun _ hz =>
      loadStep_caps h j ht hz)) ha _
  exact hl.mono (fun _ ht => ht.1)

/-- The measured sweeps retain the same numerical invariant and the
existing all-reply structural capacity. -/
theorem sweepsWork_columns (h : SourceWidth x P D W) {bal : Fin n→ℚ} {cap : Fin m→ℚ} {loads : Fin J→ℚ}
    (hr : ResidualCaps x P D W bal cap loads) (hcap : Build.capacity x ≤ 2^V) :
    RatPost (Build.sweepsWork x 0 4 (1/4) bal cap loads)
      (fun s => ColumnCaps s.value.1 (sweepTraceWidth W V) ∧ Build.payload s.value ≤ 2^V) := by
  intro s hs
  have hv := congrArg (Option.map Charged.value) hs
  rw [← BuildRat.eval_map,Build.sweepsWork_erase] at hv
  exact ⟨sweeps_columns h hr hcap s.value hv,
    (BuildRat.eval_post (Build.sweepsWork_size x 0 4 (1/4) bal cap loads) hs).trans hcap⟩

end BlockFlow.Impl.BuildRat
