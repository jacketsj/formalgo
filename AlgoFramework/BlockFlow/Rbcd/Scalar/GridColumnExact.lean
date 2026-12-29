import BlockFlow.Rbcd.Scalar.GridSampler.Leaves
import Engine.FixedGridRound

/-! Primitive static truncation and the decoded dynamic state discharge
the approximate column-cache relation. The finite cache itself is an
exact squared-grid sum and can be maintained by local writes. -/

namespace BlockFlow.Rbcd.ScalarData
open BlockFlow BlockFlow.Impl BlockFlow.Gen.BregGrid Finset
open Engine.FixedGrid Engine.FixedGrid.Price

variable {S : SaddleSystem} {d : SysData ℝ S.N S.p S.q}

/-- Every matrix entry is bounded by its column-mass hypothesis. -/
theorem entry_abs_le_one (S : SaddleSystem) (c : Fin S.N) (j : Fin S.p) : |S.M c j| ≤ 1 :=
  (single_le_sum (f := fun c => |S.M c j|) (fun _ _ => abs_nonneg _) (mem_univ c)).trans (S.col_sum j)

/-- The original scalar dot product is bounded by the state cap using
only the unit absolute column mass. -/
theorem MT_abs_le {r : Fin S.N → ℝ} {M : ℝ} (hM : 0 ≤ M) (hr : ∀ c, |r c| ≤ M) (j : Fin S.p) :
    |S.MT r j| ≤ M := by
  unfold SaddleSystem.MT
  calc
    _ ≤ ∑ c, |S.M c j * r c| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ c, |S.M c j| *M := sum_le_sum fun c _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hr c) (abs_nonneg _)
    _ = (∑ c, |S.M c j|)*M := by rw [sum_mul]
    _ ≤ 1*M := mul_le_mul_of_nonneg_right (S.col_sum j) hM
    _ = _ := one_mul _

/-- The conceptual full column agrees with the finite grid rows. Only
static coefficients contribute error; both dynamic coordinates decode
exactly. -/
theorem finiteColumnRows_approx {n : Nat} (hn : 0 < n) {q M : ℝ}
    (hunit : 1/(n : ℝ) ≤ q) (hM : 1 ≤ M) (r : Fin S.N → Parts)
    (hr : ∀ c, |value n (r c)| ≤ M) (j : Fin S.p) :
    List.Forall₂ (Dot.ApproxRow n q M) (finiteColumnRows S n r j)
      (columnRows S (fun c => value n (r c)) j) := by
  apply List.forall₂_of_length_eq_of_get
  · simp [finiteColumnRows,columnRows]
  · intro k hk hl
    have hk' : k < S.N := by simpa [finiteColumnRows] using hk
    let c : Fin S.N := ⟨k,hk'⟩
    simp only [finiteColumnRows,columnRows,List.get_eq_getElem,List.getElem_ofFn]
    change Dot.ApproxRow n q M (truncateReal n (S.M c j),r c,r c) (S.M c j,value n (r c),value n (r c))
    have hq : 0 ≤ q := (by positivity : 0 ≤ 1/(n : ℝ)).trans hunit
    exact ⟨(truncateReal_bound hn _).2.le.trans hunit,by simpa using hq,by simpa using hq,
      (entry_abs_le_one S c j).trans hM,hr c,hr c⟩

/-- The cached predictor with truncated static header and exact dynamic
price has the full previous quantitative approximation premise. -/
theorem finiteCached_approx (hd : d.Rep S) {n : Nat} (hn : 0 < n) {q M : ℝ}
    (hunit : 1/(n : ℝ) ≤ q) (hM : 1 ≤ M) (hq1 : q ≤ 1) (hN : (S.N : ℝ) ≤ M)
    (r : Fin S.N → Parts) (v : Fin S.p → Parts) (hr : ∀ c, |value n (r c)| ≤ M)
    (hv : ∀ j, |value n (v j)| ≤ M) (hg : ∀ j, |S.g j| ≤ M) (j : Fin S.p) (cap : Nat) :
    (predictParams S (fun c => value n (r c)) (fun j => value n (v j)) j).Approx
      (cachedPrepare (cap,(n,v j,truncateReal n (S.g j),truncateReal n S.mu),finiteColumnCache S n r j))
      q (3*M^2*q) (4*M^2*q) M (M^3) := by
  let x : CachedInput := (cap,(n,v j,truncateReal n (S.g j),truncateReal n S.mu),finiteColumnCache S n r j)
  change (predictParams S (fun c => value n (r c)) (fun j => value n (v j)) j).Approx (cachedPrepare x) q (3*M^2*q) (4*M^2*q) M (M^3)
  have hq : 0 ≤ q := (by positivity : 0 ≤ 1/(n : ℝ)).trans hunit
  have hM0 : 0 ≤ M := by linarith
  have hmu : |S.mu| ≤ M := by rw [abs_of_pos S.mu_pos]; exact S.mu_le_one.trans hM
  have hd' : |S.MT (fun c => value n (r c)) j| ≤ M^3 :=
    (MT_abs_le hM0 hr j).trans (by simpa using pow_le_pow_right₀ hM (show 1 ≤ 3 by decide))
  exact cachedApprox_of_column hd j hn hunit rfl (finiteColumnRows_approx hn hunit hM r hr j)
    (by simpa [x] using hq) ((truncateReal_bound hn _).2.le.trans hunit)
    ((truncateReal_bound hn _).2.le.trans hunit) (hv j) (hg j) hmu hd' hM hq1 hN

end BlockFlow.Rbcd.ScalarData
