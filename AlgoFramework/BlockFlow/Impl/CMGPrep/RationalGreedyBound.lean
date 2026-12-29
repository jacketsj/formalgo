import BlockFlow.Impl.CMGPrep.Greedy
import BlockFlow.Impl.Shortcut.RationalDecomposeBound
import BlockFlow.Spec.GridScan

/-!
# Common-grid width of the greedy matching prune

All desired amounts use the single divisor 24. Enlarge their grid
with the one shared shortcut grid. Each exact minimum chooses one
existing amount and consumes it from the corresponding residual.
No per-source reciprocal appears.
-/

namespace BlockFlow.Impl.CMGPrep

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Impl.Shortcut

variable {n D E M N : ℕ}

-- Sketch: If the residual is smaller, subtract it from itself.
-- Otherwise subtract a nonnegative shortcut amount, leaving a
-- residual between zero and the old amount. In both cases the
-- retained amount is one of the two checked values.
theorem greedyRecord_bound (remaining : Vector ℚ n) (a : Record ℚ (Fin n))
    (hr : VectorGrid D M remaining) (ha : a.Bounded D M) (hD : 0 < D) :
    WidthBounded (gridWidth D M) (greedyRecordM remaining a)
      (fun out => VectorGrid D M out.1 ∧ GridBound D M out.2.amount) := by
  unfold greedyRecordM
  let r := remaining[a.tail.val]
  have hraw := hr a.tail
  have hag : GridBound D M a.amount := ⟨ha.1,by rw [abs_of_nonneg ha.2.1]; exact ha.2.2⟩
  have hwr := gridWidth_of hraw hD
  have hwa := gridWidth_of hag hD
  refine (widthBounded_ask _ (.le r a.amount) ⟨hwr,hwa⟩ rfl).bind fun test htest => ?_
  cases test
  · have hlt : a.amount < r := lt_of_not_ge (of_decide_eq_false htest.symm)
    have hdiff : GridBound D M (r-a.amount) := by
      refine ⟨hraw.1.sub ha.1, ?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hlt.le)]
      have hrpos : 0 ≤ r := ha.2.1.trans hlt.le
      have hrle : r ≤ M := by have h := hraw.2; change |r| ≤ _ at h; simpa [abs_of_nonneg hrpos] using h
      linarith [ha.2.1]
    refine (widthBounded_ask _ (.sub r a.amount) ⟨hwr,hwa⟩ rfl).bind fun x hx => ?_
    subst x
    exact RatBounded.pure ⟨hr.set a.tail hdiff,hag⟩
  · refine (widthBounded_ask _ (.sub r r) ⟨hwr,hwr⟩ rfl).bind fun x hx => ?_
    subst x
    exact RatBounded.pure ⟨hr.set a.tail (by simpa using GridBound.zero D M),hraw⟩

-- Sketch: Every step retains the common grid and magnitude
-- invariant, so the entire scan shares one width allowance.
theorem greedyList_bound (remaining : Vector ℚ n) (es : List (Record ℚ (Fin n)))
    (hr : VectorGrid D M remaining) (he : ∀ a ∈ es, a.Bounded D M) (hD : 0 < D) :
    WidthBounded (gridWidth D M) (greedyListM remaining es)
      (fun out => ∀ a ∈ out, GridBound D M a.amount) := by
  induction es generalizing remaining with
  | nil => exact RatBounded.pure (by simp)
  | cons a es ih =>
    unfold greedyListM
    refine (greedyRecord_bound remaining a hr (he a (by simp)) hD).bind fun out hout => ?_
    refine (ih out.1 hout.1 (fun a ha => he a (by simp [ha]))).bind fun tail ht => RatBounded.pure ?_
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hout.2
    · exact ht b hb

/-- The prune's common grid combines divided requested degrees
and the prior shortcut grid. -/
def pruneGrid (D E : ℕ) : ℕ := (24*D)*E

-- Sketch: Requested entries have grid 24D, independent of the
-- vertex, and magnitude at most that of the supplied degree.
-- The shortcut grid is combined once before the greedy scan.
theorem greedyPrune_bound (d : Fin n → ℚ) (left : Fin n → Bool)
    (es : List (Record ℚ (Fin n))) (hd : ∀ v, GridBound D M (d v))
    (he : ∀ a ∈ es, a.Bounded E N) (hD : 0 < D) (hE : 0 < E) :
    WidthBounded (gridWidth (pruneGrid D E) (max 24 (max M N)))
      (greedyPruneM d left es) (fun out => ∀ a ∈ out,
        GridBound (pruneGrid D E) (max 24 (max M N)) a.amount) := by
  let F := pruneGrid D E
  let K := max 24 (max M N)
  have hF : 0 < F := by unfold F pruneGrid; positivity
  have hDF : D ∣ F := by unfold F pruneGrid; exact (dvd_mul_left D 24).trans (dvd_mul_right _ _)
  have hEF : E ∣ F := by unfold F pruneGrid; exact dvd_mul_left _ _
  have h24F : D*24 ∣ F := by unfold F pruneGrid; rw [mul_comm D 24]; exact dvd_mul_right _ _
  have hM : M ≤ K := (le_max_left M N).trans (le_max_right ..)
  have hN : N ≤ K := (le_max_right M N).trans (le_max_right ..)
  have h24 : GridBound F K (24 : ℚ) := ⟨Denom.natCast _ _,by
    rw [abs_of_nonneg (by norm_num : (0:ℚ) ≤ 24)]; exact_mod_cast (le_max_left 24 (max M N))⟩
  have hzero := gridWidth_of (GridBound.zero F K) hF
  unfold greedyPruneM
  refine (widthBounded_ask _ (.const 0) hzero rfl).bind fun z hz => ?_
  subst z
  refine (widthBounded_ask _ (.const 24) (gridWidth_of h24 hF) rfl).bind fun t ht => ?_
  subst t
  have htgt (v : Fin n) : WidthBounded (gridWidth F K)
      (if left v then (Method.ask (R := OpRet ℚ) (.div (d v) 24) : Method (OpRet ℚ) ℚ) else pure (0 : ℚ)) (GridBound F K) := by
    split
    · refine (widthBounded_ask _ (.div (d v) 24)
        ⟨gridWidth_of ((hd v).mono hDF hM) hF, gridWidth_of h24 hF⟩ rfl).mono ?_
      intro x hx
      subst x
      refine ⟨((hd v).1.div_nat 24).mono h24F, ?_⟩
      rw [abs_div, abs_of_nonneg (by norm_num : (0:ℚ) ≤ 24)]
      exact (div_le_self (abs_nonneg _) (by norm_num)).trans
        ((hd v).2.trans (by exact_mod_cast hM))
    · exact RatBounded.pure (GridBound.zero _ _)
  refine (RatBounded.gather (by exact GridBound.zero F K) htgt).bind fun wanted hw => ?_
  exact greedyList_bound (Vector.ofFn wanted) es (VectorGrid.ofFn wanted hw)
    (fun a ha => ⟨(he a ha).1.mono hEF,(he a ha).2.1,
      (he a ha).2.2.trans (by exact_mod_cast hN)⟩) hF

end BlockFlow.Impl.CMGPrep
