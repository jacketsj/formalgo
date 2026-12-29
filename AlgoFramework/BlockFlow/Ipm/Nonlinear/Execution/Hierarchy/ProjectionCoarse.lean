import BlockFlow.Ipm.Nonlinear.Execution.Hierarchy.ProjectionBound

/-!
# Replay envelope for uncertified matching histories

Every endpoint record is nonnegative and bounded, but a poor
hierarchy prefix may lack the matching degree certificate. In
this case bound the sum of each symmetric row by twice the sparse
record volume times the amount cap. Positive padded degrees are at
least one, and each update has a conservative multiplicative range
bound. The number of bits needed grows linearly with the replay
length and the logarithm of the record envelope.
-/
namespace BlockFlow.Ipm.Nonlinear.Execution.Hierarchy
open Engine BlockFlow.Spec BlockFlow.Approx BlockFlow.Gen.Shortcut Finset

variable {n : ℕ}

-- Sketch: Every summand selected by the endpoint predicate is
-- bounded by the same cap. Count list occurrences even on a
-- repeated or uncertified record list.
theorem mass_le_length (es : List (Arc (Fin n))) (p : Arc (Fin n) → Prop)
    [DecidablePred p] (M : ℝ) (hM : 0 ≤ M) (he : ∀ a ∈ es, a.amount ≤ M) :
    mass es p ≤ es.length * M := by
  induction es with
  | nil => simp [mass]
  | cons a es ih =>
    change (if p a then a.amount else 0) + mass es p ≤ ((es.length+1:ℕ):ℝ)*M
    have ha : (if p a then a.amount else 0) ≤ M := by
      split
      · exact he a (by simp)
      · exact hM
    have hh := ih (fun a ha => he a (List.mem_cons_of_mem _ ha))
    push_cast
    linarith

-- Sketch: The row and column each include at most all records.
theorem symMass_le_length (es : List (Arc (Fin n))) (M : ℝ)
    (hM : 0 ≤ M) (he : ∀ a ∈ es, a.amount ≤ M) (u : Fin n) :
    ∑ v, symMass es u v ≤ 2*(es.length:ℝ)*M := by
  rw [symMass_degree]
  unfold rowMass colMass
  linarith [mass_le_length es (fun a => a.tail = u) M hM he,
    mass_le_length es (fun a => a.head = u) M hM he]

-- Sketch: A normalized update consists of one old coordinate
-- and a weighted sum of differences each of magnitude at most 2R.
-- Degree at least one bounds the sum of weights by half the row
-- mass, so the old range grows by at most a factor 1+K.
theorem normalizedUpdate_coarse (d : Fin n → ℝ) (es : List (Arc (Fin n)))
    (p : Fin n → ℝ) (R K : ℝ) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hd : ∀ u, 1 ≤ d u) (hM : ∀ u v, 0 ≤ symMass es u v)
    (hrow : ∀ u, ∑ v, symMass es u v ≤ K) (hp : ∀ u, |p u| ≤ R) :
    ∀ u, |normalizedUpdate d (symMass es) p u| ≤ (1+K)*R := by
  intro u
  rw [normalizedUpdate_eq]
  have hd' : 0 < d u := zero_lt_one.trans_le (hd u)
  have h2 : 0 < 2*d u := by positivity
  have hw (v : Fin n) : 0 ≤ normalizedWeight d (symMass es) u v :=
    div_nonneg (hM u v) h2.le
  have hs : ∑ v, normalizedWeight d (symMass es) u v ≤ K/2 := by
    unfold normalizedWeight
    rw [← sum_div]
    have h := div_le_div_of_nonneg_right (hrow u) h2.le
    refine h.trans ?_
    apply (div_le_iff₀ h2).mpr
    nlinarith [mul_nonneg hK (sub_nonneg.mpr (hd u))]
  calc
    _ ≤ |p u| + |∑ v, normalizedWeight d (symMass es) u v * (p v-p u)| :=
      abs_add_le _ _
    _ ≤ R + ∑ v, normalizedWeight d (symMass es) u v * (2*R) := by
      apply add_le_add (hp u)
      refine (abs_sum_le_sum_abs _ _).trans ?_
      apply sum_le_sum
      intro v _
      rw [abs_mul,abs_of_nonneg (hw v)]
      apply mul_le_mul_of_nonneg_left _ (hw v)
      have h := abs_sub_le (p v) 0 (p u)
      simp only [sub_zero,zero_sub,abs_neg] at h
      linarith [hp u,hp v]
    _ ≤ (1+K)*R := by
      rw [← sum_mul]
      have h := mul_le_mul_of_nonneg_right hs (show 0 ≤ 2*R by positivity)
      linarith

-- Sketch: The multiplicative range bound keeps the raw coordinate
-- inside the bracket. Grid rounding adds at most one, absorbed by
-- the next factor 2+K for a range of at least one.
theorem update_roundM_coarse (b D : ℕ) (d p : Fin n → ℝ) (es : List (Arc (Fin n)))
    (R K : ℝ) (hD : 0 < D) (hd : ∀ u, 1 ≤ d u) (hK : 0 ≤ K) (hR : 1 ≤ R)
    (hM : ∀ u v, 0 ≤ symMass es u v) (hrow : ∀ u, ∑ v, symMass es u v ≤ K)
    (hp : ∀ u, |p u| ≤ R) (hsize : (D:ℝ)*((2+K)*R) ≤ 2^b) :
    roundedProjectionUpdate (fun x => evalExact (roundM b D x)) d p es =
      roundedProjectionUpdate (gridFloorReal D) d p es ∧
    ∀ u, |roundedProjectionUpdate (gridFloorReal D) d p es u| ≤ (2+K)*R := by
  have hd' : ∀ u, 0 < d u := fun u => zero_lt_one.trans_le (hd u)
  rw [roundedProjectionUpdate_eq _ d p es hd',roundedProjectionUpdate_eq _ d p es hd']
  have hraw := normalizedUpdate_coarse d es p R K (zero_le_one.trans hR) hK hd hM hrow hp
  refine ⟨?_, fun u => (gridFloorReal_abs D hD _ _ (hraw u)).trans (by linarith)⟩
  funext u
  apply roundM_eval b D _ hD
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (D:ℝ))]
  exact (mul_le_mul_of_nonneg_left ((hraw u).trans (by linarith)) (by positivity)).trans hsize

-- Sketch: Each step consumes one factor from the conservative
-- multiplicative envelope. Induct with the enlarged range and
-- remaining exponent; all sign draws and bad matching histories
-- satisfying these elementary record bounds are covered.
theorem replay_roundM_coarse (b D : ℕ) (d p : Fin n → ℝ)
    (history : List (List (Arc (Fin n)))) (R K : ℝ)
    (hD : 0 < D) (hd : ∀ u, 1 ≤ d u) (hK : 0 ≤ K) (hR : 1 ≤ R)
    (hM : ∀ es ∈ history, (∀ u v, 0 ≤ symMass es u v) ∧ ∀ u, ∑ v, symMass es u v ≤ K)
    (hp : ∀ u, |p u| ≤ R) (hsize : (D:ℝ)*(R*(2+K)^history.length) ≤ 2^b) :
    roundedProjectionReplay (fun x => evalExact (roundM b D x)) d history p =
      roundedProjectionReplay (gridFloorReal D) d history p := by
  induction history generalizing p R with
  | nil => rfl
  | cons es history ih =>
    have hk : 1 ≤ 2+K := by linarith
    have hpow : 1 ≤ (2+K)^history.length := one_le_pow₀ hk
    have hnext : (D:ℝ)*((2+K)*R*(2+K)^history.length) ≤ 2^b := by
      convert hsize using 1
      rw [List.length_cons,pow_succ]
      ring
    have hsize' : (D:ℝ)*((2+K)*R) ≤ 2^b :=
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hpow) (by positivity)).trans hnext
    obtain ⟨heq,hp'⟩ := update_roundM_coarse b D d p es R K hD hd hK hR
      (hM es (by simp)).1 (hM es (by simp)).2 hp hsize'
    unfold roundedProjectionReplay
    simp only [List.foldl_cons,heq]
    exact ih _ _ (hk.trans (le_mul_of_one_le_right (by linarith : 0 ≤ 2+K) hR))
      (fun es' he => hM es' (List.mem_cons_of_mem _ he)) hp' hnext

end BlockFlow.Ipm.Nonlinear.Execution.Hierarchy
