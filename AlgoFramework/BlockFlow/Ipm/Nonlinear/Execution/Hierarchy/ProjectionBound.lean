import BlockFlow.Ipm.Nonlinear.Execution.Hierarchy.Floor
import BlockFlow.Impl.Projection.RoundedReplay

/-!
# Range of bounded normalized replays

A certified matching's normalized update has nonnegative weights
summing to one. Thus coordinates starting at signs stay in a
public interval enlarged by at most one per rounded update. The
comparison floor agrees with the arithmetic specification on this
interval, with no probabilistic condition on the signs.
-/
namespace BlockFlow.Ipm.Nonlinear.Execution.Hierarchy
open Engine BlockFlow.Spec BlockFlow.Approx BlockFlow.Gen.Shortcut

variable {n : ℕ}

-- Sketch: Apply nonexpansiveness with the identically zero vector.
theorem normalizedUpdate_abs (d : Fin n → ℝ) (es : List (Arc (Fin n)))
    (p : Fin n → ℝ) (R : ℝ) (hd : ∀ u, 0 < d u)
    (hM : (∀ u v, 0 ≤ symMass es u v) ∧ ∀ u, ∑ v, symMass es u v ≤ d u)
    (hp : ∀ u, |p u| ≤ R) :
    ∀ u, |normalizedUpdate d (symMass es) p u| ≤ R := by
  intro u
  have h := normalizedUpdate_near d (symMass es) p (fun _ => 0) R hd hM.1 hM.2
    (by simpa using hp) u
  simpa [normalizedUpdate] using h

-- Sketch: The floor error is at most one on every positive grid.
theorem gridFloorReal_abs (D : ℕ) (hD : 0 < D) (x R : ℝ) (hx : |x| ≤ R) :
    |gridFloorReal D x| ≤ R+1 := by
  have hr := gridFloor_near D hD x
  have hd : (1:ℝ) ≤ D := by exact_mod_cast (Nat.one_le_of_lt hD)
  have hnear : |gridFloorReal D x - x| ≤ 1 := hr.trans
    (div_le_self (by norm_num) hd)
  calc
    _ = |gridFloorReal D x - x + x| := by rw [sub_add_cancel]
    _ ≤ |gridFloorReal D x - x| + |x| := abs_add_le _ _
    _ ≤ R+1 := by linarith

-- Sketch: The intermediate unrounded vector satisfies the old
-- range bound. The comparison floor agrees within the public
-- bracket and returns a vector whose bound increases by one.
theorem update_roundM (b D : ℕ) (d p : Fin n → ℝ) (es : List (Arc (Fin n)))
    (R : ℝ) (hD : 0 < D) (hd : ∀ u, 0 < d u)
    (hM : (∀ u v, 0 ≤ symMass es u v) ∧ ∀ u, ∑ v, symMass es u v ≤ d u)
    (hp : ∀ u, |p u| ≤ R) (hsize : (D:ℝ)*R ≤ 2^b) :
    roundedProjectionUpdate (fun x => evalExact (roundM b D x)) d p es =
      roundedProjectionUpdate (gridFloorReal D) d p es ∧
    ∀ u, |roundedProjectionUpdate (gridFloorReal D) d p es u| ≤ R+1 := by
  rw [roundedProjectionUpdate_eq _ d p es hd, roundedProjectionUpdate_eq _ d p es hd]
  have hraw := normalizedUpdate_abs d es p R hd hM hp
  refine ⟨?_, fun u => gridFloorReal_abs D hD _ R (hraw u)⟩
  funext u
  apply roundM_eval b D _ hD
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (D:ℝ))]
  exact (mul_le_mul_of_nonneg_left (hraw u) (by positivity)).trans hsize

-- Sketch: Each matching grows the bound by at most one. Induction
-- couples the two replays exactly and carries the increasing range
-- allowance, leaving enough bracket room for the remaining rounds.
theorem replay_roundM (b D : ℕ) (d p : Fin n → ℝ)
    (history : List (List (Arc (Fin n)))) (R : ℝ)
    (hD : 0 < D) (hd : ∀ u, 0 < d u)
    (hM : ∀ es ∈ history, (∀ u v, 0 ≤ symMass es u v) ∧ ∀ u, ∑ v, symMass es u v ≤ d u)
    (hp : ∀ u, |p u| ≤ R) (hsize : (D:ℝ)*(R+history.length) ≤ 2^b) :
    roundedProjectionReplay (fun x => evalExact (roundM b D x)) d history p =
      roundedProjectionReplay (gridFloorReal D) d history p := by
  induction history generalizing p R with
  | nil => rfl
  | cons es history ih =>
    obtain ⟨heq,hp'⟩ := update_roundM b D d p es R hD hd
      (hM es (by simp)) hp ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity) : R ≤ R + (↑(es::history).length:ℝ)) (by positivity)).trans hsize)
    unfold roundedProjectionReplay
    simp only [List.foldl_cons, heq]
    apply ih _ (R+1) (fun es' he' => hM es' (List.mem_cons_of_mem es he')) hp'
    convert hsize using 2
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

-- Sketch: The represented replay already agrees with the sparse
-- mathematical fold. Sign initialization has magnitude one.
theorem normalizedReplayM_roundM (b D : ℕ) (d : Fin n → ℝ)
    (history : List (List (BlockFlow.Impl.Projection.Edge ℝ n))) (σ : Fin n → Bool)
    (hD : 0 < D) (hd : ∀ u, 0 < d u)
    (hM : ∀ es ∈ history, (∀ u v, 0 ≤ symMass (es.map BlockFlow.Impl.Projection.Edge.arc) u v) ∧
      ∀ u, ∑ v, symMass (es.map BlockFlow.Impl.Projection.Edge.arc) u v ≤ d u)
    (hsize : (D:ℝ)*(1+history.length) ≤ 2^b) :
    evalExact (BlockFlow.Impl.Projection.normalizedReplayM (roundM b D) d history σ) =
      evalExact (BlockFlow.Impl.Projection.normalizedReplayM (fun x => pure (gridFloorReal D x)) d history σ) := by
  rw [BlockFlow.Impl.Projection.normalizedReplayM_eval, BlockFlow.Impl.Projection.normalizedReplayM_eval]
  apply replay_roundM b D d _ _ 1 hD hd
  · intro es hes
    obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hes
    exact hM xs hxs
  · intro u
    cases h : σ u <;> simp [sgn,h]
  · simpa using hsize

end BlockFlow.Ipm.Nonlinear.Execution.Hierarchy
