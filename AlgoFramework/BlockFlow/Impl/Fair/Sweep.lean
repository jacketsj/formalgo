import BlockFlow.Impl.Fair.Interface
import BlockFlow.Spec.SortM
import BlockFlow.Approx.Fair.Sweep

/-!
# Opaque threshold sweep

Sort the local vertices by the scalar potential. Sweep their error
sum and mark the prefix, testing only after the last vertex at each
potential value. Thus each tested prefix is an exact lower threshold
set even with ties. The sort and the linear scan have separate
opaque comparison allowances.
-/

namespace BlockFlow.Impl.Fair

open Engine BlockFlow.Spec BlockFlow.Approx.Fair BlockFlow.Gen.CutCoords Finset

variable {V : Type} {n : ℕ}

/-- Check whether the current vertex is the last one at its potential. -/
def endGroupM (p : Fin n → V) (v : Fin n) : List (Fin n) → Method (OpRet V) Bool
  | [] => pure true
  | w :: _ => do
    let le : Bool ← Method.ask (R := OpRet V) (.le (p w) (p v))
    pure !le

-- Sketch: A nonempty suffix needs one comparison, an empty one none.
theorem endGroupM_within (p : Fin n → V) (v : Fin n) (xs : List (Fin n)) (hCost : ℕ) :
    (endGroupM p v xs).Within (opFee hCost) 1 := by
  cases xs
  · exact Method.within_pure _ _
  · exact fun _ => Nat.le_refl _

/-- Sweep a sorted suffix with its current prefix bits and running sum. -/
def scanM (p err : Fin n → V) (zero : V) :
    List (Fin n) → Vector Bool n → V → Method (OpRet V) (Option (Vector Bool n))
  | [], _, _ => pure none
  | v :: xs, flags, acc => do
    let next ← Method.ask (R := OpRet V) (.add acc (err v))
    let marks := flags.set v.val true
    let gap ← endGroupM p v xs
    if gap then
      let good : Bool ← Method.ask (R := OpRet V) (.le zero next)
      if good then scanM p err zero xs marks next else pure (some marks)
    else scanM p err zero xs marks next

-- Sketch: Each scanned vertex pays one sum update and at most two
-- comparisons; early termination only removes work.
theorem scanM_within (p err : Fin n → V) (zero : V) (xs : List (Fin n))
    (flags : Vector Bool n) (acc : V) (hCost : ℕ) :
    (scanM p err zero xs flags acc).Within (opFee hCost) (3 * xs.length) := by
  induction xs generalizing flags acc with
  | nil => exact Method.within_pure _ _
  | cons v xs ih =>
    unfold scanM
    refine ((Method.within_ask _ _).bind (m := 1 + (1 + 3 * xs.length)) ?_).mono (by simp [opFee]; omega)
    intro next
    refine (endGroupM_within p v xs hCost).bind ?_
    intro gap
    cases gap
    · exact (ih _ _).mono (by omega)
    · refine (Method.within_ask _ _).bind ?_
      intro good
      cases good
      · exact Method.within_pure _ _
      · exact ih _ _

/-- Sort and sweep the local vertices, starting from the empty prefix. -/
def sweepM (p err : Fin n → V) (zero : V) : Method (OpRet V) (Option (Vector Bool n)) := do
  let xs ← sortByM p (List.finRange n)
  scanM p err zero xs (Vector.replicate n false) zero

-- Sketch: The all-reply permutation property bounds the actual sort
-- output length, so the linear sweep always fits its allowance.
theorem sweepM_within (p err : Fin n → V) (zero : V) (hCost : ℕ) :
    (sweepM p err zero).Within (opFee hCost) (n * Nat.clog 2 n + 3 * n) := by
  unfold sweepM
  have hsort := sortByM_within p (List.finRange n) hCost
  simp only [List.length_finRange] at hsort
  refine hsort.bind_ensures (P := fun xs => xs.Perm (List.finRange n)) ?_ ?_
  · exact Method.sortM_perm _ _
  · intro xs hx
    exact (scanM_within p err zero xs (Vector.replicate n false) zero hCost).mono
      (by rw [hx.length_eq, List.length_finRange])

variable (p err : Fin n → ℝ)

/-- The group boundary condition. -/
def Gap (v : Fin n) (xs : List (Fin n)) : Prop :=
  match xs with
  | [] => True
  | w :: _ => p v < p w

-- Sketch: The nonempty test is equivalent to a strict potential gap.
theorem endGroupM_eval (v : Fin n) (xs : List (Fin n)) :
    evalExact (endGroupM p v xs) = (by classical exact decide (Gap p v xs)) := by
  classical
  cases xs with
  | nil => simp [endGroupM, Gap]
  | cons w xs =>
    by_cases h : p v < p w
    · simp [endGroupM, Gap, evalExact_bind, evalExact_ask, evalOp, h, not_le.mpr h]
    · simp [endGroupM, Gap, evalExact_bind, evalExact_ask, evalOp, h, le_of_not_gt h]

-- Sketch: A sorted complete enumeration puts each earlier vertex at
-- potential at most p(v); a strict gap puts every remaining vertex
-- at greater potential. The prefix is therefore exactly lower p(v).
theorem prefix_lower (pre xs : List (Fin n)) (v : Fin n)
    (hp : (pre ++ v :: xs).Perm (List.finRange n))
    (hs : (pre ++ v :: xs).Pairwise (fun i j => p i ≤ p j))
    (hg : Gap p v xs) : (pre ++ [v]).toFinset = lower p (p v) := by
  have hpair := List.pairwise_append.mp hs
  have hpast : ∀ w ∈ pre, p w ≤ p v :=
    fun w hw => hpair.2.2 w hw v (by simp)
  have hfuture : ∀ w ∈ xs, p v < p w := by
    cases xs with
    | nil => simp
    | cons x xs =>
      intro w hw
      change p v < p x at hg
      have ht := (List.pairwise_cons.mp (List.pairwise_cons.mp hpair.2.1).2).1
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hg
      · exact hg.trans_le (ht w hw)
  ext w
  rw [List.mem_toFinset, List.mem_append, List.mem_singleton, mem_lower]
  constructor
  · rintro (hw | rfl)
    · exact hpast w hw
    · exact le_rfl
  · intro hw
    have hm : w ∈ pre ++ v :: xs := hp.mem_iff.mpr (List.mem_finRange w)
    rcases List.mem_append.mp hm with hpre | htail
    · exact Or.inl hpre
    · rcases List.mem_cons.mp htail with rfl | hrest
      · exact Or.inr rfl
      · exact (not_lt_of_ge hw (hfuture w hrest)).elim

/-- Certificate or absence of a negative lower-threshold error. -/
def SweepPost (xs : List (Fin n)) : Option (Vector Bool n) → Prop
  | some S => ∃ v, cutSet S = lower p (p v) ∧ cutDemand err (cutSet S) < 0
  | none => ∀ v ∈ xs, 0 ≤ cutDemand err (lower p (p v))

-- Sketch: Setting the next bit inserts that vertex in the prefix.
theorem cutSet_set_true (flags : Vector Bool n) (v : Fin n) :
    cutSet (flags.set v.val true) = insert v (cutSet flags) := by
  ext w
  simp only [cutSet, mem_filter, mem_univ, true_and, Vector.getElem_set, mem_insert]
  by_cases h : v = w
  · subst w; simp
  · simp [h, Ne.symm h, Fin.val_inj]

-- Sketch: Induct over the remaining sorted vertices. At a group end
-- the checked prefix equals a lower threshold, and its accumulated
-- sum is exact. Inside a tied group, the next vertex has the same
-- threshold, so its recursive check also covers the current one.
theorem scanM_correct (pre xs : List (Fin n)) (flags : Vector Bool n) (acc : ℝ)
    (hp : (pre ++ xs).Perm (List.finRange n))
    (hs : (pre ++ xs).Pairwise (fun i j => p i ≤ p j))
    (hm : cutSet flags = pre.toFinset) (ha : acc = cutDemand err pre.toFinset) :
    SweepPost p err xs (evalExact (scanM p err 0 xs flags acc)) := by
  induction xs generalizing pre flags acc with
  | nil => simp [scanM, SweepPost]
  | cons v xs ih =>
    let next := acc + err v
    let marks := flags.set v.val true
    let pre' := pre ++ [v]
    have hperm : (pre' ++ xs).Perm (List.finRange n) := by simpa [pre', List.append_assoc] using hp
    have hsort : (pre' ++ xs).Pairwise (fun i j => p i ≤ p j) := by
      simpa [pre', List.append_assoc] using hs
    have hnot : v ∉ pre.toFinset := by
      have hn := hp.nodup_iff.mpr (List.nodup_finRange n)
      intro hv
      exact ((List.nodup_append.mp hn).2.2 v (List.mem_toFinset.mp hv) v (by simp)) rfl
    have hm' : cutSet marks = pre'.toFinset := by
      rw [cutSet_set_true, hm]
      ext w
      simp [pre', or_comm]
    have ha' : next = cutDemand err pre'.toFinset := by
      rw [← hm', cutSet_set_true, hm, cutDemand, sum_insert hnot]
      change acc + err v = _
      rw [ha, add_comm]
      rfl
    have hrec := ih pre' marks next hperm hsort hm' ha'
    rw [scanM, evalExact_bind]
    change SweepPost p err (v :: xs) (evalExact (do
      let gap ← endGroupM p v xs
      if gap then
        let good : Bool ← Method.ask (R := OpRet ℝ) (.le 0 next)
        if good then scanM p err 0 xs marks next else pure (some marks)
      else scanM p err 0 xs marks next))
    rw [evalExact_bind, endGroupM_eval]
    by_cases hg : Gap p v xs
    · have hl := prefix_lower p pre xs v hp hs hg
      have hl' : cutSet marks = lower p (p v) := hm'.trans hl
      by_cases hn : 0 ≤ next
      · simp only [hg, decide_true, if_true, evalExact_bind, evalExact_ask, evalOp, hn]
        cases he : evalExact (scanM p err 0 xs marks next) with
        | none =>
          rw [he] at hrec
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · rwa [← hl', hm', ← ha']
          · exact hrec w hw
        | some S => rw [he] at hrec; exact hrec
      · simp only [hg, decide_true, if_true, evalExact_bind, evalExact_ask, evalOp, hn,
          decide_false, Bool.false_eq_true, if_false, evalExact_pure]
        exact ⟨v, hl', by rw [hm', ← ha']; exact lt_of_not_ge hn⟩
    · simp only [hg, decide_false, Bool.false_eq_true, if_false]
      cases he : evalExact (scanM p err 0 xs marks next) with
      | some S => rw [he] at hrec; exact hrec
      | none =>
        rw [he] at hrec
        intro w hw
        rcases List.mem_cons.mp hw with heq | hw
        · subst w
          cases xs with
          | nil => exact (hg trivial).elim
          | cons x xs =>
            have hle := (List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1).1 x (by simp)
            have heq : p v = p x := le_antisymm hle (le_of_not_gt hg)
            rw [heq]
            exact hrec x (by simp)
        · exact hrec w hw

-- Sketch: The exact sort is a permutation of all vertices with
-- nondecreasing potential, so the scan theorem covers every threshold.
theorem sweepM_correct : SweepPost p err (List.finRange n) (evalExact (sweepM p err 0)) := by
  let xs := evalExact (sortByM p (List.finRange n))
  have hx := sortByM_eval p (List.finRange n)
  change xs.Perm (List.finRange n) ∧ xs.Pairwise (fun i j => p i ≤ p j) at hx
  have h := scanM_correct p err [] xs (Vector.replicate n false) 0
    (by simpa using hx.1) (by simpa using hx.2) (by ext v; simp [cutSet]) (by simp [cutDemand])
  rw [sweepM, evalExact_bind]
  change SweepPost p err _ (evalExact (scanM p err 0 xs (Vector.replicate n false) 0))
  cases he : evalExact (scanM p err 0 xs (Vector.replicate n false) 0) with
  | some S => rw [he] at h; exact h
  | none =>
    rw [he] at h
    exact fun v hv => h v (hx.1.mem_iff.mpr hv)

end BlockFlow.Impl.Fair
