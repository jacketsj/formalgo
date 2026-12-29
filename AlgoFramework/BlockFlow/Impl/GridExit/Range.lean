import BlockFlow.Impl.GridExit.RoundVectors

/-!
# D12: integer range on every scalar reply path

Even an arbitrary comparison reply can only select a subinterval
of the original bracket. The scalar service may therefore be
opaque throughout the range analysis. The intermediate integer
bracket and gathered words are bounded independently of scalar
correctness.
-/

namespace BlockFlow.Impl.GridExit

open Engine BlockFlow.Spec BlockFlow.Gen.BinaryRounding

/-- Every midpoint stays in its ordered bracket. In particular
the sum formed before dividing by two is within twice the
endpoint magnitude bound. -/
-- Sketch: Euclidean division by the positive divisor two is
-- monotone on integers; the absolute sum uses the triangle inequality.
theorem floorMid_range {lo hi : ℤ} (h : lo ≤ hi) :
    lo ≤ (lo + hi) / 2 ∧ (lo + hi) / 2 ≤ hi := by omega

/-- Every scalar reply path returns an integer in the initial
bracket, whether or not the scalar comparisons were exact. -/
-- Sketch: Both recursive brackets are ordered subintervals.
theorem floorPlanM_range {V : Type} (μ : ℕ) (x : V) (k : ℕ) (lo hi : ℤ)
    (h : lo ≤ hi) :
    (floorPlanM μ x k lo hi).Ensures (fun z => lo ≤ z.value ∧ z.value ≤ hi) := by
  induction k generalizing lo hi with
  | zero => exact ⟨le_rfl, h⟩
  | succ k ih =>
    obtain ⟨hmlo, hmhi⟩ := floorMid_range h
    simp only [floorPlanM, Method.ensures_bind, Method.ensures_ask, Charged.pay_value]
    intro z below
    cases below
    · simp only [Bool.false_eq_true, if_false, Method.ensures_bind, Method.ensures_pure]
      exact (ih lo ((lo + hi) / 2) hmlo).weaken (fun w hw => by
        simpa only [Charged.thenDo_value] using And.intro hw.1 (hw.2.trans hmhi))
    · simp only [if_true, Method.ensures_bind, Method.ensures_pure]
      exact (ih ((lo + hi) / 2) hi hmhi).weaken (fun w hw => by
        simpa only [Charged.thenDo_value] using And.intro (hmlo.trans hw.1) hw.2)

/-- The symmetric rounding bracket bounds every computed numerator. -/
-- Sketch: Transfer the two endpoint inequalities to an absolute bound.
theorem roundScalarM_range {V : Type} (r : RoundSettings) (x : V) :
    (roundScalarM r x).Ensures (fun z => |z.value| ≤ (r.radius : ℤ)) := by
  exact (floorPlanM_range r.denom x r.steps (-(r.radius : ℤ)) (r.radius : ℤ)
    (by omega)).weaken (fun _ hz => abs_le.mpr hz)

/-- Every blend numerator is bounded inside the fixed bracket. -/
-- Sketch: The scalar ratio replies are arbitrary; only the bracket
-- proof controls the subsequently returned integer.
theorem blendAtM_range {V : Type} {n m : ℕ} (r : RoundSettings) (U : Vector ℤ m)
    (s : Scalars V n m) (e : Fin m) :
    (blendAtM r U s e).Ensures (fun z => |z.value| ≤ (r.radius : ℤ)) := by
  simp only [blendAtM, Method.ensures_bind, Method.ensures_pure]
  refine Method.any_reply _ _ ?_
  intro x
  exact (roundScalarM_range r x).weaken (fun _ hz => hz)

/-- Every anchor-relative price numerator lies in the same bracket. -/
-- Sketch: Apply the bound to the returned opaque price.
theorem priceAtM_range {V : Type} {n m : ℕ} (r : RoundSettings)
    (s : Scalars V n m) (v : Fin n) :
    (priceAtM r s v).Ensures (fun z => |z.value| ≤ (r.radius : ℤ)) := by
  simp only [priceAtM, Method.ensures_bind, Method.ensures_pure]
  refine Method.any_reply _ _ ?_
  intro x
  exact (roundScalarM_range r x).weaken (fun _ hz => hz)

/-- The entire gather fold preserves a uniform magnitude bound. -/
-- Sketch: One entry update retains the property at all other
-- indices and uses the supplied entry bound at the overwritten index.
theorem gatherFoldM_range {V : Type} {n : ℕ}
    (f : Fin n → Method (OpRet V) (Charged ℤ))
    (C : ℤ) (hf : ∀ e, (f e).Ensures (fun z => |z.value| ≤ C))
    (es : List (Fin n)) (v : Vector ℤ n) (hv : ∀ i, |vectorFn v i| ≤ C) :
    (gatherFoldM f es v).Ensures (fun z => ∀ i, |vectorFn z.value i| ≤ C) := by
  induction es generalizing v with
  | nil => exact hv
  | cons e es ih =>
    simp only [gatherFoldM, Method.ensures_bind, Method.ensures_pure, Charged.pay_value]
    refine (hf e).weaken ?_
    intro z hz
    have hw (i : Fin n) : |vectorFn (v.set e.val z.value) i| ≤ C := by
      by_cases he : e = i
      · subst i
        simpa [vectorFn] using hz
      · simpa [vectorFn, Vector.getElem_set, Fin.val_inj, he, Ne.symm he] using hv i
    exact (ih (v.set e.val z.value) hw).weaken (fun _ ht => ht)

/-- Every possible reply path produces a vector all of whose
entries satisfy the common bound. -/
-- Sketch: The allocated zero vector satisfies the nonnegative bound.
theorem gatherPlanM_range {V : Type} {n : ℕ}
    (f : Fin n → Method (OpRet V) (Charged ℤ))
    (C : ℤ) (hC : 0 ≤ C) (hf : ∀ e, (f e).Ensures (fun z => |z.value| ≤ C)) :
    (gatherPlanM f).Ensures (fun z => ∀ i, |vectorFn z.value i| ≤ C) := by
  simp only [gatherPlanM, Method.ensures_bind, Method.ensures_pure, Charged.pay_value]
  exact (gatherFoldM_range f C hf (List.finRange n) (Vector.replicate n 0)
    (fun _ => by simp [vectorFn, hC])).weaken (fun _ hz => hz)

/-- Both rounded words are bounded by the public radius on every
possible scalar path. The same bound holds throughout their gather. -/
-- Sketch: Apply the independent scalar bracket bounds to each gather.
theorem roundVectorsM_range {V : Type} {n m : ℕ}
    (r : RoundSettings) (U : Vector ℤ m) (s : Scalars V n m) :
    (roundVectorsM r U s).Ensures (fun z =>
      (∀ e, |vectorFn z.value.blend e| ≤ (r.radius : ℤ)) ∧
      (∀ v, |vectorFn z.value.price v| ≤ (r.radius : ℤ))) := by
  simp only [roundVectorsM, Method.ensures_bind, Method.ensures_pure]
  refine (gatherPlanM_range _ _ (by positivity)
    (fun e => blendAtM_range r U s e)).weaken ?_
  intro a ha
  exact (gatherPlanM_range _ _ (by positivity) (fun v => priceAtM_range r s v)).weaken
    (fun _ hb => ⟨ha, hb⟩)

end BlockFlow.Impl.GridExit
