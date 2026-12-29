import BlockFlow.Impl.CMGPrep.Weights
import BlockFlow.Impl.CMGPrep.Incidence
import BlockFlow.Spec.RationalData

/-!
# Rational linkage of sparse degree and inflow accumulators

The packed graph endpoints and masks are already finite indices.
Each arithmetic pass updates related scalar cells, retaining the
representation through the actual vector and list traversals.
-/

namespace BlockFlow.Impl.CMGPrep

open Engine BlockFlow.Spec

variable {n m : ℕ} (G : Digraph n m)

-- Sketch: The shared Boolean selection chooses identical edges.
-- Both endpoint updates are additions on related entries.
theorem degreeStep_rat {c : Fin m → ℚ} {d : Fin m → ℝ} (hc : IndexedRep ScalarRep c d)
    (selected : Fin m → Bool) {a : Vector ℚ n} {b : Vector ℝ n} (hab : VectorRep ScalarRep a b)
    (e : Fin m) : RatLink (VectorRep ScalarRep) (degreeStep G c selected a e) (degreeStep G d selected b e) := by
  unfold degreeStep
  split
  · refine (ratLink_add (hab (G.tail e)) (hc e)).bind fun x y hxy => ?_
    have hnext := hab.set (G.tail e) hxy
    exact (ratLink_add (hnext (G.head e)) (hc e)).bind fun x' y' hh => RatLink.pure (hnext.set _ hh)
  · exact RatLink.pure hab

-- Sketch: Zero initializes both accumulators, and the edge scan
-- preserves their pointwise representation.
theorem degreeM_rat {c : Fin m → ℚ} {d : Fin m → ℝ} (hc : IndexedRep ScalarRep c d)
    (selected : Fin m → Bool) : RatLink (IndexedRep ScalarRep) (degreeM G c selected) (degreeM G d selected) := by
  unfold degreeM
  refine (ratLink_const 0).bind fun z w hz => ?_
  exact (RatLink.foldlM_same (fun _ _ e hab => degreeStep_rat G hc selected hab e)
    (VectorRep.replicate (n := n) hz) (List.finRange m)).bind fun a b h => RatLink.pure h

-- Sketch: The sign of the edge contribution is fixed by the
-- incidence update. Additions and subtractions preserve the entries.
theorem inflowStep_rat {c : Fin m → ℚ} {d : Fin m → ℝ} (hc : IndexedRep ScalarRep c d)
    {a : Vector ℚ n} {b : Vector ℝ n} (hab : VectorRep ScalarRep a b) (e : Fin m) :
    RatLink (VectorRep ScalarRep) (inflowStep G c a e) (inflowStep G d b e) := by
  unfold inflowStep
  refine (ratLink_sub (hab (G.tail e)) (hc e)).bind fun x y hxy => ?_
  have hnext := hab.set (G.tail e) hxy
  exact (ratLink_add (hnext (G.head e)) (hc e)).bind fun x' y' hh => RatLink.pure (hnext.set _ hh)

-- Sketch: The signed incidence fold uses related zero seeds and
-- maintains the cellwise relation over the shared edge order.
theorem inflowM_rat {c : Fin m → ℚ} {d : Fin m → ℝ} (hc : IndexedRep ScalarRep c d) :
    RatLink (IndexedRep ScalarRep) (inflowM G c) (inflowM G d) := by
  unfold inflowM
  refine (ratLink_const 0).bind fun z w hz => ?_
  exact (RatLink.foldlM_same (fun _ _ e hab => inflowStep_rat G hc hab e)
    (VectorRep.replicate (n := n) hz) (List.finRange m)).bind fun a b h => RatLink.pure h

/-- Degree tables and parent total agree pointwise. -/
structure Weights.RatRep (a : Weights ℚ n) (b : Weights ℝ n) : Prop where
  actual : IndexedRep ScalarRep a.actual b.actual
  padded : IndexedRep ScalarRep a.padded b.padded
  total : ScalarRep a.total b.total

-- Sketch: Both exact comparisons agree; select the same related operand.
theorem pad_rat {a b : ℚ} {x y : ℝ} (ha : ScalarRep a x) (hb : ScalarRep b y) :
    RatLink ScalarRep (pad a b) (pad x y) := by
  unfold pad
  exact (ratLink_le hb ha).bind_eq fun (test : Bool) => RatLink.pure (related_ite (test = true) ha hb)

-- Sketch: The shared selected-edge predicate gives related degrees.
-- The masked, padded and summed weights then use related values.
theorem weightsM_rat {c : Fin m → ℚ} {d : Fin m → ℝ} (hc : IndexedRep ScalarRep c d)
    (P : Fin n → ℕ) (active : Fin n → Bool) :
    RatLink Weights.RatRep (weightsM G c P active) (weightsM G d P active) := by
  unfold weightsM
  refine (degreeM_rat G hc (selectedEdge G P active)).bind fun a b hab => ?_
  refine (ratLink_const 0).bind fun z w hz => ?_
  refine (ratLink_const 1).bind fun o q ho => ?_
  have hactual : ∀ v, ScalarRep (if active v then a v else z) (if active v then b v else w) :=
    fun v => related_ite (active v = true) (hab v) hz
  refine (RatLink.gather scalarRep_default (fun v => pad_rat ho (hactual v))).bind fun pa pb hp => ?_
  exact (ratLink_sumFold (List.finRange n) hz hactual).bind fun ta tb ht => RatLink.pure ⟨hactual, hp, ht⟩

end BlockFlow.Impl.CMGPrep
