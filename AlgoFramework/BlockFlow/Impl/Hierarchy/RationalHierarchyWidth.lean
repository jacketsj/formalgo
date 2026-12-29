import BlockFlow.Impl.Level.RationalPublicWidth
import BlockFlow.Impl.Hierarchy.RoundedFullMeasure
import BlockFlow.Impl.Hierarchy.RationalBuilder

/-!
# Width through the complete represented hierarchy

An original-capacity grid is retained at every refinement; only
the partition labels and sparse row memberships are reconstructed.
Each level uses the same checked public scalar-width envelope.
The bounded prefix loop and final family assembly preserve that
envelope without multiplying it by the number of visited nodes.
-/

namespace BlockFlow.Impl.Hierarchy

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx BlockFlow.Approx.Level
open BlockFlow.Gen.IncidentPack

variable {n m W : ℕ} {G : Digraph n m}

/-- A width bound for every actual prefix of permitted length. -/
def PrefixWidth (inc : Incidence G) (c : Fin m → ℚ) (B r W : ℕ) : Prop :=
  ∀ s : PrefixData n, s.length ≤ levelCountBound B →
    Level.WidthTrace W (Level.roundedPublicLevelM
      (fun D a => pure (gridFloorRat D a)) ((refinementDataPlan s).value.input inc c) B r)

-- Sketch: Layout computation and partition appending are pure.
-- The checked level supplies the only numerical trace.
theorem roundedAdvance_trace (inc : Incidence G) (c : Fin m → ℚ) (B r : ℕ)
    (h : PrefixWidth inc c B r W) (s : PrefixData n) (hL : s.length ≤ levelCountBound B) :
    Level.WidthTrace W (roundedAdvanceM (fun D a => pure (gridFloorRat D a)) inc c B r s) :=
  (h s hL).next fun _ => Level.WidthTrace.pure _

-- Sketch: Each level appends precisely one partition on every
-- possible output path. Induct on the remaining public level count.
theorem roundedHierarchyRun_trace (inc : Incidence G) (c : Fin m → ℚ) (B r : ℕ)
    (h : PrefixWidth inc c B r W) (k : ℕ) (s : PrefixData n)
    (hL : s.length+k ≤ levelCountBound B) :
    Level.WidthTrace W (roundedHierarchyRunM (fun D a => pure (gridFloorRat D a)) inc c B r k s) := by
  induction k generalizing s with
  | zero => exact Level.WidthTrace.pure _
  | succ k ih =>
    unfold roundedHierarchyRunM
    have hp := Level.RationalPost.of_ensures
      (roundedAdvanceM_length (fun D a => pure (gridFloorRat D a)) inc c B r s)
    exact (roundedAdvance_trace inc c B r h s (by omega)).bind hp
      fun t ht => ih t (by omega)

-- Sketch: The singleton start and the exact public number of
-- prefix levels satisfy the bound. Final family assembly has no
-- scalar requests.
theorem roundedBuilderRat_trace (G : Digraph n m) (c : Fin m → ℚ) (B a : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) (h : PrefixWidth (Incidence.make G) c B (gameExponent a) W) :
    Level.WidthTrace W (roundedBuilderRat G c B a) := by
  unfold roundedBuilderRat roundedBuilderM roundedPrefixM
  have hk := hierarchyStepsPlan_le B n m hn hm
  have hL : (PrefixData.start n).length + (hierarchyStepsPlan n m B).value ≤ levelCountBound B := by
    change 1 + _ ≤ 1 + 3 * logCount B
    omega
  exact (roundedHierarchyRun_trace (Incidence.make G) c B (gameExponent a) h
    (hierarchyStepsPlan n m B).value (PrefixData.start n) hL).next fun _ => Level.WidthTrace.pure _

end BlockFlow.Impl.Hierarchy
