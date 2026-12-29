import BlockFlow.Impl.Level.FullMeasureWork
import BlockFlow.Impl.Level.NodeMeasureBudget
import BlockFlow.Impl.Level.StructuralBounds

/-!
# Fully measured level envelope

The actual compact preparation's dimensions and sparse row guarantees
specialize the node budget. Each recursive parent is charged by its
actual incidence mass, so the resulting coefficient is independent
of the sizes of other branches.
-/

namespace BlockFlow.Impl.Level

open Engine BlockFlow.Gen BlockFlow.Gen.IncidentPack BlockFlow.Impl.PackedGraph
open BlockFlow.Approx.Level BlockFlow.Impl.Fair

variable {V : Type} [Inhabited V] {n m L : ℕ} {G : Digraph n m}
variable {cuts : List (Finset (Fin n))} (x : Input V G cuts L)

-- Sketch: Apply the measured node work theorem to each actual
-- packed representation. Its local vertex and edge counts fit
-- twice the affine mass of the original parent.
theorem packedNodeMeasured_within (B r T : ℕ) (hn : n ≤ B) (hm : m ≤ B)
    (hL : L ≤ levelCountBound B) (φ ε qRound qRepair : V) :
    NodeMeasuredWithin x (packedNodeMeasured (publicCounts B r) φ ε qRound qRepair T)
      (2 * nodeStructuralUnit B r T) := by
  intro vs hv scratch
  let k := packedSize vs
  let l := (x.prepare vs hv scratch).1.1
  have hd := preparedDims_le x vs hv scratch
  have hs := preparedSize_le x vs hv scratch
  obtain ⟨p, hrep⟩ := x.prepare_rep vs hv scratch
  refine (packedNodeMeasured_work hrep B r (hd.1.trans hn) (hd.2.trans hm)
    hL φ ε qRound qRepair T).weaken fun out hout => hout.trans ?_
  change nodeStructuralUnit B r T * (k + l + 1) ≤ _
  calc
    _ ≤ nodeStructuralUnit B r T * (2 * (1 + mass G vs)) :=
      Nat.mul_le_mul_left _ (by change k + l ≤ _ at hs; omega)
    _ = _ := by ring

/-- Explicit per-incidence structural coefficient of one fully
measured level, excluding the integer and scalar-constant setup. -/
def fullLevelStructuralPolynomial (B r : ℕ) : ℕ :=
  (3224 * logCount B ^ 2 + 2 * nodeStructuralPolynomial B r) *
    (3 * depthBound B r + 2) + 12

-- Sketch: Enlarge the node and packing coefficients with the
-- polynomial bounds, then factor out the root incidence size.
theorem packedMeasuredLevelM_poly (B r T depth : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) (hL : L ≤ levelCountBound B)
    (hT : T ≤ roundBound B r) (hd : depth ≤ depthBound B r)
    (hne : ∀ C ∈ cuts, C.Nonempty) (φ ε qRound qRepair : V) :
    (fullMeasuredLevelM x (packedNodeMeasured (publicCounts B r) φ ε qRound qRepair T)
      depth).Ensures (fun out => out.2 ≤ fullLevelStructuralPolynomial B r * (1 + n + 2 * m)) := by
  let w := n + 2 * m
  let J := logCount B
  let N := nodeStructuralPolynomial B r
  let D := depthBound B r
  let U := 3224 * J ^ 2 + 2 * N
  have hU : structuralUnit L cuts.length + 2 * nodeStructuralUnit B r T ≤ U :=
    Nat.add_le_add (structuralUnit_le B hn hL x.overlap hne)
      (Nat.mul_le_mul_left _ (nodeStructuralUnit_le_poly B r T hT))
  refine (fullMeasuredLevelM_work x _ _ (packedNodeMeasured_within x B r T hn hm hL
    φ ε qRound qRepair) depth).weaken fun out hout => hout.trans ?_
  change (structuralUnit L cuts.length + 2 * nodeStructuralUnit B r T) *
    (1 + (3 * depth + 1) * w) + 8 * n + 4 ≤ (U * (3 * D + 2) + 12) * (1 + n + 2 * m)
  rw [Nat.add_assoc]
  calc
    _ ≤ U * (1 + (3 * D + 1) * w) + (8 * n + 4) := by
      apply Nat.add_le_add
      · exact Nat.mul_le_mul hU (by gcongr)
      · omega
    _ ≤ U * ((3 * D + 2) * (1 + w)) + 12 * (1 + w) := by
      apply Nat.add_le_add
      · apply Nat.mul_le_mul_left
        rw [show (3 * D + 2) * (1 + w) = (3 * D + 2) + (3 * D + 2) * w by ring]
        exact Nat.add_le_add (by omega) (Nat.mul_le_mul_right w (by omega))
      · unfold w
        omega
    _ = _ := by unfold w; ring

end BlockFlow.Impl.Level
