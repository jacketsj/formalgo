import BlockFlow.Impl.Level.DriverWork
import BlockFlow.Impl.PackedGraph.Work

/-!
# Structural visits in the represented level driver

Measure preparation and restricted label scans separately from the
scalar and random-bit requests. The preparation allowance is the
proved incidence/membership and radix plan count. Child extraction
visits active slots; leaf and merge labels visit only their restricted
records. The measurement excludes supplied node internals.
-/

namespace BlockFlow.Impl.Level

open Engine BlockFlow.Gen BlockFlow.Gen.IncidentPack BlockFlow.Impl.PackedGraph
open BlockFlow.Approx.Level

variable {V : Type} {n m L : ℕ} {G : Digraph n m} {cuts : List (Finset (Fin n))}
variable (x : Input V G cuts L)

-- Sketch: Each parent vertex contributes at least its unit record.
include x in
theorem length_le_mass (vs : List (Fin n)) (hn : vs.Nodup) :
    vs.length ≤ mass G vs := by
  unfold mass
  rw [← incidence_mass x.inc hn]
  omega

-- Sketch: The partition reads the active array, and inverse-index
-- translation preserves total child length.
theorem children_length (vs : List (Fin n)) (hn : vs.Nodup) (scratch : Scratch n)
    (s : BlockFlow.Impl.Repair.SplitData (packedSize vs)) :
    (x.children vs hn scratch s).left.length +
      (x.children vs hn scratch s).right.length = vs.length :=
  Data.childLists_length (x.prepare vs hn scratch).1.2 (packedSize_ge hn)
    (Method.readVector s.mask)

/-- Local packing structural plan allowance. -/
def packingBill (vs : List (Fin n)) (hn : vs.Nodup) (scratch : Scratch n) : ℕ :=
  preparationWork x.inc (RankedParent.prepare vs hn scratch.marks scratch.clear scratch.ranks)
    hn (members := x.members)

/-- Coefficient for packing and a fixed number of subsequent child
and label passes. Root allocation and scatter are accounted apart. -/
def structuralUnit (L rows : ℕ) : ℕ := 128 * (rows.log2 + 1) * (L + 1) + 24

-- Sketch: Preparation uses the exact radix/scan allowance and the
-- remaining linear scans fit the additional coefficient.
theorem packingBill_le (vs : List (Fin n)) (hn : vs.Nodup) (scratch : Scratch n) :
    packingBill x vs hn scratch + 16 * vs.length + 8 ≤
      structuralUnit L cuts.length * (1 + mass G vs) := by
  have hp := preparationWork_le x.inc
    (RankedParent.prepare vs hn scratch.marks scratch.clear scratch.ranks)
    hn x.indexed x.overlap x.cover
  change packingBill x vs hn scratch ≤
    128 * (cuts.length.log2 + 1) * (L + 1) * (1 + mass G vs) at hp
  have hl := length_le_mass x vs hn
  unfold structuralUnit
  rw [Nat.add_mul]
  omega

variable {Q : Type} {R : Q → Type} (node : NodeCall R V n m)

/-- Structural measurement of the same represented recursion. The
-- leaf and split scans use the current parent record count. -/
def measuredRun : ℕ → (vs : List (Fin n)) → vs.Nodup → Scratch n →
    Method R ((Labels n × Scratch n) × ℕ)
  | 0, vs, _, scratch => pure ((Labels.leaf vs, scratch), 4 * vs.length + 2)
  | fuel + 1, vs, hn, scratch =>
    if vs.isEmpty then pure ((Labels.leaf vs, scratch), 4 * vs.length + 2)
    else do
      let prepared := x.prepare vs hn scratch
      let bill := packingBill x vs hn scratch
      let reply ← node prepared.1.2
      match reply with
      | none => pure ((Labels.leaf vs, prepared.2), bill + 4 * vs.length + 4)
      | some s =>
        let kids := Children.ofData prepared.1.2 (packedSize_ge hn) s (x.children_nodup vs hn scratch s)
        let left ← measuredRun fuel kids.left kids.left_nodup prepared.2
        let right ← if s.recurRight then measuredRun fuel kids.right kids.right_nodup left.1.2
          else pure ((Labels.leaf kids.right, left.1.2), 4 * kids.right.length + 2)
        pure ((Labels.merge left.1.1 right.1.1, right.1.2),
          bill + 16 * vs.length + 8 + left.2 + right.2)

-- Sketch: Erasing the meter leaves the original recursion, since
-- only the labels and scratch enter its continuation.
theorem measuredRun_value (fuel : ℕ) (vs : List (Fin n)) (hn : vs.Nodup) (scratch : Scratch n) :
    Prod.fst <$> measuredRun x node fuel vs hn scratch = runM x node fuel vs hn scratch := by
  induction fuel generalizing vs scratch with
  | zero => rfl
  | succ fuel ih =>
    unfold measuredRun runM
    split
    · rfl
    · rw [← bind_pure_comp, bind_assoc]
      apply congrArg (fun f => node (x.prepare vs hn scratch).1.2 >>= f)
      funext reply
      cases reply with
      | none => rfl
      | some s =>
        let prepared := x.prepare vs hn scratch
        let kids := x.children vs hn scratch s
        change ((measuredRun x node fuel kids.left kids.left_nodup prepared.2 >>= _) >>= _) =
          (runM x node fuel kids.left kids.left_nodup prepared.2 >>= _)
        rw [bind_assoc]
        conv_rhs => rw [← ih kids.left kids.left_nodup prepared.2, ← bind_pure_comp, bind_assoc]
        apply congrArg (fun f => measuredRun x node fuel kids.left kids.left_nodup prepared.2 >>= f)
        funext left
        simp only [pure_bind]
        by_cases hr : s.recurRight = true
        · simp only [hr, if_true]
          rw [bind_assoc]
          change (measuredRun x node fuel kids.right kids.right_nodup left.1.2 >>= _) =
            (runM x node fuel kids.right kids.right_nodup left.1.2 >>= _)
          rw [← ih kids.right kids.right_nodup left.1.2, ← bind_pure_comp, bind_assoc]
          congr 1
        · have hr' : s.recurRight = false := Bool.eq_false_of_not_eq_true hr
          simp only [hr', Bool.false_eq_true, if_false, pure_bind]

end BlockFlow.Impl.Level
