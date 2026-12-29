import BlockFlow.Impl.Level.NodeMeasure
import BlockFlow.Impl.Level.StructuralWork

/-!
# Represented recursion with measured node internals

The compact driver executes measured nodes, accumulating both their
actual fees and the local preparation/label allowance. The allowance
is computed from incidence-list lengths, avoiding replay of the
packing sort merely to compute its charge. All node failures retain
the incurred charge.
-/

namespace BlockFlow.Impl.Level

open Engine BlockFlow.Gen BlockFlow.Gen.IncidentPack BlockFlow.Impl.PackedGraph
open BlockFlow.Approx.Level

variable {V : Type} [Inhabited V] {n m L : ℕ} {G : Digraph n m}
variable {cuts : List (Finset (Fin n))} (x : Input V G cuts L)

/-- Compute a sparse local preparation and label allowance directly
from the current parent's incidence-list volumes. -/
def localStructuralBill (vs : List (Fin n)) : ℕ :=
  structuralUnit L cuts.length * (1 + vs.length + x.inc.visits (vs := vs))

-- Sketch: The incidence mass identity identifies the executable
-- allowance with the affine mass bound.
theorem localStructuralBill_eq (vs : List (Fin n)) (hn : vs.Nodup) :
    localStructuralBill x vs = structuralUnit L cuts.length * (1 + mass G vs) := by
  unfold localStructuralBill mass
  rw [← incidence_mass x.inc hn]
  congr 1
  omega

-- Sketch: The verified preparation and all additional label scans
-- fit the executable local allowance.
theorem packingBill_le_local (vs : List (Fin n)) (hn : vs.Nodup) (scratch : Scratch n) :
    packingBill x vs hn scratch + 16 * vs.length + 8 ≤ localStructuralBill x vs := by
  rw [localStructuralBill_eq x vs hn]
  exact packingBill_le x vs hn scratch

variable {Q : Type} {R : Q → Type} (node : MeasuredNodeCall R V n m)

/-- Execute the actual packed recursion, measuring the internal node
-- calls as well as the sparse local preparation and label work. -/
def fullMeasuredRun : ℕ → (vs : List (Fin n)) → vs.Nodup → Scratch n →
    Method R ((Labels n × Scratch n) × ℕ)
  | 0, vs, _, scratch => pure ((Labels.leaf vs, scratch), 4 * vs.length + 2)
  | fuel + 1, vs, hn, scratch =>
    if vs.isEmpty then pure ((Labels.leaf vs, scratch), 4 * vs.length + 2)
    else do
      let prepared := x.prepare vs hn scratch
      let bill := localStructuralBill x vs
      let out ← node prepared.1.2
      match out.value with
      | none => pure ((Labels.leaf vs, prepared.2), bill + out.cost)
      | some s =>
        let kids := Children.ofData prepared.1.2 (packedSize_ge hn) s
          (x.children_nodup vs hn scratch s)
        let left ← fullMeasuredRun fuel kids.left kids.left_nodup prepared.2
        let right ← if s.recurRight then fullMeasuredRun fuel kids.right kids.right_nodup left.1.2
          else pure ((Labels.leaf kids.right, left.1.2), 4 * kids.right.length + 2)
        pure ((Labels.merge left.1.1 right.1.1, right.1.2),
          bill + out.cost + left.2 + right.2)

-- Sketch: Erasing the measured node and recursively discarding the
-- meters leaves every output label and scratch update unchanged.
theorem fullMeasuredRun_value (fuel : ℕ) (vs : List (Fin n)) (hn : vs.Nodup)
    (scratch : Scratch n) :
    Prod.fst <$> fullMeasuredRun x node fuel vs hn scratch =
      runM x (MeasuredNodeCall.erase node) fuel vs hn scratch := by
  induction fuel generalizing vs scratch with
  | zero => rfl
  | succ fuel ih =>
    unfold fullMeasuredRun runM
    split
    · rfl
    · rw [← bind_pure_comp, bind_assoc]
      change _ = ((Charged.value <$> node (x.prepare vs hn scratch).1.2) >>= _)
      conv_rhs => rw [← bind_pure_comp, bind_assoc]
      apply congrArg (fun f => node (x.prepare vs hn scratch).1.2 >>= f)
      funext out
      simp only [pure_bind]
      cases hv : out.value with
      | none => rfl
      | some s =>
        let prepared := x.prepare vs hn scratch
        let kids := x.children vs hn scratch s
        change ((fullMeasuredRun x node fuel kids.left kids.left_nodup prepared.2 >>= _) >>= _) =
          (runM x (MeasuredNodeCall.erase node) fuel kids.left kids.left_nodup prepared.2 >>= _)
        rw [bind_assoc]
        conv_rhs => rw [← ih kids.left kids.left_nodup prepared.2, ← bind_pure_comp, bind_assoc]
        apply congrArg (fun f => fullMeasuredRun x node fuel kids.left kids.left_nodup prepared.2 >>= f)
        funext left
        simp only [pure_bind]
        by_cases hr : s.recurRight = true
        · simp only [hr, if_true]
          rw [bind_assoc]
          change (fullMeasuredRun x node fuel kids.right kids.right_nodup left.1.2 >>= _) =
            (runM x (MeasuredNodeCall.erase node) fuel kids.right kids.right_nodup left.1.2 >>= _)
          rw [← ih kids.right kids.right_nodup left.1.2, ← bind_pure_comp, bind_assoc]
          congr 1
        · have hr' : s.recurRight = false := Bool.eq_false_of_not_eq_true hr
          simp only [hr', Bool.false_eq_true, if_false, pure_bind]

/-- Root-level measurement includes the one-time scratch initialization
-- and final indexed scatter. -/
def fullMeasuredLevelM (depth : ℕ) : Method R ((Fin n → ℕ) × ℕ) := do
  let out ← fullMeasuredRun x node depth (List.finRange n) (List.nodup_finRange n) (Scratch.empty n)
  pure (Method.readVector (out.1.1.scatter (Vector.replicate n 0)), out.2 + 8 * n + 4)

-- Sketch: Erase the full measured recursion and retain the same
-- final scatter as the original represented driver.
theorem fullMeasuredLevelM_value (depth : ℕ) :
    Prod.fst <$> fullMeasuredLevelM x node depth = levelM x (MeasuredNodeCall.erase node) depth := by
  unfold fullMeasuredLevelM levelM
  rw [← bind_pure_comp, bind_assoc]
  conv_rhs => rw [← fullMeasuredRun_value x node, ← bind_pure_comp, bind_assoc]
  congr 1

end BlockFlow.Impl.Level
