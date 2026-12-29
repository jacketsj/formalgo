import BlockFlow.Impl.Level.Structural

/-!
# Pathwise bound for measured structural recursion

The restricted label records returned on all reply paths have exactly
the size of the visited parent. The two child costs use the disjoint
sum of the parent's incidence weights, regardless of split validity.
The measured driver overhead has a linear bound per recursion depth.
-/

namespace BlockFlow.Impl.Level

open Engine BlockFlow.Gen BlockFlow.Gen.IncidentPack BlockFlow.Impl.PackedGraph
open BlockFlow.Approx.Level

variable {V : Type} {n m L : ℕ} {G : Digraph n m} {cuts : List (Finset (Fin n))}
variable (x : Input V G cuts L)

-- Sketch: The leaf label map uses one pass over the restricted
-- vertices. Its structural charge fits the unit allowance.
include x in
theorem leaf_bill_le (vs : List (Fin n)) (hn : vs.Nodup) :
    4 * vs.length + 2 ≤ structuralUnit L cuts.length * (1 + mass G vs) := by
  have hl := length_le_mass x vs hn
  have hU : 24 ≤ structuralUnit L cuts.length := by unfold structuralUnit; omega
  exact (show 4 * vs.length + 2 ≤ 24 * (1 + mass G vs) by omega).trans
    (Nat.mul_le_mul_right _ hU)

variable {Q : Type} {R : Q → Type} (node : NodeCall R V n m)

-- Sketch: Induct over remaining depth. The two child label lengths
-- sum to the original length, so the merge is priced by its actual
-- vertex count. The two child masses sum exactly to parent mass;
-- their affine constants are absorbed at a nonempty internal parent.
theorem measuredRun_work (fuel : ℕ) (vs : List (Fin n)) (hn : vs.Nodup) (scratch : Scratch n) :
    (measuredRun x node fuel vs hn scratch).Ensures (fun out =>
      out.1.1.length = vs.length ∧
      out.2 ≤ structuralUnit L cuts.length * (1 + (3 * fuel + 1) * mass G vs)) := by
  let U := structuralUnit L cuts.length
  induction fuel generalizing vs scratch with
  | zero =>
    simp only [measuredRun, Method.ensures_pure, Nat.mul_zero, Nat.zero_add, Nat.one_mul]
    change (Labels.leaf vs).length = vs.length ∧ 4 * vs.length + 2 ≤ U * (1 + mass G vs)
    exact ⟨by simp [Labels.leaf], leaf_bill_le x vs hn⟩
  | succ fuel ih =>
    unfold measuredRun
    let w := mass G vs
    let J := 3 * fuel + 1
    have hfac : 1 ≤ 3 * (fuel + 1) + 1 := by omega
    split
    · apply (Method.ensures_pure _ _).mpr
      refine ⟨by simp [Labels.leaf], (leaf_bill_le x vs hn).trans ?_⟩
      apply Nat.mul_le_mul_left
      exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_right w hfac) _
    next hne =>
      have hp : 0 < w := mass_pos vs (by simpa using hne)
      have hbill := packingBill_le x vs hn scratch
      change packingBill x vs hn scratch + 16 * vs.length + 8 ≤ U * (1 + w) at hbill
      rw [Method.ensures_bind]
      apply Method.any_reply
      intro reply
      cases reply with
      | none =>
        apply (Method.ensures_pure _ _).mpr
        refine ⟨by simp [Labels.leaf], ?_⟩
        calc
          _ ≤ U * (1 + w) := (by omega : _ ≤ packingBill x vs hn scratch + 16 * vs.length + 8).trans hbill
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_left
            (by simpa using Nat.mul_le_mul_right w hfac) _)
      | some s =>
        let kids := x.children vs hn scratch s
        let prepared := x.prepare vs hn scratch
        have hmass := children_mass x vs hn scratch s
        change mass G kids.left + mass G kids.right = w at hmass
        have hlen := children_length x vs hn scratch s
        change kids.left.length + kids.right.length = vs.length at hlen
        change (measuredRun x node fuel kids.left kids.left_nodup prepared.2 >>= _).Ensures _
        rw [Method.ensures_bind]
        refine (ih kids.left kids.left_nodup prepared.2).weaken ?_
        intro left hleft
        change left.1.1.length = kids.left.length ∧
          left.2 ≤ U * (1 + J * mass G kids.left) at hleft
        have finish : ∀ (right : (Labels n × Scratch n) × ℕ),
            right.1.1.length = kids.right.length →
            right.2 ≤ U * (1 + J * mass G kids.right) →
            (Labels.merge left.1.1 right.1.1).length = vs.length ∧
            packingBill x vs hn scratch + 16 * vs.length + 8 + left.2 + right.2 ≤
              U * (1 + (3 * (fuel + 1) + 1) * w) := by
          intro right hrl hrw
          refine ⟨by rw [Labels.merge_length, hleft.1, hrl, hlen], ?_⟩
          calc
            _ ≤ U * (1 + w) + U * (1 + J * mass G kids.left) +
              U * (1 + J * mass G kids.right) :=
                Nat.add_le_add (Nat.add_le_add hbill hleft.2) hrw
            _ = U * (3 + w + J * w) := by rw [← hmass]; ring
            _ ≤ _ := by
              apply Nat.mul_le_mul_left
              dsimp [J]
              ring_nf
              omega
        by_cases hr : s.recurRight = true
        · simp only [hr, if_true, Method.ensures_bind]
          exact (ih kids.right kids.right_nodup left.1.2).weaken fun right hright =>
            finish right hright.1 hright.2
        · have hr' : s.recurRight = false := Bool.eq_false_of_not_eq_true hr
          simp only [hr', Bool.false_eq_true, if_false]
          apply finish
          · change (Labels.leaf kids.right).length = kids.right.length
            simp [Labels.leaf]
          · refine (leaf_bill_le x kids.right kids.right_nodup).trans ?_
            apply Nat.mul_le_mul_left
            exact Nat.add_le_add_left (by
              have hj : 1 ≤ J := by dsimp [J]; omega
              simpa using Nat.mul_le_mul_right (mass G kids.right) hj) _

/-- Root measurement includes initialization of the two scratch
arrays and root list, and the final indexed label scatter. -/
def measuredLevelM (depth : ℕ) : Method R ((Fin n → ℕ) × ℕ) := do
  let out ← measuredRun x node depth (List.finRange n) (List.nodup_finRange n) (Scratch.empty n)
  pure (Method.readVector (out.1.1.scatter (Vector.replicate n 0)), out.2 + 8 * n + 4)

-- Sketch: Erasing the measured root recursively erases its
-- structural allowance and leaves the same one-time root scatter.
theorem measuredLevelM_value (depth : ℕ) :
    Prod.fst <$> measuredLevelM x node depth = levelM x node depth := by
  unfold measuredLevelM levelM
  rw [← bind_pure_comp, bind_assoc]
  conv_rhs => rw [← measuredRun_value x node, ← bind_pure_comp, bind_assoc]
  congr 1

-- Sketch: The root mass is n+2m. Charge its one global initialization
-- and scatter in addition to the actual recursive structural bound.
theorem measuredLevelM_work (depth : ℕ) :
    (measuredLevelM x node depth).Ensures (fun out =>
      out.2 ≤ structuralUnit L cuts.length * (1 + (3 * depth + 1) * (n + 2 * m)) + 8 * n + 4) := by
  rw [measuredLevelM, Method.ensures_bind]
  have h := measuredRun_work x node depth (List.finRange n) (List.nodup_finRange n) (Scratch.empty n)
  simp only [mass, List.toFinset_finRange, vertexFee_sum] at h
  exact h.weaken fun out hout => (Method.ensures_pure _ _).mpr (by dsimp; omega)

end BlockFlow.Impl.Level
