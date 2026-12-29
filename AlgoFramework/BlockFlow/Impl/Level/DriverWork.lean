import BlockFlow.Impl.Level.Driver
import BlockFlow.Approx.Level.Work
import Engine.AllowancePost

/-!
# Pathwise local-size work of the represented level

Every node consumes its own parent incidence mass. On every possible
reply path, its two child lists partition the actual parent list,
even when the split mask is not a good algorithmic cut. Charge a
local allowance affine in that mass. Threading scratch and merging
the restricted records does not ask scalar or random services.
-/

namespace BlockFlow.Impl.Level

open Engine BlockFlow.Gen BlockFlow.Gen.IncidentPack BlockFlow.Impl.PackedGraph
open BlockFlow.Approx.Level Finset

variable {V : Type} {n m L : ℕ} {G : Digraph n m} {cuts : List (Finset (Fin n))}
variable (x : Input V G cuts L)

/-- Original vertex/edge incidence mass of a represented parent. -/
def mass (G : Digraph n m) (vs : List (Fin n)) : ℕ :=
  ∑ v ∈ vs.toFinset, vertexFee G v

-- Sketch: Every visited nonempty parent contains at least one
-- unit vertex record.
theorem mass_pos (vs : List (Fin n)) (h : vs ≠ []) : 0 < mass G vs := by
  unfold mass
  have hne : vs.toFinset.Nonempty := by
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨v, List.mem_toFinset.mpr hv⟩
  exact sum_pos (fun v _ => by unfold vertexFee; omega) hne

-- Sketch: The lifted local mask is a subset of the original parent.
-- Both child lists enumerate its disjoint two sides, hence split
-- the original incidence mass exactly.
theorem children_mass (vs : List (Fin n)) (hn : vs.Nodup) (scratch : Scratch n)
    (s : BlockFlow.Impl.Repair.SplitData (packedSize vs)) :
    let kids := x.children vs hn scratch s
    mass G kids.left + mass G kids.right = mass G vs := by
  obtain ⟨pack, hp⟩ := x.prepare_rep vs hn scratch
  have hs := x.children_sets vs hn scratch s hp
  dsimp only
  unfold mass
  rw [hs.1, hs.2]
  simpa only [inter_eq_right.mpr (pack.liftSet_subset s.set)] using
    sum_inter_add_sum_sdiff vs.toFinset (pack.liftSet s.set) (vertexFee G)

variable {Q : Type} {R : Q → Type} (node : NodeCall R V n m) (fee : Q → ℕ)

/-- The local provider's uniform allowance uses the parent incidence
mass. It holds even for replies on failed randomized paths. -/
def NodeWithin (B : ℕ) : Prop :=
  ∀ (vs : List (Fin n)) (hn : vs.Nodup) (scratch : Scratch n),
    (node (x.prepare vs hn scratch).1.2).Within fee (B * (1 + mass G vs))

-- Sketch: Induct over depth. A nonempty parent has positive mass.
-- Its two child charges use the disjoint sum of their masses. Their
-- extra constant terms fit two additional copies of the positive
-- parent mass, yielding the affine bound even on malformed masks.
theorem runM_within {B : ℕ} (h : NodeWithin x node fee B)
    (fuel : ℕ) (vs : List (Fin n)) (hn : vs.Nodup) (scratch : Scratch n) :
    (runM x node fuel vs hn scratch).Within fee (B * (1 + (3 * fuel + 1) * mass G vs)) := by
  induction fuel generalizing vs scratch with
  | zero => exact Method.within_pure _ _
  | succ fuel ih =>
    unfold runM
    split
    · exact Method.within_pure _ _
    next hne =>
      have hp : 0 < mass G vs := mass_pos vs (by simpa using hne)
      let w := mass G vs
      let J := 3 * fuel + 1
      refine ((h vs hn scratch).bind (m := B * (2 + J * w)) ?_).mono ?_
      · intro reply
        cases reply with
        | none => exact Method.within_pure _ _
        | some s =>
          let kids := x.children vs hn scratch s
          let prepared := x.prepare vs hn scratch
          have hmass := children_mass x vs hn scratch s
          change mass G kids.left + mass G kids.right = w at hmass
          have hleft := ih kids.left kids.left_nodup prepared.2
          change (runM x node fuel kids.left kids.left_nodup prepared.2).Within fee
            (B * (1 + J * mass G kids.left)) at hleft
          refine (hleft.bind (m := B * (1 + J * mass G kids.right)) ?_).mono ?_
          · intro left
            by_cases hs : s.recurRight = true
            · simp only [hs, if_true]
              exact (ih kids.right kids.right_nodup left.2).bind (m := 0)
                (fun _ => Method.within_pure _ _)
            · have hs' : s.recurRight = false := Bool.eq_false_of_not_eq_true hs
              simp only [hs', Bool.false_eq_true, if_false]
              exact (Method.within_pure _ _).bind (m := 0) (fun _ => Method.within_pure _ _)
          · rw [← Nat.mul_add]
            apply Nat.mul_le_mul_left
            rw [← hmass]
            ring_nf
            omega
      · rw [← Nat.mul_add]
        apply Nat.mul_le_mul_left
        change 1 + w + (2 + J * w) ≤ 1 + (3 * (fuel + 1) + 1) * w
        dsimp [J]
        have hw : 1 ≤ w := hp
        ring_nf
        omega

-- Sketch: The root incidence mass is n+2m. The final scatter is
-- structural and makes no additional service requests.
theorem levelM_within {B : ℕ} (h : NodeWithin x node fee B) (depth : ℕ) :
    (levelM x node depth).Within fee (B * (1 + (3 * depth + 1) * (n + 2 * m))) := by
  unfold levelM
  have hrun := runM_within x node fee h depth (List.finRange n)
    (List.nodup_finRange n) (Scratch.empty n)
  simp only [mass, List.toFinset_finRange, vertexFee_sum] at hrun
  exact hrun.bind (m := 0) (fun _ => Method.within_pure _ _)

end BlockFlow.Impl.Level
