import Engine.RationalGridFloorWord
import Engine.RationalGuardWord

/-! Guard the signed grid-floor operation on a retained public cap.
The grid is an independent natural field. Oversized inputs or
results turn into a bounded zero and a failed flag.
-/

namespace Engine.RationalWords.FloorGuard

abbrev Input := Nat × GridFloorInput
abbrev Output := Nat × Words

def prepared (x : Input) : GridFloorInput := (x.2.1,Guard.sanitize x.1 x.2.2)

def observe (x : Input) (y : Words) : Output :=
  if Guard.within x.1 x.2.2 ∧ Guard.within x.1 y then (1,y) else (0,zero)

def run (x : Input) : Output := observe x (gridFloor (prepared x))

def plan : Algorithm run :=
  ((gridFloorPlan.first Input).prepare (fun x => (prepared x,x))).map
    (fun z => observe z.2 z.1)

-- Sketch: The guard precisely preserves an already fitting
-- operand and its fitting exact floor result.
theorem run_exact {x : Input} (ha : Guard.within x.1 x.2.2)
    (hy : Guard.within x.1 (gridFloor x.2)) : run x = (1,gridFloor x.2) := by
  have h : prepared x = x.2 := by simp [prepared,Guard.sanitize_eq ha]
  simp [run,h,observe,ha,hy]

theorem run_within (x : Input) : Guard.within x.1 (run x).2 := by
  unfold run observe
  split
  · exact ‹_ ∧ _›.2
  · exact Guard.zero_within _

def work (x : Input) : Nat :=
  16*(x.2.1.log2+(Guard.cap x.1).log2+4)+38

-- Sketch: Sanitizing the input bounds its numerator and
-- denominator by the public cap. The floor's division and
-- reduction then use only logarithmic work.
theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  have h := Guard.sanitize_within x.1 x.2.2
  have hp := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Guard.cap x.1)
  rw [← Nat.log2_eq_log_two] at hp
  have hb := bits_le (show SignedRatio.Fits (prepared x).2 ((Guard.cap x.1).log2+1) from
    ⟨(h.1.trans_lt hp).le,(h.2.trans_lt hp).le⟩)
  have hcost := gridFloorPlan_cost (prepared x)
  change 1+gridFloorPlan.cost (prepared x)+1 ≤ _
  unfold gridFloorWork at hcost
  change gridFloorPlan.cost (prepared x) ≤ 16*(x.2.1.log2+bits (prepared x).2+2)+36 at hcost
  unfold work
  omega

open MachineKit.Control

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.infer _) (cachedGridFloorTree.first Input)) (.infer _)

noncomputable def code := compile_invariant_region(tree)

noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

end Engine.RationalWords.FloorGuard
