import Engine.Library.RationalForestRoute
import MachineKit.RowChanges
import MachineKit.Retain

/-! Retained-state width invariant of the physical rational route.
The guard's result and the original stored child word are the only
numeric writes. Both mutable arrays keep their original lengths;
no arithmetic width growth accumulates across postorder entries. -/
namespace Engine.Library.RationalForestRoute
open Engine Engine.RationalWords MachineKit.Control

private def live (M i : Nat) (z : State) : Prop :=
  SizeOK M z.1.1 ∧ SizeOK (2*M) z.1.2 ∧ z.2 < M+i

private theorem live_start {M : Nat} {z : State} (h : SizeOK M z) : live M 0 z := by
  obtain ⟨hs,hi⟩ := SizeOK.pair_iff.mp h
  obtain ⟨hp,ha⟩ := SizeOK.pair_iff.mp hs
  exact ⟨hp,ha.widen (by omega),by simpa using SizeOK.nat_iff.mp hi⟩

private theorem guarded_size {M c : Nat} {x : Words}
    (hm : 0 < M) (hc : c < M) (h : Guard.within c x) : SizeOK (2*M) x := by
  have hcap : Guard.cap c ≤ M := max_le (by omega) hc.le
  have hn := h.1.trans hcap
  have hd := h.2.trans hcap
  have h₁ : x.1.1 < 2*M := ((FixedGrid.part_le_magnitude x.1).1.trans hn).trans_lt (by omega)
  have h₂ : x.1.2 < 2*M := ((FixedGrid.part_le_magnitude x.1).2.trans hn).trans_lt (by omega)
  exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr
    ⟨SizeOK.nat_iff.mpr h₁,SizeOK.nat_iff.mpr h₂⟩,SizeOK.nat_iff.mpr (hd.trans_lt (by omega))⟩

private theorem live_next {M i : Nat} {z : State} (h : live M i z) :
    live M (i+1) (frameNext z) := by
  have hc := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp h.1).2
  have hm : 0 < M := by omega
  have hi : z.2+1 < M+(i+1) := by have := h.2.2; omega
  refine ⟨h.1,?_,hi⟩
  change SizeOK (2*M) (step z.1.1 z.1.2 z.2)
  change SizeOK (2*M) (if parentCode z=0 then z.1.2 else accept z (Guard.run (request z)))
  split
  · exact h.2.1
  · obtain ⟨hf,hs⟩ := SizeOK.pair_iff.mp h.2.1
    obtain ⟨hr,hout⟩ := SizeOK.pair_iff.mp hs
    have hz : SizeOK (2*M) zero := by
      simp only [zero,SizeOK.pair_iff,SizeOK.nat_iff]
      omega
    have hd : SizeOK (2*M) (default : Words) := by
      change SizeOK (2*M) (((0,0),0) : Words)
      simp only [SizeOK.pair_iff,SizeOK.nat_iff]
      omega
    have hq : SizeOK (2*M) (childValue z) := SizeOK.rowGet hr hd
    have hn : SizeOK (2*M) (negateWord (childValue z)) := by
      obtain ⟨hn,hden⟩ := SizeOK.pair_iff.mp hq
      obtain ⟨ha,hb⟩ := SizeOK.pair_iff.mp hn
      exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨hb,ha⟩,hden⟩
    have hnew : SizeOK (2*M) (Guard.run (request z)).2.1 :=
      guarded_size hm hc (Guard.run_within _)
    have hsign : SizeOK (2*M) (if arc z%2=0 then negateWord (childValue z) else childValue z) := by
      split
      · exact hn
      · exact hq
    change SizeOK (2*M) (accept z (Guard.run (request z)))
    unfold accept
    exact SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr
      ((min_le_left _ _).trans_lt (SizeOK.nat_iff.mp hf)),SizeOK.pair_iff.mpr
        ⟨SizeOK.rowSet (SizeOK.rowSet hr hnew) hz,SizeOK.rowSet hout hsign⟩⟩

def bound : IterationBound body where
  cap := Envelope.plus.thenDo (Envelope.linear 1)
  inv := live
  start := live_start
  step := by
    intro M i x y k hi hr
    obtain ⟨rfl,rfl⟩ := hr
    exact live_next hi
  fits := by
    intro M i z _ h
    change SizeOK (M+M+1*i) z
    exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr
      ⟨h.1.widen (by omega),h.2.1.widen (by omega)⟩,
      SizeOK.nat_iff.mpr (by have hi := h.2.2; omega)⟩

noncomputable def activeTree : InvariantProgram activePlan.kernel :=
  .thenDo (.thenDo (.infer _) (InvariantProgram.retain Guard.code Guard.tree State)) (.infer _)
noncomputable def nextTree : InvariantProgram nextPlan.kernel := .branch _ (.infer _) activeTree
noncomputable def controllerTree : InvariantProgram controller :=
  .thenDo (.thenDo (.infer _) (.loop _ bound (.expand expansion nextTree))) (.infer _)
noncomputable def tree : InvariantProgram plan.kernel := .thenDo (.infer _) controllerTree

set_option maxHeartbeats 4000000 in
-- Compile the bounded mutable route and reuse the guarded addition region.
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

build_word compiled from (Mobile.certificate code solves)

end Engine.Library.RationalForestRoute
