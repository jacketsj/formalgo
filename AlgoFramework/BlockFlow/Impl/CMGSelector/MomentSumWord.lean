import BlockFlow.Impl.CMGSelector.MomentWordExact
import Engine.RationalRegisterSum

/-! The first-moment word pass computes its contribution
rows and exact ordered sums inside one retained region.
The original weight and projection tables survive for the
subsequent mean and energy phase. -/

namespace BlockFlow.Impl.CMGSelector.MomentWords

open Engine Engine.RationalWords MachineKit.Control

def sums (x : Input) := RegisterSum.summed (build x)
def sumPlan : Algorithm sums := plan.thenDo RegisterSum.plan

def sumWork (x : Input) : Nat := work x+x.2.2.1*(2*Guard.work (x.1,0,zero,zero)+9)+16

-- Sketch: One contribution circuit per active header and two
-- ordered additions per contribution, plus the flag pass.
theorem sumSolves : sumPlan.kernel.Solves (fun x y => y = sums x) sumWork := by
  intro x
  have h := solves x
  have hn : (build x).2.2.length = x.2.2.1 := by
    unfold build
    rw [RegisterBatch.build_rows]
    simp
  have hs := RegisterSum.solves (build x)
  change RegisterSum.plan.kernel.Meets (build x) _ (PairSum.work (RegisterSum.prepare (build x)).1+2) at hs
  have hb : PairSum.work (RegisterSum.prepare (build x)).1+2 ≤
      x.2.2.1*(2*Guard.work (x.1,0,zero,zero)+9)+16 := by
    change x.2.2.1*(2*Guard.work (x.1,0,zero,zero)+8)+(build x).2.2.length+14+2 ≤ _
    rw [hn]
    ring_nf
    omega
  exact h.thenDo (by rintro _ rfl; exact hs.weaken (fun _ hy => hy) hb)

instance : Growth sumWork := by unfold sumWork Guard.work Guard.cap; dsimp only; infer_instance
attribute [charge_atom] sumWork

noncomputable def sumTree : InvariantProgram sumPlan.kernel :=
  .thenDo (.cached code tree) RegisterSum.tree

set_option maxHeartbeats 16000000 in
set_option synthInstance.maxHeartbeats 2000000 in
-- The temporary contribution array is retired after its reduction.
noncomputable def sumCode := compile_invariant_region(sumTree)

build_word sumCompiled from (Mobile.certificate sumCode sumSolves)

-- Sketch: Apply the exact per-vertex circuit theorem then
-- the exact guarded pair reduction on the same active order.
theorem sums_exact (C : Nat) (d p : Fin n → ℚ) (active : List (Fin n))
    (hd : ∀ v ∈ active, Guard.within C (encode (d v)))
    (hp : ∀ v ∈ active, Guard.within C (encode (p v)))
    (hm : ∀ v ∈ active, Guard.within C (encode (d v*p v)))
    (hs : ∀ i ≤ active.length, Guard.within C (encode (((active.take i).map d).sum)) ∧
      Guard.within C (encode (((active.take i).map (fun v => d v*p v)).sum))) :
    (sums (source C d p active)).2 =
      (1,encode (active.map d).sum,encode (active.map (fun v => d v*p v)).sum) := by
  unfold sums RegisterSum.summed RegisterSum.finish RegisterSum.prepare
  change (PairSum.output (C,active.length,(build (source C d p active)).2.2)).2 = _
  rw [rows_exact C d p active hd hp hm]
  have hlen : (values d p active).length = active.length := by simp [values]
  rw [← hlen]
  have hr := PairSum.output_exact C (values d p active)
    (by intro r hr; obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr; exact ⟨hd v hv,hm v hv⟩)
    (by intro i hi; rw [hlen] at hi; simpa [values,List.map_take,List.map_map,Function.comp_def] using hs i hi)
  simpa [values,List.map_map,Function.comp_def] using hr

end BlockFlow.Impl.CMGSelector.MomentWords
