import BlockFlow.Impl.CMGSelector.EnergyWordExact
import Engine.RationalRegisterSum

/-! Compute both centered energies and reduce them through
one retained guarded word region. Independent contributions
are summed in the original active vertex order. -/

namespace BlockFlow.Impl.CMGSelector.EnergyWords

open Engine Engine.RationalWords MachineKit.Control

def sums (x : Input) := RegisterSum.summed (build x)
def sumPlan : Algorithm sums := plan.thenDo RegisterSum.plan

def sumWork (x : Input) : Nat := work x+x.2.2.1*(2*Guard.work (x.1,0,zero,zero)+9)+16

-- Sketch: The energy circuit has a fixed local length;
-- both reductions visit the resulting active rows once.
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
-- Both accumulator scans retain the original active geometry.
noncomputable def sumCode := compile_invariant_region(sumTree)

build_word sumCompiled from (Mobile.certificate sumCode sumSolves)

-- Sketch: Each circuit row has the exact weighted-square and
-- negative-square contributions. The verified prefix cap
-- makes both guarded ordered reductions transparent.
theorem sums_exact (C : Nat) (d p : Fin n → ℚ) (μ : ℚ) (active : List (Fin n))
    (hd : ∀ v ∈ active, Guard.within C (encode (d v)))
    (hp : ∀ v ∈ active, Guard.within C (encode (p v)))
    (hμ : Guard.within C (encode μ))
    (hq : ∀ v ∈ active, Guard.within C (encode (p v-μ)))
    (hs : ∀ v ∈ active, Guard.within C (encode ((p v-μ)^2)))
    (he : ∀ v ∈ active, Guard.within C (encode (d v*(p v-μ)^2)))
    (hprefix : ∀ i ≤ active.length,
      Guard.within C (encode (((active.take i).map (fun v => d v*(p v-μ)^2)).sum)) ∧
      Guard.within C (encode (((active.take i).map (fun v => if p v-μ < 0 then d v*(p v-μ)^2 else 0)).sum))) :
    (sums (source C d p μ active)).2 =
      (1,encode ((active.map (fun v => d v*(p v-μ)^2)).sum),
        encode ((active.map (fun v => if p v-μ < 0 then d v*(p v-μ)^2 else 0)).sum)) := by
  unfold sums RegisterSum.summed RegisterSum.finish RegisterSum.prepare
  change (PairSum.output (C,active.length,(build (source C d p μ active)).2.2)).2 = _
  rw [rows_exact C d p μ active hd hp hμ hq hs he]
  have hlen : (values d p μ active).length = active.length := by simp [values]
  rw [← hlen]
  have hr := PairSum.output_exact C (values d p μ active)
    (by
      intro r hr
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
      refine ⟨he v hv,?_⟩
      split
      · exact he v hv
      · exact Guard.zero_within C)
    (by intro i hi; rw [hlen] at hi; simpa [values,List.map_take,List.map_map,Function.comp_def] using hprefix i hi)
  simpa [values,List.map_map,Function.comp_def] using hr

end BlockFlow.Impl.CMGSelector.EnergyWords
