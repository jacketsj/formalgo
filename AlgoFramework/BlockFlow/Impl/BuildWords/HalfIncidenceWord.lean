import BlockFlow.Impl.BuildWords.HalfIncidence
import Engine.WordMetricRows
import MachineKit.QuoteInvariantProgram

/-! Checked oriented incidence preparation. Each actual incidence
occurrence and each midpoint has two candidate slots, each of which
is generated, selected and stored at most a constant number of times. -/

namespace BlockFlow.Impl.BuildWords.HalfIncidence
open Engine Engine.Library Engine.Library.FlatRuns MachineKit.Control Formalgo.Lib.IR

-- The plan cost proof unfolds several retained stage compositions.
set_option maxHeartbeats 2000000

def volume (x : Input) : Nat := Expand.volume (expandInput x)

theorem expanded_length (x : Input) : (expanded x).2.2.2.length = volume x := by
  unfold expanded volume
  rw [Expand.output_eq,Expand.expansion_length]
  rfl

theorem expandPlan_cost (x : Input) :
    expandPlan.cost x ≤ 3*volume x+14*x.2.2.2.1.length+17 := by
  have h := Expand.plan_cost (expandInput x)
  have hl : Expand.len (expandInput x) = x.2.2.2.1.length := by simp [Expand.len,expandInput,rowQueries]
  unfold Expand.work at h
  rw [hl] at h
  change x.2.2.2.1.length+1+(2*x.2.2.2.1.length+3)+(1+Expand.plan.cost (expandInput x))+1 ≤ _
  unfold volume
  omega

theorem remaining_cost (z : Expanded) :
    ((packPlan.thenDo filterPlan).thenDo FlatRuns.CSR.plan).cost z ≤
      19*slotCount z+2*(z.1+z.2.1)+40 := by
  have hk : (keys z).length = slotCount z := by simp [keys]
  have hfilter := FlagFilter.plan_cost (keys z,flags z)
  have hlen := FlagFilter.output_length_le (keys z,flags z)
  have hcsr := FlatRuns.CSR.plan_cost_le (cellBase z.1 z.2.1,z.1+z.2.1,FlagFilter.output (keys z,flags z))
  change FlatRuns.CSR.plan.cost (cellBase z.1 z.2.1,z.1+z.2.1,FlagFilter.output (keys z,flags z)) ≤
    7*(FlagFilter.output (keys z,flags z)).length+2*(z.1+z.2.1)+18 at hcsr
  change (slotCount z+1+(2*slotCount z+3))+(slotCount z+1+(2*slotCount z+3))+1+
    (1+FlagFilter.plan.cost (keys z,flags z)+1)+
    FlatRuns.CSR.plan.cost (cellBase z.1 z.2.1,z.1+z.2.1,FlagFilter.output (keys z,flags z)) ≤ _
  change FlagFilter.plan.cost (keys z,flags z) ≤ 6*(keys z).length+11 at hfilter
  rw [hk] at hfilter
  change (FlagFilter.output (keys z,flags z)).length ≤ (keys z).length at hlen
  rw [hk] at hlen
  omega

def work (x : Input) : Nat := 42*(volume x+x.2.1)+16*x.2.2.2.1.length+2*(x.1+x.2.1)+60

theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  have h₁ := expandPlan_cost x
  have h₂ := remaining_cost (expanded x)
  have hs : slotCount (expanded x) = 2*(volume x+x.2.1) := by
    unfold slotCount
    rw [expanded_length]
    rfl
  rw [hs] at h₂
  change expandPlan.cost x+packPlan.cost (expanded x)+filterPlan.cost (packed (expanded x))+
    FlatRuns.CSR.plan.cost (filterStage (packed (expanded x))) ≤ _
  change packPlan.cost (expanded x)+filterPlan.cost (packed (expanded x))+
    FlatRuns.CSR.plan.cost (filterStage (packed (expanded x))) ≤ _ at h₂
  unfold work
  have he : (expanded x).1=x.1 := rfl
  have hm : (expanded x).2.1=x.2.1 := rfl
  rw [he,hm] at h₂
  omega

theorem solves_work : plan.kernel.Solves (fun x y => y=output x) work := plan.correct.bound plan_cost

instance : Growth work := by
  refine ⟨⟨130,2,fun x => ?_⟩⟩
  let T := inputMetric x+2
  have hT : 2 ≤ T := by unfold T; omega
  have hx := (WordMetric.prod_iff _ _ _).mp (WordMetric.fits_metric x)
  have hn : x.1 ≤ T := ((WordMetric.nat_iff _ _).mp hx.1).trans (by unfold T; omega)
  have hy := (WordMetric.prod_iff _ _ _).mp hx.2
  have hm : x.2.1 ≤ T := ((WordMetric.nat_iff _ _).mp hy.1).trans (by unfold T; omega)
  have hz := (WordMetric.prod_iff _ _ _).mp hy.2
  have hc := (WordMetric.prod_iff _ _ _).mp hz.2
  have hr : x.2.2.2.1.length ≤ T := ((WordMetric.list_iff _ _).mp hc.1).1.trans (by unfold T; omega)
  have hp : x.2.2.2.2.length ≤ T := ((WordMetric.list_iff _ _).mp hc.2).1.trans (by unfold T; omega)
  have h := Expand.volume_le (expandInput x)
  have hl : Expand.len (expandInput x) = x.2.2.2.1.length := by simp [Expand.len,expandInput,rowQueries]
  rw [hl] at h
  have hv : volume x ≤ T*T :=
    (show volume x ≤ x.2.2.2.1.length*x.2.2.2.2.length from h).trans (Nat.mul_le_mul hr hp)
  unfold work
  calc
    _ ≤ 42*(T*T+T)+16*T+2*(T+T)+60 := by gcongr
    _ ≤ _ := by
      have hpow : T ≤ T^2 := by simpa using Nat.pow_le_pow_right (show 1≤T by omega) (by decide : 1≤2)
      have h1 : 1 ≤ T^2 := Nat.pow_pos (by omega)
      change _ ≤ 130*T^2
      nlinarith

noncomputable def tree : InvariantProgram plan.kernel := .infer _

set_option maxHeartbeats 5000000 in
-- Compile the indexed expansion and stable flag compaction together.
set_option maxRecDepth 8192 in
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

build_word compiled from (Mobile.certificate code solves_work)

end BlockFlow.Impl.BuildWords.HalfIncidence
