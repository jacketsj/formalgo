import BlockFlow.Impl.BuildWords.HalfIncidenceWord
import BlockFlow.Impl.BuildWords.CutCrossingRep
import Engine.Library.SparseCrossingsWord

/-! Complete physical oriented crossing construction from the original
incidence CSR and stored member rows. The reusable membership join
keeps the original event multiplicity and order. -/

namespace BlockFlow.Impl.BuildWords.CutCrossingWord
open Engine Engine.Library MachineKit.Control Formalgo.Lib.IR

abbrev Input := HalfIncidence.Input × SparseCrossings.CSR

def prepare (x : Input) : SparseCrossings.Input :=
  (HalfIncidence.nodes x.1.1 x.1.2.1,HalfIncidence.tags x.1.2.1,x.2,HalfIncidence.output x.1)

def sourcePrepare (x : Input) : HalfIncidence.Input × (Nat × Nat × SparseCrossings.CSR) :=
  (x.1,x.1.1,x.1.2.1,x.2)

def sourcePlan : Algorithm prepare :=
  ((HalfIncidence.plan.first (Nat × Nat × SparseCrossings.CSR)).prepare sourcePrepare).map
    (fun z => (HalfIncidence.nodes z.2.1 z.2.2.1,HalfIncidence.tags z.2.2.1,z.2.2.2,z.1))

def output (x : Input) : SparseCrossings.Output := SparseCrossings.output (prepare x)
def plan : Algorithm output := sourcePlan.thenDo SparseCrossings.plan

def work (x : Input) : Nat := HalfIncidence.work x.1+2+SparseCrossings.work (prepare x)

theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  have h := HalfIncidence.plan_cost x.1
  have hs := SparseCrossings.plan_cost (prepare x)
  change 1+HalfIncidence.plan.cost x.1+1+SparseCrossings.plan.cost (prepare x) ≤ _
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := plan.correct.bound plan_cost

private theorem halfPayload (x : HalfIncidence.Input) :
    (HalfIncidence.output x).2.length ≤ 2*(HalfIncidence.volume x+x.2.1) := by
  change ((FlagFilter.output (HalfIncidence.keys (HalfIncidence.expanded x),
    HalfIncidence.flags (HalfIncidence.expanded x))).map (fun k => k%HalfIncidence.cellBase x.1 x.2.1)).length ≤ _
  rw [List.length_map]
  have h := FlagFilter.output_length_le (HalfIncidence.keys (HalfIncidence.expanded x),
    HalfIncidence.flags (HalfIncidence.expanded x))
  simpa [HalfIncidence.keys,HalfIncidence.slotCount,HalfIncidence.expanded_length,show (HalfIncidence.expanded x).2.1=x.2.1 from rfl] using h

private theorem halfVolume (x : HalfIncidence.Input) :
    HalfIncidence.volume x ≤ x.2.2.2.1.length*x.2.2.2.2.length := by
  have h := FlatRuns.Expand.volume_le (HalfIncidence.expandInput x)
  have hl : FlatRuns.Expand.len (HalfIncidence.expandInput x) = x.2.2.2.1.length := by
    simp [FlatRuns.Expand.len,HalfIncidence.expandInput,HalfIncidence.rowQueries]
  rw [hl] at h
  exact h

def crossWork (x : Input) : Nat := SparseCrossings.work (prepare x)

instance : Growth crossWork := by
  refine ⟨⟨1000,6,fun x => ?_⟩⟩
  let T := inputMetric x+2
  have hT : 2 ≤ T := by unfold T; omega
  have hx := (WordMetric.prod_iff _ _ _).mp (WordMetric.fits_metric x)
  have hm := (WordMetric.prod_iff _ _ _).mp hx.2
  have hr : x.2.1.length ≤ T := ((WordMetric.list_iff _ _).mp hm.1).1.trans (by unfold T; omega)
  have hp : x.2.2.length ≤ T := ((WordMetric.list_iff _ _).mp hm.2).1.trans (by unfold T; omega)
  have h₁ := (WordMetric.prod_iff _ _ _).mp hx.1
  have hn : x.1.1 ≤ T := ((WordMetric.nat_iff _ _).mp h₁.1).trans (by unfold T; omega)
  have h₂ := (WordMetric.prod_iff _ _ _).mp h₁.2
  have he : x.1.2.1 ≤ T := ((WordMetric.nat_iff _ _).mp h₂.1).trans (by unfold T; omega)
  have h₃ := (WordMetric.prod_iff _ _ _).mp h₂.2
  have hi := (WordMetric.prod_iff _ _ _).mp h₃.2
  have hir : x.1.2.2.2.1.length ≤ T := ((WordMetric.list_iff _ _).mp hi.1).1.trans (by unfold T; omega)
  have hip : x.1.2.2.2.2.length ≤ T := ((WordMetric.list_iff _ _).mp hi.2).1.trans (by unfold T; omega)
  let y := prepare x
  have hmV : SparseCrossings.memberVolume y ≤ T*T :=
    (SparseCrossings.memberVolume_le y).trans (Nat.mul_le_mul hr hp)
  have hhalf : HalfIncidence.volume x.1 ≤ T*T :=
    (halfVolume x.1).trans (Nat.mul_le_mul hir hip)
  have hinc : (SparseCrossings.incidents y).2.length ≤ 2*(T*T+T) :=
    (halfPayload x.1).trans (Nat.mul_le_mul_left 2 (Nat.add_le_add hhalf he))
  have hcV := (SparseCrossings.candidateVolume_le y).trans (Nat.mul_le_mul hmV hinc)
  have hr' : SparseCrossings.rowCount y ≤ T := hr
  have hb : SparseCrossings.nodeBase y ≤ 2*T+1 := by
    change x.1.1+x.1.2.1+1 ≤ _
    omega
  have hlog := (Nat.log2_le_self (SparseCrossings.rowCount y*SparseCrossings.nodeBase y)).trans
    (Nat.mul_le_mul hr' hb)
  unfold crossWork SparseCrossings.work
  calc
    _ ≤ (T*(2*T+1)+1)*(5*(T*T+T*T*(2*(T*T+T)))+18)+
      40*(T*T+T*T*(2*(T*T+T)))+20*T+120 := by gcongr
    _ ≤ _ := by
      have hp₀ : 1≤T^6 := Nat.pow_pos (by omega)
      have hp₁ : T≤T^6 := by simpa using Nat.pow_le_pow_right (show 1≤T by omega) (by decide : 1≤6)
      have hp₂ : T^2≤T^6 := Nat.pow_le_pow_right (by omega) (by decide)
      have hp₃ : T^3≤T^6 := Nat.pow_le_pow_right (by omega) (by decide)
      have hp₄ : T^4≤T^6 := Nat.pow_le_pow_right (by omega) (by decide)
      have hp₅ : T^5≤T^6 := Nat.pow_le_pow_right (by omega) (by decide)
      change _ ≤ 1000*T^6
      nlinarith

instance : Growth work := by
  change Growth (fun x : Input => HalfIncidence.work x.1+2+crossWork x)
  letI : Growth (fun x : Input => HalfIncidence.work x.1) := Growth.fst HalfIncidence.work
  infer_instance

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.thenDo (.infer _) (HalfIncidence.cachedTree.first (Nat × Nat × SparseCrossings.CSR)))
    (.infer _)) SparseCrossings.cachedTree

set_option maxHeartbeats 8000000 in
-- Compose the two previously checked sparse crossing regions.
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

build_word compiled from (Mobile.certificate code solves)

variable {n m J L K : Nat} (x : IpmIn ℚ n m J L K)

def pack : Input := (HalfIncidence.pack x,Engine.Segments.encode (CutCrossingRep.memberRows x))

theorem output_pack :
    output (pack x)=(Engine.Segments.encode (CutCrossingRep.memberRows x),
      Engine.Segments.encode (CutCrossingRep.crossingTags x)) :=
  CutCrossingRep.output_exact x

end BlockFlow.Impl.BuildWords.CutCrossingWord
