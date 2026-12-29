import Engine.RationalSegmentSumsWord
import Engine.RationalSegmentData

/-! Physical adapter for a rational segmented reduction whose source
is already stored in cumulative-offset form. Generate the pair of
offset and length for each row by indexed reads. Transfer the shared
value and index arrays through the checked reduction and retain the
original CSR table. -/

namespace Engine.RationalWords.SegmentCSR
open Engine MachineKit.Control

abbrev Input := Nat × List Words × (List Nat × List Nat)
abbrev Output := Input × List IndexFold.Acc
abbrev Prepared := SegmentSums.Env × List Nat

def count (x : Input) : Nat := x.2.2.1.length

def header (x : Input) (i : Nat) : SegmentSums.Header :=
  (Segments.start x.2.2 i,Segments.size x.2.2 i)

def prepare (x : Input) : Prepared :=
  ((x.1,(x.2.1,x.2.2.2),count x,(List.range (count x)).map (header x)),x.2.2.1)

def preparePlan : Algorithm prepare :=
  (Algorithm.fillRows count header).map (fun z =>
    ((z.1.1,(z.1.2.1,z.1.2.2.2),count z.1,z.2),z.1.2.2.1))

def output (x : Input) : Output := (x,(SegmentSums.build (prepare x).1).2)

def finish (z : SegmentSums.Input × List Nat) : Output :=
  ((z.1.1.1,z.1.1.2.1.1,(z.2,z.1.1.2.1.2)),z.1.2)

/-- No arithmetic or row flattening is embedded in the preparation.
The row headers are allocated and written once. -/
def plan : Algorithm output :=
  (preparePlan.thenDo (SegmentSums.plan.first (List Nat))).map finish |>.congr
    (by intro x; simp [finish,SegmentSums.build,RowBatch.build,RowBatch.output,prepare,output,RowBatch.allocated])

def work (x : Input) : Nat := 3*count x+6+SegmentSums.work (prepare x).1

theorem plan_cost (x : Input) : plan.cost x = work x := by
  change (count x+1+(2*count x+3)+1)+SegmentSums.work (prepare x).1+1=_
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y = output x) work := by
  apply plan.correct.bound
  intro x
  rw [plan_cost]

/-- The size selector uses a polynomial envelope while the charged
execution retains the actual clamped traversal sum. -/
instance : Growth work := by
  refine ⟨⟨300,3,fun x => ?_⟩⟩
  let T := Formalgo.Lib.IR.inputMetric x+2
  have hT : 2 ≤ T := by unfold T; omega
  have hx := (WordMetric.prod_iff _ _ _).mp (WordMetric.fits_metric x)
  have hcap := (WordMetric.nat_iff _ _).mp hx.1
  have hy := (WordMetric.prod_iff _ _ _).mp hx.2
  have hz := (WordMetric.prod_iff _ _ _).mp hy.2
  have hc : count x ≤ T := ((WordMetric.list_iff _ _).mp hz.1).1.trans (by unfold T; omega)
  have hp : x.2.2.2.length ≤ T := ((WordMetric.list_iff _ _).mp hz.2).1.trans (by unfold T; omega)
  have hv := RowBatch.volume_le SegmentSums.size SegmentSums.view
    (RowBatch.allocated (prepare x).1) x.2.2.2.length (fun i =>
      (min_le_right _ _).trans (Nat.sub_le _ _))
  have hv' : RowBatch.volume SegmentSums.size SegmentSums.view (RowBatch.allocated (prepare x).1)
      ≤ T*T := (show _ ≤ count x*x.2.2.2.length from hv).trans (Nat.mul_le_mul hc hp)
  have hmax : Guard.cap x.1 ≤ T := by unfold Guard.cap T; omega
  have hlog := (Nat.log2_le_self (Guard.cap x.1)).trans hmax
  have hfee : Guard.work (x.1,0,zero,zero)+8 ≤ 100*T := by
    change 24*((Guard.cap x.1).log2+1)+71+8 ≤ _
    omega
  unfold work SegmentSums.work RowBatch.buildWork
  rw [RowBatch.work_eq]
  change 3*count x+6+(count x+1+
    (RowBatch.volume SegmentSums.size SegmentSums.view (RowBatch.allocated (prepare x).1)*
      (Guard.work (x.1,0,zero,zero)+4)+count x*(Guard.work (x.1,0,zero,zero)+8)+3)) ≤ _
  have hfee' : Guard.work (x.1,0,zero,zero)+4 ≤ 100*T := by omega
  calc
    _ ≤ 3*T+6+(T+1+(T*T*(100*T)+T*(100*T)+3)) := by gcongr
    _ ≤ _ := by
      have hpow : T^2 ≤ T^3 := Nat.pow_le_pow_right (by omega) (by decide)
      have hpow1 : T ≤ T^3 := by simpa using Nat.pow_le_pow_right (show 1 ≤ T by omega) (by decide : 1≤3)
      have hpow0 : 1 ≤ T^3 := Nat.pow_pos (by omega)
      change _ ≤ 300*T^3
      nlinarith

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.infer _) (SegmentSums.cachedTree.first (List Nat))) (.infer _)

set_option maxHeartbeats 8000000 in
-- The inner rational reduction uses the previously compiled cached region.
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

build_word compiled from (Mobile.certificate code solves)

variable {n m : Nat} (r : Fin n → List (Fin m)) (f : Fin m → ℚ) (C : Nat)

def pack : Input := (C,SegmentSums.values f,SegmentSums.data r)

theorem prepare_pack : (prepare (pack r f C)).1 = SegmentSums.pack r f C := by
  have hn : count (pack r f C) = n := by simp [count,pack,SegmentSums.data,SegmentSums.keys]
  unfold prepare SegmentSums.pack pack
  rw [show count (C,SegmentSums.values f,SegmentSums.data r) = n from hn]
  change (C,(SegmentSums.values f,(SegmentSums.data r).2),n,_) = _
  congr 3
  apply List.ext_getElem
  · simp
  · intro i hi hj
    let j : Fin n := ⟨i,by simpa using hj⟩
    have hs : Segments.size (SegmentSums.data r) i = (r j).length := by
      rw [SegmentSums.data,Segments.size_encode (by simp only [SegmentSums.keys,List.length_ofFn]; exact j.isLt : i < (SegmentSums.keys r).length)]
      rw [SegmentSums.keys_get r j,List.length_map]
    simp [header,SegmentSums.entry,j,hs]

end Engine.RationalWords.SegmentCSR
