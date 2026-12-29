import BlockFlow.Impl.BuildWords.RecordBatch
import Engine.Library.IndexedSortCSR

/-! The two sparse solver lookup tables store original record indices.
The row table groups by block and preserves original order. The column
table groups by price and orders each column by block with stable
ties. The shared rational record array passes through both sorts
without copying its numeric fields. -/

namespace BlockFlow.Impl.BuildWords.RecordStorage
open Engine Engine.Library MachineKit.Control

abbrev CSR := List Nat × List Nat
/-- Block count, column count, actual record count, records. -/
abbrev Input := Nat × Nat × Nat × List RecordBatch.Record
abbrev RowOut := Input × CSR
abbrev Output := Input × CSR × CSR

def record (x : Input) (i : Nat) : RecordBatch.Record := Coordinates.read x.2.2.2 i

def rowKey (x : Input) (i : Nat) : Nat × Nat := ((record x i).1.2.2,0)

def colKey (x : Input) (i : Nat) : Nat × Nat := ((record x i).1.2.1,(record x i).1.2.2)

def rowInput (x : Input) : IndexedSortCSR.Input :=
  (x.1,1,(List.range x.2.2.1).map (rowKey x))

def colInput (x : Input) : IndexedSortCSR.Input :=
  (x.2.1,x.1+1,(List.range x.2.2.1).map (colKey x))

def rowStage (x : Input) : RowOut := (x,IndexedSortCSR.output (rowInput x))

def rowPlan : Algorithm rowStage :=
  ((Algorithm.fillRows (fun x : Input => x.2.2.1) rowKey).thenDo
    ((IndexedSortCSR.plan.first Input).prepare (fun z : Input × List (Nat × Nat) => ((z.1.1,1,z.2),z.1)))).map Prod.swap

def colStage (z : RowOut) : Output := (z.1,z.2,IndexedSortCSR.output (colInput z.1))

def colPlan : Algorithm colStage :=
  ((Algorithm.fillRows (fun z : RowOut => z.1.2.2.1) (fun z i => colKey z.1 i)).thenDo
    ((IndexedSortCSR.plan.first RowOut).prepare (fun z : RowOut × List (Nat × Nat) =>
      ((z.1.1.2.1,z.1.1.1+1,z.2),z.1)))).map (fun z => (z.2.1,z.2.2,z.1))

def output (x : Input) : Output := colStage (rowStage x)
def plan : Algorithm output := rowPlan.thenDo colPlan

def work (x : Input) : Nat := IndexedSortCSR.work (rowInput x)+IndexedSortCSR.work (colInput x)+6*x.2.2.1+12

theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  have h₁ := IndexedSortCSR.plan_cost (rowInput x)
  have h₂ := IndexedSortCSR.plan_cost (colInput x)
  change ((x.2.2.1+1+(2*x.2.2.1+3))+(1+IndexedSortCSR.plan.cost (rowInput x))+1)+
    ((x.2.2.1+1+(2*x.2.2.1+3))+(1+IndexedSortCSR.plan.cost (colInput x))+1) ≤ _
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := plan.correct.bound plan_cost

instance : Growth work := by
  refine ⟨⟨400,4,fun x => ?_⟩⟩
  let T := Formalgo.Lib.IR.inputMetric x+2
  have hT : 2≤T := by unfold T; omega
  have hx := (WordMetric.prod_iff _ _ _).mp (WordMetric.fits_metric x)
  have hq : x.1≤T := ((WordMetric.nat_iff _ _).mp hx.1).trans (by unfold T; omega)
  have hy := (WordMetric.prod_iff _ _ _).mp hx.2
  have hp : x.2.1≤T := ((WordMetric.nat_iff _ _).mp hy.1).trans (by unfold T; omega)
  have hz := (WordMetric.prod_iff _ _ _).mp hy.2
  have hc : x.2.2.1≤T := ((WordMetric.nat_iff _ _).mp hz.1).trans (by unfold T; omega)
  have hlog₁ := (Nat.log2_le_self (x.1*1*(x.2.2.1+1))).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_right 1 hq) (Nat.add_le_add_right hc 1))
  have hlog₂ := (Nat.log2_le_self (x.2.1*(x.1+1)*(x.2.2.1+1))).trans
    (Nat.mul_le_mul (Nat.mul_le_mul hp (Nat.add_le_add_right hq 1)) (Nat.add_le_add_right hc 1))
  unfold work IndexedSortCSR.work FlatRuns.work Compression.work Radix.work Radix.bits FlatRuns.len
    IndexedSortCSR.rankInput IndexedSortCSR.bound IndexedSortCSR.base IndexedSortCSR.keys IndexedSortCSR.len
    rowInput colInput
  simp only [List.length_map,List.length_range]
  calc
    _ ≤ ((T*1*(T+1)+1)*(5*T+18)+3*T+11+(4*T+8)+5*T+12+13*T+2*T+30)+
      (((T*(T+1)*(T+1)+1)*(5*T+18)+3*T+11+(4*T+8)+5*T+12+13*T+2*T+30))+
      6*T+12 := by gcongr
    _ ≤ _ := by
      have hp₁ : T≤T^4 := by simpa using Nat.pow_le_pow_right (show 1≤T by omega) (by decide : 1≤4)
      have hp₂ : T^2≤T^4 := Nat.pow_le_pow_right (by omega) (by decide)
      have hp₃ : T^3≤T^4 := Nat.pow_le_pow_right (by omega) (by decide)
      have hp₀ : 1≤T^4 := Nat.pow_pos (by omega)
      change _≤400*T^4
      nlinarith

noncomputable def rowTree : InvariantProgram rowPlan.kernel :=
  .thenDo (.thenDo (.infer _) (.thenDo (.infer _) (IndexedSortCSR.cachedTree.first Input))) (.infer _)
noncomputable def colTree : InvariantProgram colPlan.kernel :=
  .thenDo (.thenDo (.infer _) (.thenDo (.infer _) (IndexedSortCSR.cachedTree.first RowOut))) (.infer _)
noncomputable def tree : InvariantProgram plan.kernel := .thenDo rowTree colTree

set_option maxHeartbeats 10000000 in
-- Only two metadata fills are new; both sorts use the checked cached region.
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.BuildWords.RecordStorage
