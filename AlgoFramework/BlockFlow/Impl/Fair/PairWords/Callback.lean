import BlockFlow.Impl.Fair.PairWords.Schedule
import BlockFlow.Impl.Fair.PairWords.RetainedCost
import BlockFlow.Impl.Fair.TraceProvider

/-! # Replay the hierarchy's compact auxiliary fair call

The two terminal indices are determined by the local node size.
Materializing the returned source vector preserves every edge value.
The machine also returns the common denominator used by matching.
-/

namespace BlockFlow.Impl.Fair.PairWords.Callback
open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Gen.BinaryRounding BlockFlow.Impl.CMGGame

variable {k j L B a E w r W : ℕ}
  (x : Euler.Input (k+3) (j+(k+(k+k))))
  (rows : RowData (k+3) (j+(k+(k+k))) L)
  (c : Fin (j+(k+(k+k))) → ℚ) (ε q : ℚ)

def request (E : ℕ) : Schedule.Request (k+3) (j+(k+(k+k))) L :=
  ⟨x,rows,c,Fin.natAdd k 1,Fin.natAdd k 2,ε,q,E⟩

def decode (y : Option (FairData ℚ k j)) (s : PairWords.Output) : Prop :=
  match y with
  | none => s.1 = 0
  | some z => s = (1,SweepWords.marks z.cut,List.ofFn (encode ∘ z.f))


-- Sketch: Convert a pair to the represented vector without
-- reducing the computation that produced either result.
theorem materialize
    {m : Method (OpRet ℚ) (Option (Vector Bool (k+3) × (Fin (j+(k+(k+k))) → ℚ)))}
    {s : PairWords.Output} {y : Option (Vector Bool (k+3) × (Fin (j+(k+(k+k))) → ℚ))}
    (hy : evalRat m = some y) (ho : PairWords.decode y s) :
    ∃ z, evalRat (fairReplyM m) = some z ∧ decode z s := by
  rw [fairReplyM,evalRat_bind,hy,Option.bind_some]
  rcases y with _ | ⟨S,f⟩
  · exact ⟨none,rfl,ho⟩
  · refine ⟨some (fairDataPlan S f).value,rfl,?_⟩
    simp only [decode,(fairDataPlan_value S f).1,(fairDataPlan_value S f).2]
    exact ho

local notation "P" => Schedule.Request.data (request x rows c ε q E) (publicCounts B a) w W
local notation "denResult" => Grid.outputGrid E (j+(k+(k+k))) (publicCounts B a) ε

theorem source_eq :
    Data.source P = hierarchyPairM x rows B a c (Fin.natAdd k 1) (Fin.natAdd k 2) ε q := rfl

theorem grid_eq : Packed.denominator P = denResult := rfl

variable (h : Schedule.Bounds (request x rows c ε q E) (publicCounts B a) w r W)
include h

set_option maxHeartbeats 1000000
attribute [local irreducible] Packed.output evalRat maxForestM pairMWith Grid.factor Grid.shrink

theorem exact_output :
    let s := Packed.output (Packed.input P)
    ∃ y, evalRat (hierarchyFairCall x rows B a ε q c) = some y ∧
      decode y s.1 ∧ s.2 = denResult := by
  intro s
  obtain ⟨y,hy,ho,hd⟩ := Packed.exact_output h.valid
  rw [source_eq] at hy
  rw [grid_eq] at hd
  obtain ⟨z,hz,hs⟩ := materialize (k := k) (j := j) hy ho
  unfold hierarchyFairCall
  exact ⟨z,hz,hs,hd⟩


theorem physical_cells {y : Option (FairData ℚ k j)}
    (he : evalRat (hierarchyFairCall x rows B a ε q c) = some y) :
    ∀ b, y = some b → Trace.Cells denResult (Trace.fairMassBits w (publicCounts B a)) b.f :=
  (Trace.reply x rows B a ε q (c := c) (D := E) h.capacity h.grid
    h.epsilon h.quality h.vertices h.edges h.residual h.correction h.shape).post y he

theorem with_cells :
    let s := Packed.output (Packed.input P)
    ∃ y, evalRat (hierarchyFairCall x rows B a ε q c) = some y ∧
      decode y s.1 ∧ s.2 = denResult ∧
      ∀ b, y = some b → Trace.Cells denResult (Trace.fairMassBits w (publicCounts B a)) b.f := by
  intro s
  obtain ⟨y,he,ho,hd⟩ := exact_output x rows c ε q h
  exact ⟨y,he,ho,hd,physical_cells x rows c ε q h he⟩

theorem retained :
    let z := Retained.input P
    let s := Retained.output z
    (∃ y, evalRat (hierarchyFairCall x rows B a ε q c) = some y ∧
      decode y s.1.1 ∧ s.1.2 = denResult ∧
      ∀ b, y = some b → Trace.Cells denResult (Trace.fairMassBits w (publicCounts B a)) b.f) ∧
    s.2 = (ArcRowsWords.sourceInput x,(ProgressWords.raw (storedGraph x) rows
      (CorrectionWords.Data.mask (k+3))).2) ∧
    Retained.work z ≤ 1+Retained.copyPrice P+1+Packed.budget P w (publicCounts B a).outer := by
  intro z s
  have hs : s.1 = Packed.output (Packed.input P) := congrArg Prod.fst Retained.output_eq
  refine ⟨?_,rfl,Retained.work_le h.valid⟩
  rw [hs]
  exact with_cells x rows c ε q h

end BlockFlow.Impl.Fair.PairWords.Callback
