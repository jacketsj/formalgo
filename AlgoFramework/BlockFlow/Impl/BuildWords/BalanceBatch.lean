import BlockFlow.Impl.BuildWords.BalanceWord
import Engine.RationalRowBatchWord

/-! Shared graph balance residual construction. Each header selects a
contiguous incidence row and contains the exact shifted demand. The
immutable edge and incidence arrays move through the retained row
region once per iteration. The result array has one initialized cell
per vertex and is written in place. -/

namespace BlockFlow.Impl.BuildWords.BalanceBatch
open Engine.RationalWords

abbrev Graph := List Balance.Edge × List Nat
abbrev Header := Nat × Nat × Nat × Words
abbrev Env := RowBatch.Env Graph Header
abbrev Input := RowBatch.Input Graph Header

def view (p : Graph) (r : Header) : Balance.View :=
  (r.1,r.2.1,r.2.2.1,p.1,p.2)
def restore (v : Balance.View) : Graph := v.2.2.2

def post (r : Header) (w : Words) : Service.Query := (2,w,r.2.2.2)

def output (x : Input) : Input := RowBatch.output Balance.size Balance.term view post x

def work (x : Input) : Nat := RowBatch.work Balance.size view x

/-- Work is linear in the total incidence rows actually traversed,
weighted by the logarithm of the public rational cap. -/
theorem work_eq (x : Input) : work x =
    RowBatch.volume Balance.size view x * (Guard.work (x.1.1,0,zero,zero)+4) +
      x.1.2.2.1 * (Guard.work (x.1.1,0,zero,zero)+8) + 3 :=
  RowBatch.work_eq Balance.size view x

theorem volume_le (x : Input) :
    RowBatch.volume Balance.size view x ≤ x.1.2.2.1 * x.1.2.1.2.length := by
  have aux (is : List Nat) :
      (is.map (fun i => Balance.size (view x.1.2.1 (RowBatch.header x.1 i)))).sum ≤
        is.length * x.1.2.1.2.length := by
    induction is with
    | nil => simp
    | cons i is ih =>
      have h : Balance.size (view x.1.2.1 (RowBatch.header x.1 i)) ≤ x.1.2.1.2.length := by
        unfold Balance.size view
        exact (min_le_right _ _).trans (Nat.sub_le _ _)
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  unfold RowBatch.volume
  simpa only [List.length_range] using aux (List.range x.1.2.2.1)

/-- Allocate one result row per vertex before starting the shared
traversal. The public answer retains the graph and header fields. -/
def allocated (x : Env) : Input := (x,List.replicate x.2.2.1 (default : IndexFold.Acc))
def build (x : Env) : Input := output (allocated x)
def buildWork (x : Env) : Nat := x.2.2.1 + 1 + work (allocated x)

def buildPlan : Engine.Algorithm build :=
  RowBatch.allocatePlan.thenDo ⟨RowBatch.controller Balance.size Balance.term view post,
    work, RowBatch.solves Balance.size Balance.term view post⟩

end BlockFlow.Impl.BuildWords.BalanceBatch
