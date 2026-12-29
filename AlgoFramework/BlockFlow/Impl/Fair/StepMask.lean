import BlockFlow.Impl.Fair.StepWord

/-! # A uniform bound for routing masks on arbitrary inputs

The untrusted transpose still returns exactly one segment header
per vertex. The solver either keeps the empty mask or publishes
a sweep mask with that many entries, even when scalar guards fail.
-/

namespace BlockFlow.Impl.Fair
open Engine Engine.Library Engine.RationalWords MachineKit.Control

namespace WeightLoop

variable {M : Nat}

-- Sketch: The response's vertex dimension depends only on the
-- transpose header. It stays fixed over every repeated solve.
theorem mask_run (k : Nat) (s : State) (hm : 1 < M)
    (hn : s.1.2.1.1.2.2.1 < M) (hi : SizeOK M s.1.2.2.1.2) :
    SizeOK M (run k s).1.2.2.1.2 := by
  induction k generalizing s with
  | zero => exact hi
  | succ k ih =>
    change SizeOK M (Countdown.run flag step (k+1) s).1.2.2.1.2
    rw [Countdown.run]
    split
    · exact ih (step s) hn (SizeOK.pair_iff.mp (mask_live (request s).1 hm hn)).2
    · exact hi

theorem mask_result (x : Solve.Input) (hm : 1 < M)
    (hn : x.2.1.2.2.1 < M) : SizeOK M (Solve.result x).1.2 :=
  mask_run x.1 (Solve.init x).1 hm hn
    (SizeOK.list_iff.mpr ⟨show ([] : List Nat).length < M by simp; omega,by simp [Solve.init]⟩)

end WeightLoop

private theorem init_count (q : RoutingWords.Input) :
    (RoutingWords.initialState q).2.1.2.2.1 = q.2.1.2.2.2.2.1 := by
  simp only [RoutingWords.initialState,RoutingWords.scales,RoutingWords.assemble,
    RoutingWords.prepare,RoutingWords.request,RoutingWords.paired,RoutingWords.setup]

private theorem arranged_count (y : DynamicRoute.Extended) :
    (DynamicRoute.arrange (y,[])).2.1.2.2.2.2.1 = y.1.1.2.2.1 := rfl

private theorem progress_count (x : ProgressWords.Raw) :
    (ProgressWords.output x).1.2.2.1 = x.1.1.length := by
  simp only [ProgressWords.output,SegmentTranspose.output,SegmentTranspose.views,
    SegmentLayout.unpack,SegmentTranspose.count,(ProgressWords.dims x).1]

theorem DynamicRoute.mask_live {M : Nat} (x : DynamicRoute.Input)
    (hm : 1 < M) (hn : x.1.1.1.length < M) : SizeOK M (DynamicRoute.result x).1.2 := by
  apply WeightLoop.mask_result (RoutingWords.initialState (DynamicRoute.request x)) hm
  simp only [init_count,DynamicRoute.request,arranged_count,progress_count]
  exact hn

end BlockFlow.Impl.Fair
