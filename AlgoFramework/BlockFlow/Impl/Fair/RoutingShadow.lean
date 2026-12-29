import BlockFlow.Impl.Fair.RoutingCost

/-! # Static price of the weighted solve after initialization

Rearrange the input into a comparison layout with no inverse
column. Its metric is bounded by the original input metric. Only
the copy charge depends on the omitted column.
-/

namespace BlockFlow.Impl.Fair.RoutingWords
open Engine Engine.RationalWords WeightLoop MachineKit.Control
open Formalgo Formalgo.Lib.IR

def shaped (f : Frame) (b : Column) (s : Seg) (q : Words) (inv : Column) : Solve.Input :=
  let g := f.2.2.1
  (f.1,(( (f.2.1,g.1,g.2.1,g.2.2.1,g.2.2.2.1,b,g.2.2.2.2),f.2.2.2),
    ((s,q),inv)))

def shadow (x : Input) :=
  shaped x.2.1 x.2.2.1.1 x.2.2.1.2.1 x.1 []

theorem pairLength {A B : Type} [Code A Nat] [Code B Nat] (a : A) (b : B) :
    (Code.encode (Value := Nat) (a,b)).length =
      (Code.encode (Value := Nat) a).length + (Code.encode (Value := Nat) b).length :=
  List.length_append

theorem shadow_metric (x : Input) : inputMetric (shadow x) ≤ inputMetric x := by
  have h := WordMetric.fits_metric x
  have hl := length_le_inputMetric x
  rcases x with ⟨q,⟨k,e,⟨C,T,D,a,z⟩,t⟩,⟨b,s,r⟩,c⟩
  apply WordMetric.metric_le
  · simp only [shadow,shaped,WordMetric.prod_iff] at h ⊢
    have he : WordMetric.Fits (inputMetric (q,(k,e,(C,T,D,a,z),t),(b,s,r),c))
        ([] : Column) := WordMetric.list (Nat.zero_le _) (by simp)
    tauto
  · have hc : 1 ≤ (Code.encode (Value := Nat) c).length :=
      Nat.succ_le_succ (Nat.zero_le _)
    have hz : (Code.encode (Value := Nat) ([] : Column)).length = 1 := rfl
    simp only [shadow,shaped,pairLength,hz] at hl ⊢
    omega

-- Sketch: The scalar occupies a fixed number of words. The extra
-- inverse column costs seven operations per row and per round.
theorem shaped_cost (f : Frame) (b : Column) (s : Seg) (p q : Words) (v : Column) :
    Solve.work (shaped f b s q v) =
      Solve.work (shaped f b s p []) + f.1 * (7*v.length) := by
  have hw : ClonePlan.work q = ClonePlan.work p := rfl
  unfold Solve.work fee copyPrice shaped
  simp only [ClonePlan.work_prod,ClonePlan.work_list,List.length_nil,hw,
    updateShape,UpdateWords.work,UpdateRows.work,RegisterBatch.buildWork,
    responseShape,WeightLoop.cap,rowCount,sumPrice]
  ring

theorem solve_price (x : Input) :
    Solve.work (initialState x) =
      Solve.work (shadow x) + x.2.1.1 * (7*x.2.2.1.2.1.2.1) := by
  let y := (SparseMaxQuotient.output (prepare x).1).1.2
  have hy : y.length = x.2.2.1.2.1.2.1 := inverse_length _
  exact (shaped_cost x.2.1 x.2.2.1.1 x.2.2.1.2.1 x.1 (Guard.run (rate x)).2.1 y).trans
    (by rw [hy]; rfl)

end BlockFlow.Impl.Fair.RoutingWords
