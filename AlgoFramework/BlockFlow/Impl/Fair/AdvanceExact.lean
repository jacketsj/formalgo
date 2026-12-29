import BlockFlow.Impl.Fair.AdvancePlan
import BlockFlow.Impl.Fair.UncrossExact
import BlockFlow.Impl.Fair.TraceStep
import BlockFlow.Impl.Fair.WeightSolveExact

/-! # Matching the cut and flow continuation semantics -/

namespace BlockFlow.Impl.Fair.AdvanceWords
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen WeightLoop
open BlockFlow.Impl.Finite.RationalService (guard_add)

variable {n m d D l w W : ℕ} (G : Digraph n m) (a : IterationData ℚ n m)
  (u : BoxData ℚ m) (τ : ℚ)

def active : Active :=
  (SweepWords.marks a.cut,List.ofFn (encode ∘ a.flow),encode a.value,a.count)

def input (W : ℕ) (z : Solve.Output) : Input :=
  ((2^W,m,encode τ,List.ofFn (BoxWords.edge G u)),z,active a)

def advance : Sum (Vector Bool n) (Fin m → ℚ) → IterationData ℚ n m
  | .inl X => {a with cut := UncrossWords.answer G u a.cut X,count := a.count+1}
  | .inr f => {a with flow := a.flow + f,value := a.value+τ,count := a.count+1}

theorem source (y : Sum (Vector Bool n) (Fin m → ℚ)) :
    evalRat (advanceM G a u τ y) = some (advance G a u τ y) := by
  cases y with
  | inl X => rw [advanceM,evalRat_bind,UncrossWords.source]; rfl
  | inr f =>
    have he : evalRat (Method.gather (fun e => Method.ask (R := OpRet ℚ)
        (.add (a.flow e) (f e)))) = some (a.flow + f) := evalRat_gather fun _ => rfl
    rw [advanceM,evalRat_bind,he]
    rfl

-- Sketch: The cut path has no dependence on the spare mean-flow
-- column. Both masks are compared against the previous residual box.
theorem cut_eq {X : Vector Bool n} {z : Solve.Output} (hz : Solve.decode (m := m) (.inl X) z)
    (hu : Trace.Box D w u) (hd : GridSize d D) (hm : m ≤ 2^l)
    (hw : d+(l+w)+1 ≤ W) :
    output (input G a u τ W z) = active (advance G a u τ (.inl X)) := by
  have no : ¬ isFlow (input G a u τ W z) := hz.1
  have hh : (loadCut (input G a u τ W z)).1 = UncrossWords.input G u a.cut X W :=
    Prod.ext rfl hz.2
  rw [output,if_neg no,byCut,hh,UncrossWords.output_eq G u a.cut X hu hd hm hw]
  rfl

theorem flow_eq {z : Solve.Output} {f : Fin m → ℚ} (hz : Solve.decode (n := n) (.inr f) z)
    (ha : Trace.State D w a) (ht : GridValue D w τ) (hf : Trace.Cells D w f)
    (hd : GridSize d D) (hw : d+w+2 ≤ W) :
    output (input G a u τ W z) = active (advance G a u τ (.inr f)) := by
  have yes : isFlow (input G a u τ W z) := hz.1
  have add {x y : ℚ} (hx : GridValue D w x) (hy : GridValue D w y) :
      Guard.run (2^W,1,encode x,encode y) = Service.scalar (encode (x+y)) :=
    guard_add ((hx.width hd).mono (by omega)) ((hy.width hd).mono (by omega))
      (((hx.add hy).width hd).mono (by omega))
  have hs := ZipFold.output_of_run (encode ∘ a.flow) (encode ∘ f)
    (encode ∘ (a.flow + f)) (cap := 2^W) (tag := 1) (fun i => add (ha.1 i) (hf i))
  have hz' : z.2 = List.ofFn (encode ∘ f) := hz.2
  rw [output,if_pos yes]
  simp only [byFlow,loadFlow,move,save,input,active,hz',hs,add ha.2 ht]
  rfl

theorem price (z : Solve.Output) :
    work (input G a u τ W z) =
    1 + max (24*(W+1)+77 + m*(24*(W+1)+75))
      (6*n+2*m*(24*(W+1)+75)+22) := by
  have hg : Guard.work (2^W,0,zero,zero) = 24*(W+1)+71 := by
    have := BalanceWords.guard_work W
    omega
  have hm : (SweepWords.marks a.cut).length = n := by simp [SweepWords.marks]
  unfold work
  change 1 + max (1+Guard.work (2^W,0,zero,zero)+1+
      (m*(Guard.work (2^W,0,zero,zero)+4)+3)+1)
    (1+(2*(3*(SweepWords.marks a.cut).length+4)+4+
      2*(1+(m*(Guard.work (2^W,0,zero,zero)+4)+3)))+1) = _
  rw [hm,hg]
  congr 2 <;> ring

end BlockFlow.Impl.Fair.AdvanceWords
