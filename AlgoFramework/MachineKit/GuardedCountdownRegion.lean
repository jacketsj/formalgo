import Engine.GuardedCountdown
import MachineKit.Retain

/-! Live-cap invariant for the generic measured controller.
The verified output measure bounds the next state's layout;
an overflow returns the prior state. The raw controller can
therefore use a single polynomial envelope on arbitrary inputs. -/
namespace Engine.GuardedCountdown
open MachineKit.Control Formalgo Formalgo.Lib.IR Layout

variable {A : Type} [Code A ℕ] [ClonePlan A] [RawMetricPlan.Measure A]
variable [Layout A] [r : Loader A]
variable (f : A → A) (step : Algorithm f) (finished : A → ℕ)

def extra (A : Type) [Code A ℕ] [Layout A] [Loader A] := Loader.reserve (A:=A)+Layout.count (A:=A)+3

def guardEnvelope (A : Type) [Code A ℕ] [Layout A] [Loader A] : Envelope where
  eval m _ := m+extra A
  mono hm _ := Nat.add_le_add_right hm _
  covers m _ := Nat.le_add_right m _
  small hf _ := by letI := hf; infer_instance

/-- The cap and public rank stay within their initial bounds.
The numerical state fits the larger constant layout margin
as soon as either the original input or the measured result does. -/
def liveBound : IterationBound (Kernel.call (next f) (workStep f step)) where
  cap := guardEnvelope A
  inv m _ x := remaining x<m ∧ cap x<m ∧ aborted x<m+extra A ∧ SizeOK (m+extra A) x.2
  start := by
    intro m x hx
    obtain ⟨hsc,ha⟩ := SizeOK.pair_iff.mp hx
    obtain ⟨hrem,hsc'⟩ := SizeOK.pair_iff.mp hsc
    obtain ⟨hc,hf⟩ := SizeOK.pair_iff.mp hsc'
    exact ⟨SizeOK.nat_iff.mp hrem,SizeOK.nat_iff.mp hc,
      (SizeOK.nat_iff.mp hf).trans_le (Nat.le_add_right _ _),ha.widen (Nat.le_add_right _ _)⟩
  step := by
    intro m k x y j hx hr
    obtain ⟨rfl,_⟩ := hr
    rcases hx with ⟨hn,hc,ha,hs⟩
    unfold next
    split_ifs with h
    · refine ⟨by change remaining x-1<m; omega,hc,ha,?_⟩
      apply (Loader.sizeOK (f x.2)).widen
      unfold capacity extra
      unfold accepted at h
      have hh := h.trans hc.le
      omega
    · refine ⟨by change remaining x-1<m; omega,hc,?_,hs⟩
      change 1<m+extra A
      unfold extra
      omega
  fits := by
    intro m k x _ hx
    rcases hx with ⟨hn,hc,ha,hs⟩
    exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr
      ⟨SizeOK.nat_iff.mpr (hn.trans_le (Nat.le_add_right _ _)),SizeOK.pair_iff.mpr
        ⟨SizeOK.nat_iff.mpr (hc.trans_le (Nat.le_add_right _ _)),SizeOK.nat_iff.mpr ha⟩⟩,hs⟩

/-- Reuse the actual subcall's checked mobile region inside the
metered guard's explicit loop invariant. -/
def bodyTree {limit : ℕ} (code : Mobile step.kernel limit) (tree : InvariantProgram step.kernel) :
    InvariantProgram (body f step).kernel :=
  .thenDo (.thenDo (.thenDo (.infer _) (InvariantProgram.retain code tree (Tail A))) (.infer _)) (.infer _)

def tree {limit : ℕ} (code : Mobile step.kernel limit) (tr : InvariantProgram step.kernel) :
    InvariantProgram (kernel f step finished) :=
  .loop _ (liveBound f step) (.expand (Countdown.expand (body f step) (body_cost f step)) (bodyTree f step code tr))

variable [MetricBound A] [Growth step.cost] [Growth (ClonePlan.work (A:=A))]
    [Growth (RawMetricPlan.work (A:=A))]

-- Sketch: The single completed action's result metric has the
-- polynomial envelope from the actual mobile code, and each
-- live controller state remains under its independent cap.
theorem work_growth {limit : ℕ} (code : Mobile step.kernel limit) : Growth (work f step finished) := by
  letI : Growth (fun x : A => RawMetricPlan.work (f x)) := code.nextGrowth step.correct RawMetricPlan.work
  letI : Growth (fun x : Frame A => ClonePlan.work x.2) := Growth.snd ClonePlan.work
  letI : Growth (fun x : Frame A => step.cost x.2) := Growth.snd step.cost
  letI : Growth (fun x : Frame A => RawMetricPlan.work (f x.2)) := Growth.snd (fun x : A => RawMetricPlan.work (f x))
  letI : Growth (workStep f step) := by unfold workStep; infer_instance
  letI : Growth (remaining (A:=A)) := by unfold remaining; infer_instance
  exact Countdown.metered_growth _ _ _ _ (liveBound f step)

end Engine.GuardedCountdown
