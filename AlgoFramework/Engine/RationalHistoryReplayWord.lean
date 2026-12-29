import Engine.RationalHistoryReplay
import MachineKit.RowChanges

/-! The history replay has an explicit numeric invariant:
all retained original data remain fixed, and the guarded
projection table never exceeds the maximum of its initial
words and public arithmetic cap. Repeated updates thus have
one polynomial machine-word envelope rather than a nested
power at each history iteration. -/

namespace Engine.RationalWords.HistoryReplay

open Engine MachineKit.Control

private theorem word_metric_iff {B : Nat} {x : Words} :
    WordMetric.Fits B x ↔ SizeOK (B+1) x := by
  rcases x with ⟨⟨u,v⟩,d⟩
  rw [WordMetric.prod_iff,WordMetric.prod_iff,WordMetric.nat_iff,WordMetric.nat_iff,WordMetric.nat_iff,
    SizeOK.pair_iff,SizeOK.pair_iff,SizeOK.nat_iff,SizeOK.nat_iff,SizeOK.nat_iff]
  omega

-- Sketch: The rounded update preserves coordinate length
-- and every returned field fits the maximum of the guard
-- and the old word bound. The accumulator flag decreases.
theorem step_live {M : Nat} {p : Env} {s : Acc} (hp : SizeOK M p) (hs : SizeOK (M+2) s) (j : Nat) :
    SizeOK (M+2) (step p s j) := by
  obtain ⟨hf,hs⟩ := SizeOK.pair_iff.mp hs
  obtain ⟨hlen,hpayload,hfields⟩ := Layout.RowForm.size_iff.mp hs
  have hcap : Guard.cap (cap p)≤M+1 := by
    have hc := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp hp).1
    unfold Guard.cap cap
    omega
  let x := request ((p,s),j)
  have hold : ∀ a ∈ ReplayUpdate.old x, WordMetric.Fits (M+1) a := fun a ha => word_metric_iff.mpr (hfields a ha)
  have hout := ReplayUpdate.output_fields x (M+1) hcap hold
  have hlen' : (ReplayUpdate.output x).2.length=s.2.length := ReplayUpdate.output_length x
  refine SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr ((min_le_left _ _).trans_lt (SizeOK.nat_iff.mp hf)),Layout.RowForm.size_iff.mpr ⟨?_,?_,?_⟩⟩
  · change (ReplayUpdate.output x).2.length<M+2
    rw [hlen']; exact hlen
  · change Layout.width (A := Words)*(ReplayUpdate.output x).2.length<M+2
    rw [hlen']; exact hpayload
  · intro a ha
    exact word_metric_iff.mp (hout a ha)

private def live (M j : Nat) (z : State) : Prop := SizeOK M z.1.1 ∧ SizeOK (M+2) z.1.2 ∧ z.2<M+j

def envelope : Envelope where
  eval M j := M+2+j
  mono := by intro m n i j hm hj; omega
  covers := by intro m i; omega
  small := by intro A _ f g hf hg; letI := hf; letI := hg; infer_instance

def bound : IterationBound body where
  cap := envelope
  inv := live
  start := by
    intro M z hz
    obtain ⟨h,hi⟩ := SizeOK.pair_iff.mp hz
    obtain ⟨hp,hs⟩ := SizeOK.pair_iff.mp h
    exact ⟨hp,hs.widen (by omega),by simpa using SizeOK.nat_iff.mp hi⟩
  step := by
    intro M j z y k h hr
    obtain ⟨rfl,rfl⟩ := hr
    refine ⟨h.1,step_live h.1 h.2.1 z.2,?_⟩
    have hi := h.2.2
    change z.2+1<M+(j+1)
    omega
  fits := by
    intro M j z hm h
    change SizeOK (M+2+j) z
    exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨h.1.widen (by omega),h.2.1.widen (by omega)⟩,SizeOK.nat_iff.mpr (by have hi := h.2.2; omega)⟩

noncomputable def callTree : InvariantProgram callPlan.kernel :=
  .thenDo (.thenDo (.infer _) (.thenDo (.infer _) (InvariantProgram.retain ReplayUpdate.code ReplayUpdate.tree Saved))) (.infer _)

noncomputable def replayTree : InvariantProgram replayCore.kernel :=
  .thenDo (.thenDo (.infer _) (.loop (fun z => z.2<rounds z.1.1) bound (.expand expansion callTree))) (.infer _)

noncomputable def tree : InvariantProgram plan.kernel := .thenDo (.infer _) replayTree

instance : Growth work := by
  letI : Growth (fun x : Input => n x.1) := by unfold n; infer_instance
  letI : Growth (fun x : Input => stride x.1) := by unfold stride; infer_instance
  letI : Growth (fun x : Input => rounds x.1) := by unfold rounds; infer_instance
  letI : Growth (fun x : Input => Guard.work (cap x.1,0,zero,zero)) := by unfold Guard.work Guard.cap cap; dsimp only; infer_instance
  letI : Growth (fun x : Input => FloorGuard.work (cap x.1,grid x.1,zero)) := by unfold FloorGuard.work Guard.cap cap grid; dsimp only; infer_instance
  unfold work updatePrice
  dsimp only
  infer_instance
attribute [charge_atom] work

set_option maxHeartbeats 18000000 in
-- Retain the entire sparse history through the checked
-- six-stage rounded update and a bounded outer replay.
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end Engine.RationalWords.HistoryReplay
