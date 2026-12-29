import BlockFlow.Ipm.Nonlinear.Words.Runtime.ResidentInvariant
import BlockFlow.Ipm.Nonlinear.Words.Runtime.ResidentLoopRegion

/-! # A bounded local response on every raw input

The response word cap is sixteen times the immutable stopping
numerator. The compiler visits only the returned local answer array.
The bound applies to malformed response words as well as canonical
grid words. Canonical live responses retain their full values at
this cap. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.TickWords.Resident
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open MachineKit.Control Formalgo Formalgo.Lib.IR MachineKit.Portable
open BlockFlow.Rbcd BlockFlow.Rbcd.Budget BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Cap.Stored

set_option synthInstance.maxSize 16384

namespace BoundedAnswer

/-- Depends only on the retained numerical control, not the current
primal, price, cache, selected block, or tape word. -/
def cap (e : CappedSelect.Env) : Nat := 16*e.2.2.2

def clip (e : CappedSelect.Env) (v : Parts) : Parts :=
  BlockData.clip (cap e) v

def output (f : Answer.Provider) (s : Selected) : List Parts :=
  (f s).map (clip s.1.2.1)

theorem clip_bound (e : CappedSelect.Env) (v : Parts) :
    magnitude (clip e v) ≤ 2*cap e := by
  unfold clip BlockData.clip magnitude
  have h₁ := Nat.min_le_right v.1 (cap e)
  have h₂ := Nat.min_le_right v.2 (cap e)
  omega

theorem clip_eq (e : CappedSelect.Env) (v : Parts) (h : magnitude v ≤ cap e) :
    clip e v=v := by
  have hv := part_le_magnitude v
  unfold clip BlockData.clip
  rw [Nat.min_eq_left (hv.1.trans h),Nat.min_eq_left (hv.2.trans h)]

theorem output_eq (f : Answer.Provider) (s : Selected)
    (h : ∀ v∈f s,magnitude v ≤ cap s.1.2.1) :
    output f s=f s := by
  unfold output
  calc
    _ = (f s).map id := List.map_congr_left (fun v hv=>clip_eq _ _ (h v hv))
    _ = _ := List.map_id _

/-- The installed stopping threshold is sufficient for a canonical
grid word of magnitude at most the trial's price/response bound. -/
theorem live_word {S : SaddleSystem} {D K n : Nat} (t : Trial S D K)
    {e : CappedSelect.Env} (hn : 0<n) (he : e.2.2.2=ceilReal n (cutoff t.U))
    (v : Parts) (hv : canonical v) (hb : |value n v| ≤ priceBound t.U) :
    magnitude v ≤ cap e := by
  have hp : priceBound t.U ≤ 16*cutoff t.U := by
    unfold priceBound responseBound cutoff
    linarith [t.initial.one_le]
  have hh := magnitude_le_of_value_le n hn v hv hb
  have hceil : (n:ℝ)*cutoff t.U ≤ (ceilReal n (cutoff t.U):ℝ) := Nat.le_ceil _
  have hR : (magnitude v:ℝ) ≤ (cap e:ℝ) := by
    unfold cap
    rw [he,Nat.cast_mul]
    push_cast
    calc
      _  ≤  (n:ℝ)*priceBound t.U := hh
      _  ≤  (n:ℝ)*(16*cutoff t.U) := mul_le_mul_of_nonneg_left hp (by positivity)
      _  ≤  _ := by linarith
  exact_mod_cast hR

theorem output_live (f : Answer.Provider) (s : Selected)
    {S : SaddleSystem} {D K n : Nat} (t : Trial S D K)
    (hn : 0<n) (he : s.1.2.1.2.2.2=ceilReal n (cutoff t.U))
    (h : ∀ v∈f s,canonical v ∧ |value n v| ≤ priceBound t.U) :
    output f s=f s :=
  output_eq f s (fun v hv=>live_word t hn he v (h v hv).1 (h v hv).2)

private theorem stop_size {m : Nat} {s : Fixed} (h : SizeOK m s) :
    s.1.2.2.2 ≤ m := by
  have he := (SizeOK.pair_iff.mp h).1
  have hs := (SizeOK.pair_iff.mp he).2
  have hh := (SizeOK.pair_iff.mp hs).2
  exact (SizeOK.nat_iff.mp (SizeOK.pair_iff.mp hh).2).le

theorem answerWithin (f : Answer.Provider) : AnswerWithin (output f) := by
  intro x m h _ _ v hv
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
  let e := (select (request x)).1.2.1
  have he : e=x.1.1 := by
    change (CappedSelect.output (request x).1).2.1=x.1.1
    rw [CappedSelect.retained]
    rfl
  have hs := stop_size h
  have hm : 32*m ≤ invariantCoordinateCap m := by
    unfold invariantCoordinateCap
    cases m with
    | zero => decide
    | succ m =>
      have h₀ : 0 ≤ m*m*m := Nat.zero_le _
      have h₁ : 0 ≤ m*m := Nat.zero_le _
      nlinarith
  exact (clip_bound e u).trans (by
    unfold cap
    rw [he,show 2*(16*x.1.1.2.2.2)=32*x.1.1.2.2.2 by ring]
    exact (Nat.mul_le_mul_left _ hs).trans hm)

/-- Clipping has no effect on a selected live response already
within the public cap. All other tick branches ignore the answer. -/
theorem active_eq (f : Answer.Provider) (x : State)
    (h : Answer.activeBlock (select (request x)) →
      ∀ v∈f (select (request x)), magnitude v ≤ cap (select (request x)).1.2.1) :
    activeStep (output f) x=activeStep f x := by
  let s := select (request x)
  have he : Answer.answer (output f) s=Answer.answer f s := by
    unfold Answer.answer
    by_cases hb : Answer.activeBlock s
    · rw [if_pos hb,if_pos hb,output_eq f s (h hb)]
    · rw [if_neg hb,if_neg hb]
  unfold activeStep Answer.tick Answer.complete
  change finish ((dispatch (s,Answer.answer (output f) s)).1,x.2.2.2,cursor x,horizon x)=
    finish ((dispatch (s,Answer.answer f s)).1,x.2.2.2,cursor x,horizon x)
  rw [he]

-- Sketch: the original live invariant supplies bounded responses
-- at every selected block. The two loops then take identical ticks,
-- with the same stop, fuel and tape behavior.
theorem loop_eq (f : Answer.Provider) (Inv : State → Prop)
    (keep : ∀ x,Inv x → more x → Inv (activeStep f x))
    (bound : ∀ x,Inv x → more x → Answer.activeBlock (select (request x)) →
      ∀ v∈f (select (request x)), magnitude v ≤ cap (select (request x)).1.2.1)
    (x : State) (hx : Inv x) :
    Loop.output (output f) x=Loop.output f x := by
  suffices go : ∀ k x,remaining x=k → Inv x →
    Countdown.run status (activeStep (output f)) k x=
      Countdown.run status (activeStep f) k x from go _ x rfl hx
  intro k
  induction k with
  | zero => intro x _ _; rfl
  | succ k ih =>
    intro x hr hi
    by_cases hs : status x=0
    · have hm : more x := by refine ⟨hs,?_⟩; unfold remaining at hr; omega
      have he := active_eq f x (bound x hi hm)
      simp only [Countdown.run,hs,if_true,he]
      apply ih
      · have hnext := active_remaining (f:=f) x hm
        omega
      · exact keep x hi hm
    · simp [Countdown.run,hs]

abbrev Frame := Selected × List Parts

def frameOutput (x : Frame) : Selected × List Parts :=
  (x.1,x.2.map (clip x.1.1.2.1))

/-- Indexed fills allocate and write exactly one bounded local
word per original answer. The global state is retained by ownership. -/
def plan : Algorithm frameOutput :=
  ((Algorithm.fillRows (fun x : Frame=>x.2.length)
    (fun x j=>clip x.1.1.2.1 (Storage.read x.2 j))).map (fun x=>(x.1.1,x.2))).congr
    (fun x=>by
      apply Prod.ext
      · rfl
      change (List.range x.2.length).map (fun j=>clip x.1.1.2.1 (Storage.read x.2 j))=x.2.map (clip x.1.1.2.1)
      apply List.ext_getElem
      · simp
      · intro j hj hj'
        have hi : j<x.2.length := by simpa using hj
        simp [Storage.read,Coordinates.read,hi])

def work (x : Frame) := 3*x.2.length+5

theorem plan_cost (x : Frame) : plan.cost x=work x := by
  change x.2.length+1+(2*x.2.length+3)+1=_
  unfold work
  omega

instance : Growth work := by unfold work; infer_instance

noncomputable def clipRegion : VerifiedRegion frameOutput :=
  verified_bounded(plan,work,fun x=>(plan_cost x).le)

variable {f : Answer.Provider} (provider : VerifiedRegion (fun s : Selected => (s,f s)))

/-- Retain the callback input and cap its output in the already
selected local coordinate order. -/
noncomputable def region : VerifiedRegion (fun s : Selected => (s,output f s)) :=
  (provider.thenDo clipRegion).congr (fun _=>rfl)

theorem region_cost (s : Selected) :
    (region provider).plan.cost s=provider.plan.cost s+3*(f s).length+5 := by
  change provider.plan.cost s+(3*(f s).length+5)=_
  omega

/-- The repeated physical loop is certified on every raw input.
There is no semantic assumption on the provided answer function. -/
noncomputable def loopRegion : VerifiedRegion (Loop.output (output f)) :=
  Loop.region (region provider) (iterationBound (region provider) (answerWithin f))

theorem word : ∃ C : Nat, (tdWordRAM wordArithmetic).SolvableWithin
    ⟨fun (x : State) (y : State) => y=Loop.output (output f) x⟩
    (fun x=>C*total (Loop.meter (region provider)) x) :=
  Loop.word (region provider) (iterationBound (region provider) (answerWithin f))

theorem empty_word : ∃ C : Nat, (tdWordRAM wordArithmetic).SolvableWithin
    ⟨fun (x : State) (y : State) => y=Loop.output (output (fun _ => [])) x⟩
    (fun x=>C*total (Loop.meter (region Answer.emptyRegion)) x) :=
  word Answer.emptyRegion

#machine_check empty_word

/-- A closed one-cell callback exercises allocation, bounded word
conversion, and the complete resident loop compiler. -/
def zeroPlan : Algorithm (fun s : Selected => (s,([(0,0)] : List Parts))) :=
  Algorithm.appendRowsDefault Parts (fun _ : Selected => 1)

theorem zero_cost (s : Selected) : zeroPlan.cost s ≤ 2 := le_rfl

noncomputable def zeroRegion : VerifiedRegion (fun s : Selected => (s,([(0,0)] : List Parts))) :=
  verified_bounded(zeroPlan,(fun _ : Selected => 2),zero_cost)

theorem zero_word : ∃ C : Nat, (tdWordRAM wordArithmetic).SolvableWithin
    ⟨fun (x : State) (y : State) => y=Loop.output (output (fun _ => ([(0,0)] : List Parts))) x⟩
    (fun x=>C*total (Loop.meter (region zeroRegion)) x) :=
  word zeroRegion

#machine_check zero_word

end BoundedAnswer
end BlockFlow.Ipm.Nonlinear.Words.Runtime.TickWords.Resident
