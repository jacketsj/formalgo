import BlockFlow.Ipm.Nonlinear.Words.Runtime.ResidentBoundedAnswer
import Engine.FlagRetryAdapter.Code
import MachineKit.KernelRegion
import MachineKit.VerifiedWord

/-! # The resident loop beside a read-only context

The same resident tick and countdown, compiled over `Ctx × State`. The
context is moved past each sub-region and is never copied. -/
namespace BlockFlow.Word.Trial.ContextLoop
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open MachineKit.Control Formalgo Formalgo.Lib.IR MachineKit.Portable
open BlockFlow.Ipm.Nonlinear.Words.Runtime BlockFlow.Ipm.Nonlinear.Words.Runtime.TickWords

set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 3000000

variable {Ctx : Type} [MachineKit.Control.Layout Ctx] [Formalgo.Code Ctx ℕ] [Loader Ctx]
  [MachineKit.Control.Layout.MetricBound Ctx]
variable {f : Ctx × Selected → List Parts}

def fix (f : Ctx × Selected → List Parts) (ctx : Ctx) : Answer.Provider :=
  Resident.BoundedAnswer.output (fun s => f (ctx, s))

def step (f : Ctx × Selected → List Parts) (y : Ctx × Resident.State) : Ctx × Resident.State :=
  (y.1, Resident.activeStep (fix f y.1) y.2)

def clipped (f : Ctx × Selected → List Parts) (z : Ctx × Selected) : List Parts :=
  Resident.BoundedAnswer.output (fun s => f (z.1, s)) z.2

def guarded (f : Ctx × Selected → List Parts) (z : Ctx × Selected) : List Parts :=
  Answer.answer (fix f z.1) z.2

open Engine.FlagRetry.Glue in
/-- A routing step over abstract layouts. -/
noncomputable def wired {A B : Type} [MachineKit.Control.Layout A] [MachineKit.Control.Layout B]
    [Formalgo.Code A ℕ] {g : A → B} (w : Wire g) (h : w.order.Nodup) : VerifiedRegion g :=
  VerifiedRegion.action g (w.region h).code

open Engine.FlagRetry.Glue

/-- Sequential composition with an explicit polynomial allowance, so that no
loader or metric bound is needed for the context. -/
noncomputable def seq {A B C : Type} [MachineKit.Control.Layout A] [MachineKit.Control.Layout B]
    [MachineKit.Control.Layout C] [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] {g : A → B} {h : B → C}
    (a : VerifiedRegion g) (b : VerifiedRegion h) (cap : A → ℕ) [MachineKit.Control.Growth cap]
    (le : ∀ x, a.plan.cost x + b.plan.cost (g x) ≤ cap x) : VerifiedRegion (fun x => h (g x)) :=
  ⟨a.plan.thenDo b.plan, MachineKit.Control.Growth.of_le (g := cap) le, max a.limit b.limit,
    (a.code.raiseLimit (le_max_left _ _)).thenDo (b.code.raiseLimit (le_max_right _ _))⟩

instance {A : Type} [Formalgo.Code A ℕ] (k : ℕ) :
    MachineKit.Control.Growth (fun _ : A => k) := inferInstance

noncomputable def clipRegion (answer : VerifiedRegion (fun z : Ctx × Selected => (z, f z))) :
    VerifiedRegion (fun z : Ctx × Selected => (z, clipped f z)) :=
  let w1 : Wire (fun y : (Ctx × Selected) × List Parts => ((y.1.2, y.2), y.1.1)) :=
    let w := Wire.id ((Ctx × Selected) × List Parts)
    (w.fst.snd.pair w.snd).pair w.fst.fst
  let w2 : Wire (fun y : (Selected × List Parts) × Ctx => ((y.2, y.1.1), y.1.2)) :=
    let w := Wire.id ((Selected × List Parts) × Ctx)
    (w.snd.pair w.fst.fst).pair w.fst.snd
  (((answer.thenDo (wired w1 (by unfold w1; wire_nodup))).thenDo
    (Resident.BoundedAnswer.clipRegion.first Ctx)).thenDo
      (wired w2 (by unfold w2; wire_nodup))).congr (fun _ => rfl)

omit [Loader Ctx] [MachineKit.Control.Layout.MetricBound Ctx] in
private theorem route_cost {A B : Type} [MachineKit.Control.Layout A]
    [MachineKit.Control.Layout B] [Formalgo.Code A ℕ] {g : A → B}
    (w : Engine.FlagRetry.Glue.Wire g) (h : w.order.Nodup) (x : A) :
    (wired w h).plan.cost x = 1 := rfl

noncomputable def emptyRegion {Ctx : Type} [MachineKit.Control.Layout Ctx]
    [Formalgo.Code Ctx ℕ] :
    VerifiedRegion (fun z : Ctx × Selected => (z, ([] : List Parts))) :=
  let w1 : Wire (fun z : Ctx × Selected => (z.2, z.1)) :=
    let w := Wire.id (Ctx × Selected)
    w.snd.pair w.fst
  let w2 : Wire (fun y : (Selected × List Parts) × Ctx => ((y.2, y.1.1), y.1.2)) :=
    let w := Wire.id ((Selected × List Parts) × Ctx)
    (w.snd.pair w.fst.fst).pair w.fst.snd
  let a := seq (wired w1 (by unfold w1; wire_nodup)) (Answer.emptyRegion.first Ctx)
    (fun _ => 2) (fun _ => le_rfl)
  (seq a (wired w2 (by unfold w2; wire_nodup)) (fun _ => 3) (fun _ => le_rfl)).congr
    (fun _ => rfl)

/-- The block test on the three words it reads. -/
def blockFlag (y : ℕ × ℕ × ℕ) : ℕ := if y.2.1 ≤ y.1 ∧ y.1 < y.2.1 + y.2.2 then 1 else 0

noncomputable def flagRegion : VerifiedRegion blockFlag := verified_action(blockFlag)

noncomputable def flagProbe :
    CheckedProbe (fun y : ℕ × (Ctx × Selected) => y.1 = 1) :=
  compile_checked_probe(fun y : ℕ × (Ctx × Selected) => y.1 = 1)

noncomputable def guardedRegion (answer : VerifiedRegion (fun z : Ctx × Selected => (z, f z))) :
    VerifiedRegion (fun z : Ctx × Selected => (z, guarded f z)) :=
  let w1 : Wire (fun z : Ctx × Selected =>
      ((z.2.1.1.1, z.2.1.2.1.1.1, z.2.1.2.1.1.2.1), z)) :=
    let w := Wire.id (Ctx × Selected)
    let env := w.snd.fst.snd.fst.fst
    (w.snd.fst.fst.fst.pair (env.fst.pair env.snd.fst)).pair w
  let w2 : Wire (fun y : ℕ × (Ctx × Selected) => y.2) :=
    (Wire.id (ℕ × (Ctx × Selected))).snd
  let drop := wired w2 (by unfold w2; wire_nodup)
  let choose := VerifiedRegion.branch (fun y : ℕ × (Ctx × Selected) => y.1 = 1) flagProbe
    (drop.thenDo (clipRegion answer)) (drop.thenDo emptyRegion)
  (((wired w1 (by unfold w1; wire_nodup)).thenDo (flagRegion.first (Ctx × Selected))).thenDo
    choose).congr (fun z => by
      have h : blockFlag (z.2.1.1.1, z.2.1.2.1.1.1, z.2.1.2.1.1.2.1) = 1 ↔
          Answer.activeBlock z.2 := by
        unfold blockFlag
        change (if z.2.1.2.1.1.1 ≤ z.2.1.1.1 ∧ z.2.1.1.1 <
          z.2.1.2.1.1.1 + z.2.1.2.1.1.2.1 then 1 else 0) = 1 ↔
          (z.2.1.2.1.1.1 ≤ z.2.1.1.1 ∧ z.2.1.1.1 < z.2.1.2.1.1.1 + z.2.1.2.1.1.2.1)
        split <;> simp_all
      unfold guarded Answer.answer
      dsimp only
      by_cases hb : Answer.activeBlock z.2
      · rw [if_pos (h.mpr hb),if_pos hb]; rfl
      · rw [if_neg (fun e => hb (h.mp e)),if_neg hb])

noncomputable def tickRegion (answer : VerifiedRegion (fun z : Ctx × Selected => (z, f z))) :
    VerifiedRegion (step f) :=
  let w1 : Wire (fun y : Ctx × Resident.State => (y.2, y.1)) :=
    let w := Wire.id (Ctx × Resident.State)
    w.snd.pair w.fst
  let w2 : Wire (fun y : (Selected × Resident.TapeFrame) × Ctx => ((y.2, y.1.1), y.1.2)) :=
    let w := Wire.id ((Selected × Resident.TapeFrame) × Ctx)
    (w.snd.pair w.fst.fst).pair w.fst.snd
  let w3 : Wire (fun y : ((Ctx × Selected) × List Parts) × Resident.TapeFrame =>
      ((y.1.1.2, y.1.2), (y.2, y.1.1.1))) :=
    let w := Wire.id (((Ctx × Selected) × List Parts) × Resident.TapeFrame)
    (w.fst.fst.snd.pair w.fst.snd).pair (w.snd.pair w.fst.fst.fst)
  let w4 : Wire (fun y : TickWords.Input × (Resident.TapeFrame × Ctx) =>
      ((y.1.1, y.2.1), y.2.2)) :=
    let w := Wire.id (TickWords.Input × (Resident.TapeFrame × Ctx))
    (w.fst.fst.pair w.snd.fst).pair w.snd.snd
  let w5 : Wire (fun y : Resident.State × Ctx => (y.2, y.1)) :=
    let w := Wire.id (Resident.State × Ctx)
    w.snd.pair w.fst
  let a := ((wired w1 (by unfold w1; wire_nodup)).thenDo (Resident.prepareRegion.first Ctx)).thenDo
    ((selectRegion.first Resident.TapeFrame).first Ctx)
  let b := (a.thenDo (wired w2 (by unfold w2; wire_nodup))).thenDo
    ((guardedRegion answer).first Resident.TapeFrame)
  let c := (b.thenDo (wired w3 (by unfold w3; wire_nodup))).thenDo
    (dispatchRegion.first (Resident.TapeFrame × Ctx))
  let d := (c.thenDo (wired w4 (by unfold w4; wire_nodup))).thenDo
    (Resident.finishRegion.first Ctx)
  (d.thenDo (wired w5 (by unfold w5; wire_nodup))).congr (fun _ => rfl)

/-! ## The countdown -/

def remaining (y : Ctx × Resident.State) : ℕ := Resident.remaining y.2
def status (y : Ctx × Resident.State) : ℕ := Resident.status y.2
def more (y : Ctx × Resident.State) : Prop := Resident.more y.2

instance (y : Ctx × Resident.State) : Decidable (more y) := by unfold more; infer_instance

omit [MachineKit.Control.Layout Ctx] [Formalgo.Code Ctx ℕ] [Loader Ctx]
  [MachineKit.Control.Layout.MetricBound Ctx] in
theorem more_eq : Countdown.more (remaining (Ctx := Ctx)) status = more := by
  funext y
  exact congrFun Resident.Loop.more_eq y.2

theorem decrement (y : Ctx × Resident.State) (h : more y) :
    remaining (step f y) = remaining y - 1 := by
  have := Resident.active_remaining (f := fix f y.1) y.2 h
  change Resident.remaining (Resident.activeStep (fix f y.1) y.2) = Resident.remaining y.2 - 1
  omega

def body (price : Ctx × Resident.State → ℕ) (f : Ctx × Selected → List Parts) :
    Kernel (Ctx × Resident.State) (Ctx × Resident.State) :=
  Kernel.during more (Kernel.call (step f) price)

theorem body_eq {price : Ctx × Resident.State → ℕ} {x y : Ctx × Resident.State} {j : ℕ}
    (h : (body price f).run x y j) : more x ∧ y = step f x := ⟨h.1, h.2.1⟩

noncomputable def bound (price : Ctx × Resident.State → ℕ) (f : Ctx × Selected → List Parts) :
    IterationBound (body price f) where
  cap := Resident.retainedEnvelope
  inv m i (y : Ctx × Resident.State) := SizeOK m y.1 ∧ Resident.RawInvariant m i y.2
  start hy := ⟨(SizeOK.pair_iff.mp hy).1, Resident.invariant_start (SizeOK.pair_iff.mp hy).2⟩
  step := by
    intro m i x y j hx hr
    obtain ⟨hm, rfl⟩ := body_eq hr
    exact ⟨hx.1, Resident.invariant_step
      (Resident.BoundedAnswer.answerWithin (fun s => f (x.1, s))) hx.2 hm⟩
  fits := by
    intro m i x _ hx
    have h := Resident.invariant_fits hx.2
    exact SizeOK.pair_iff.mpr ⟨hx.1.widen (by
      change m ≤ Resident.retainedCap m i
      unfold Resident.retainedCap
      omega), h⟩

noncomputable def probe : CheckedProbe (more (Ctx := Ctx)) :=
  compile_checked_probe(more (Ctx := Ctx))

def output (f : Ctx × Selected → List Parts) (y : Ctx × Resident.State) : Ctx × Resident.State :=
  (y.1, Resident.Loop.output (fix f y.1) y.2)

omit [MachineKit.Control.Layout Ctx] [Formalgo.Code Ctx ℕ] [Loader Ctx]
  [MachineKit.Control.Layout.MetricBound Ctx] in
theorem run_eq (k : ℕ) (y : Ctx × Resident.State) :
    Countdown.run status (step f) k y =
      (y.1, Countdown.run Resident.status (Resident.activeStep (fix f y.1)) k y.2) := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    by_cases h : Resident.status y.2 = 0
    · simp only [Countdown.run, status, h, if_true]
      exact ih (step f y)
    · simp [Countdown.run, status, h]

/-- The metered source path when a tick has price `price`. -/
def meter (price : Ctx × Resident.State → ℕ) (f : Ctx × Selected → List Parts)
    (y : Ctx × Resident.State) : ℕ :=
  Countdown.metered remaining status (step f) price y

theorem solves (price : Ctx × Resident.State → ℕ) :
    (Kernel.loop more (body price f)).Solves (fun x y => y = output f x) (meter price f) := by
  have h := Countdown.solves_metered remaining status (step f) price
    (fun x hx => decrement x (more_eq ▸ hx))
  change (Kernel.loop (Countdown.more remaining status) (Kernel.call (step f) price)).Solves _ _ at h
  rw [more_eq] at h
  intro x
  obtain ⟨y, j, hr, hy, hj⟩ := h x
  refine ⟨y, j, Kernel.Repeat.during hr, ?_, hj⟩
  rw [hy]
  unfold Countdown.output
  rw [run_eq]
  rfl

theorem charge_bound {price : Ctx × Resident.State → ℕ} {C d : ℕ}
    (fee : ∀ x, price x ≤ C * (inputMetric x + 2) ^ d)
    {M N : ℕ} (hm : 1 < M) {k i : ℕ} (time : i + k ≤ N)
    {x : Ctx × Resident.State} (hrem : remaining x = k) (hx : (bound price f).inv M i x) :
    Countdown.charge status (step f) price k x ≤
      k * (C * (MachineKit.Control.Layout.width (A := Ctx × Resident.State) *
        (bound price f).cap.eval M N + 2) ^ d + 2) + 1 := by
  induction k generalizing i x with
  | zero => simp [Countdown.charge]
  | succ k ih =>
    rw [Countdown.charge]
    by_cases hs : status x = 0
    · rw [if_pos hs]
      have hg : more x := by
        refine ⟨hs, ?_⟩
        unfold remaining Resident.remaining at hrem
        omega
      have hr : remaining (step f x) = k := by
        rw [decrement x hg, hrem]
        rfl
      have next := (bound price f).step (j := price x + 1) hx
        ⟨hg, Kernel.call_run (step f) price x⟩
      have rest := ih (show i + 1 + k ≤ N by omega) hr next
      have fit := ((bound price f).fits hm hx).widen
        ((bound price f).cap.mono le_rfl (show i ≤ N by omega))
      have cost := (fee x).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left
        (Nat.add_le_add_right (MachineKit.Control.Layout.MetricBound.bound fit) 2) d))
      rw [Nat.succ_mul]
      omega
    · simp [hs]

instance : MachineKit.Control.Growth (remaining (Ctx := Ctx)) := by
  have h : MachineKit.Control.Growth Resident.horizon := by
    unfold Resident.horizon
    exact MachineKit.Control.Growth.projectedNat _
  have h' : MachineKit.Control.Growth Resident.remaining :=
    MachineKit.Control.Growth.of_le (g := Resident.horizon) (fun x => Nat.sub_le _ _)
  exact MachineKit.Control.Growth.snd (A := Ctx) Resident.remaining

theorem meter_growth (price : Ctx × Resident.State → ℕ) [MachineKit.Control.Growth price] :
    MachineKit.Control.Growth (meter price f) := by
  obtain ⟨C, d, fee⟩ := (inferInstance : MachineKit.Control.Growth price).bound
  let cap := capacity (A := Ctx × Resident.State) (Loader.reserve (A := Ctx × Resident.State))
  letI : MachineKit.Control.Growth cap := by unfold cap capacity; infer_instance
  let live (x : Ctx × Resident.State) := (bound price f).cap.eval (cap x) (remaining x)
  letI : MachineKit.Control.Growth live :=
    (bound price f).cap.small (f := cap) (g := remaining) inferInstance inferInstance
  let b (x : Ctx × Resident.State) :=
    C * (MachineKit.Control.Layout.width (A := Ctx × Resident.State) * live x + 2) ^ d + 2
  letI : MachineKit.Control.Growth b := by unfold b; infer_instance
  letI : MachineKit.Control.Growth (fun x => remaining x * b x) := MachineKit.Control.Growth.mul
  have ht : MachineKit.Control.Growth (fun x => remaining x * b x + 1) :=
    MachineKit.Control.Growth.add
  refine @MachineKit.Control.Growth.of_le _ _ _ _ ht ?_
  intro x
  exact charge_bound fee (show 1 < cap x by unfold cap capacity; omega)
    (show 0 + remaining x ≤ remaining x by simp) rfl ((bound price f).start (Loader.sizeOK x))

/-- The compiled loop, priced by the compiled tick's own work. -/
noncomputable def loopRegion (answer : VerifiedRegion (fun z : Ctx × Selected => (z, f z))) :
    VerifiedRegion (output f) :=
  let t := tickRegion answer
  let body : KernelRegion (body t.plan.cost f) :=
    let b := (KernelRegion.ofMobile t.code).expand
      (Countdown.expand t.plan (fun _ => le_rfl))
    KernelRegion.ofMobile (b.code.during more)
  letI := t.growth
  (KernelRegion.loop probe body (bound t.plan.cost f)).verified (meter t.plan.cost f)
    (meter_growth t.plan.cost) (solves t.plan.cost)

theorem loopRegion_plan (answer : VerifiedRegion (fun z : Ctx × Selected => (z, f z)))
    (x : Ctx × Resident.State) :
    (loopRegion answer).plan.cost x = meter (tickRegion answer).plan.cost f x := rfl

/-- Work of one tick when a callback call costs `fee`. -/
def tickWork (f : Ctx × Selected → List Parts) (fee : Ctx × Selected → ℕ) (ctx : Ctx)
    (x : Resident.State) : ℕ :=
  let s := select (Resident.request x)
  CappedSelect.work (Resident.request x).1 +
    (1 + (if Answer.activeBlock s then fee (ctx, s) + 3 * (f (ctx, s)).length + 5 else 1) +
      dispatchWork (s, Answer.answer (fix f ctx) s) + 1) + 2

theorem guarded_cost (answer : VerifiedRegion (fun z : Ctx × Selected => (z, f z)))
    (z : Ctx × Selected) : (guardedRegion answer).plan.cost z ≤
      (if Answer.activeBlock z.2 then answer.plan.cost z + 3 * (f z).length + 5 else 1) + 12 := by
  have h : blockFlag (z.2.1.1.1, z.2.1.2.1.1.1, z.2.1.2.1.1.2.1) = 1 ↔
      Answer.activeBlock z.2 := by
    change (if z.2.1.2.1.1.1 ≤ z.2.1.1.1 ∧ z.2.1.1.1 <
      z.2.1.2.1.1.1 + z.2.1.2.1.1.2.1 then 1 else 0) = 1 ↔
      (z.2.1.2.1.1.1 ≤ z.2.1.1.1 ∧ z.2.1.1.1 < z.2.1.2.1.1.1 + z.2.1.2.1.1.2.1)
    split <;> simp_all
  have hc : (clipRegion answer).plan.cost z ≤ answer.plan.cost z + 3 * (f z).length + 8 := by
    change answer.plan.cost z + 1 + (3 * (f z).length + 5) + 1 ≤ _
    omega
  have he : (emptyRegion (Ctx := Ctx)).plan.cost z ≤ 4 := by
    change 1 + Answer.emptyRegion.plan.cost z.2 + 1 ≤ 4
    have e : Answer.emptyRegion.plan.cost z.2 = 1 := rfl
    omega
  change 1 + 1 + (1 + (if blockFlag (z.2.1.1.1, z.2.1.2.1.1.1, z.2.1.2.1.1.2.1) = 1 then
    1 + (clipRegion answer).plan.cost z else 1 + (emptyRegion (Ctx := Ctx)).plan.cost z)) ≤ _
  by_cases hb : Answer.activeBlock z.2
  · rw [if_pos (h.mpr hb), if_pos hb]; omega
  · rw [if_neg (fun e => hb (h.mp e)), if_neg hb]; omega

theorem tick_cost (answer : VerifiedRegion (fun z : Ctx × Selected => (z, f z)))
    (y : Ctx × Resident.State) :
    (tickRegion answer).plan.cost y ≤ tickWork f answer.plan.cost y.1 y.2 + 20 := by
  have h := guarded_cost answer (y.1, select (Resident.request y.2))
  have hd := dispatch_cost (select (Resident.request y.2),
    Answer.answer (fix f y.1) (select (Resident.request y.2)))
  change 1 + 1 + CappedSelect.work (Resident.request y.2).1 + 1 +
    (guardedRegion answer).plan.cost (y.1, select (Resident.request y.2)) + 1 +
    dispatchRegion.plan.cost (select (Resident.request y.2),
      Answer.answer (fix f y.1) (select (Resident.request y.2))) + 1 + 1 + 1 ≤ _
  rw [hd]
  unfold tickWork
  dsimp only at h ⊢
  omega

theorem charge_le (answer : VerifiedRegion (fun z : Ctx × Selected => (z, f z)))
    (k : ℕ) (y : Ctx × Resident.State) :
    Countdown.charge status (step f) (tickRegion answer).plan.cost k y ≤
      21 * Countdown.charge Resident.status (Resident.activeStep (fix f y.1))
        (tickWork f answer.plan.cost y.1) k y.2 := by
  induction k generalizing y with
  | zero => simp [Countdown.charge]
  | succ k ih =>
    rw [Countdown.charge, Countdown.charge]
    by_cases hs : Resident.status y.2 = 0
    · have hs' : status y = 0 := hs
      rw [if_pos hs, if_pos hs']
      have h1 := tick_cost answer y
      have h2 := ih (step f y)
      change _ ≤ 21 * Countdown.charge Resident.status (Resident.activeStep (fix f y.1))
        (tickWork f answer.plan.cost y.1) k (Resident.activeStep (fix f y.1) y.2) at h2
      omega
    · have hs' : ¬status y = 0 := hs
      rw [if_neg hs, if_neg hs']
      omega

theorem meter_le (answer : VerifiedRegion (fun z : Ctx × Selected => (z, f z)))
    (y : Ctx × Resident.State) :
    meter (tickRegion answer).plan.cost f y ≤
      21 * Countdown.metered Resident.remaining Resident.status
        (Resident.activeStep (fix f y.1)) (tickWork f answer.plan.cost y.1) y.2 :=
  charge_le answer _ y

/-! ## Skipping empty blocks -/

def emptyBlock (s : Selected) : Prop :=
  Segments.size (GlobalBlockTable.members s.2.1) (s.1.1.1 - s.1.2.1.1.1) = 0

instance (s : Selected) : Decidable (emptyBlock s) := by unfold emptyBlock; infer_instance

def skipped (f : Ctx × Selected → List Parts) (z : Ctx × Selected) : List Parts :=
  if emptyBlock z.2 then [] else f z

abbrev Ends := List ℕ × ℕ × ℕ

def emptyFlag (y : Ends) : Ends × ℕ :=
  (y, if Segments.size (y.1, ([] : List Members.Member)) (y.2.1 - y.2.2) = 0 then 1 else 0)

noncomputable def emptyFlagRegion : VerifiedRegion emptyFlag := verified_action(emptyFlag)

abbrev Rest (Ctx : Type) := Ctx × CappedSelect.Output ×
  (List Members.Member × (GlobalBlockTable.HeaderSegment × List ℕ × GlobalBlockTable.RowSegment) ×
    PriceTable × ℕ)

noncomputable def skipRegion (answer : VerifiedRegion (fun z : Ctx × Selected => (z, f z))) :
    VerifiedRegion (fun z : Ctx × Selected => (z, skipped f z)) :=
  let w1 : Wire (fun z : Ctx × Selected =>
      (((z.2.2.1.1.1, z.2.1.1.1, z.2.1.2.1.1.1) : Ends),
        ((z.1, z.2.1, (z.2.2.1.1.2, z.2.2.1.2, z.2.2.2.1, z.2.2.2.2)) : Rest Ctx))) :=
    let w := Wire.id (Ctx × Selected)
    let out := w.snd.fst
    let st := w.snd.snd
    let table := st.fst
    (table.fst.fst.pair (out.fst.fst.pair out.snd.fst.fst.fst)).pair
      (w.fst.pair (out.pair (table.fst.snd.pair (table.snd.pair (st.snd.fst.pair st.snd.snd)))))
  let w2 : Wire (fun y : (Ends × ℕ) × Rest Ctx =>
      (y.1.2, ((y.2.1, y.2.2.1,
        (((y.1.1.1, y.2.2.2.1), y.2.2.2.2.1), y.2.2.2.2.2.1, y.2.2.2.2.2.2)) : Ctx × Selected))) :=
    let w := Wire.id ((Ends × ℕ) × Rest Ctx)
    let r := w.snd
    let inner := r.snd.snd
    w.fst.snd.pair (r.fst.pair (r.snd.fst.pair
      (((w.fst.fst.fst.pair inner.fst).pair inner.snd.fst).pair
        (inner.snd.snd.fst.pair inner.snd.snd.snd))))
  let w3 : Wire (fun y : ℕ × (Ctx × Selected) => y.2) :=
    (Wire.id (ℕ × (Ctx × Selected))).snd
  let drop := wired w3 (by unfold w3; wire_nodup)
  let skip := seq drop emptyRegion (fun _ => 4) (fun _ => le_rfl)
  let keep : VerifiedRegion (fun y : ℕ × (Ctx × Selected) => (y.2, f y.2)) :=
    letI := answer.growth
    letI : MachineKit.Control.Growth (fun y : ℕ × (Ctx × Selected) => answer.plan.cost y.2) :=
      MachineKit.Control.Growth.snd (A := ℕ) answer.plan.cost
    seq drop answer (fun y => 1 + answer.plan.cost y.2) (fun _ => le_rfl)
  let choose := VerifiedRegion.branch (fun y : ℕ × (Ctx × Selected) => y.1 = 1) flagProbe
    skip keep
  let route := seq (seq (wired w1 (by unfold w1; wire_nodup)) (emptyFlagRegion.first (Rest Ctx))
    (fun _ => 2) (fun _ => le_rfl)) (wired w2 (by unfold w2; wire_nodup)) (fun _ => 3)
      (fun _ => le_rfl)
  letI := answer.growth
  letI : MachineKit.Control.Growth (fun z : Ctx × Selected => answer.plan.cost z + 20) :=
    MachineKit.Control.Growth.add
  (seq route choose (fun z => answer.plan.cost z + 20) (fun z => by
    have hr : route.plan.cost z = 3 := rfl
    rw [hr]
    change 3 + (1 + (if (emptyFlag (z.2.2.1.1.1, z.2.1.1.1, z.2.1.2.1.1.1)).2 = 1 then
      skip.plan.cost ((emptyFlag (z.2.2.1.1.1, z.2.1.1.1, z.2.1.2.1.1.1)).2, z)
      else keep.plan.cost ((emptyFlag (z.2.2.1.1.1, z.2.1.1.1, z.2.1.2.1.1.1)).2, z))) ≤ _
    have h1 : ∀ y, skip.plan.cost y ≤ 4 := fun _ => le_rfl
    have h2 : ∀ y, keep.plan.cost y = 1 + answer.plan.cost y.2 := fun _ => rfl
    split
    · have := h1 ((emptyFlag (z.2.2.1.1.1, z.2.1.1.1, z.2.1.2.1.1.1)).2, z)
      omega
    · rw [h2]
      dsimp only
      omega)).congr (fun z => by
      have h : (emptyFlag (z.2.2.1.1.1, z.2.1.1.1, z.2.1.2.1.1.1)).2 = 1 ↔ emptyBlock z.2 := by
        change (if Segments.size (z.2.2.1.1.1, ([] : List Members.Member))
          (z.2.1.1.1 - z.2.1.2.1.1.1) = 0 then 1 else 0) = 1 ↔ _
        change _ ↔ Segments.size (z.2.2.1.1.1, z.2.2.1.1.2)
          (z.2.1.1.1 - z.2.1.2.1.1.1) = 0
        have e : Segments.size (z.2.2.1.1.1, z.2.2.1.1.2) (z.2.1.1.1 - z.2.1.2.1.1.1) =
            Segments.size (z.2.2.1.1.1, ([] : List Members.Member))
              (z.2.1.1.1 - z.2.1.2.1.1.1) := rfl
        rw [e]
        split <;> simp_all
      unfold skipped
      by_cases hb : emptyBlock z.2
      · rw [if_pos hb]
        exact (if_pos (h.mpr hb)).trans rfl
      · rw [if_neg hb]
        exact (if_neg (fun e => hb (h.mp e))).trans rfl)

theorem skipRegion_cost (answer : VerifiedRegion (fun z : Ctx × Selected => (z, f z)))
    (z : Ctx × Selected) : (skipRegion answer).plan.cost z ≤
      if emptyBlock z.2 then 20 else answer.plan.cost z + 20 := by
  have h : (emptyFlag (z.2.2.1.1.1, z.2.1.1.1, z.2.1.2.1.1.1)).2 = 1 ↔ emptyBlock z.2 := by
    change (if Segments.size (z.2.2.1.1.1, ([] : List Members.Member))
      (z.2.1.1.1 - z.2.1.2.1.1.1) = 0 then 1 else 0) = 1 ↔
      Segments.size (z.2.2.1.1.1, ([] : List Members.Member))
        (z.2.1.1.1 - z.2.1.2.1.1.1) = 0
    split <;> simp_all
  have he : (emptyRegion (Ctx := Ctx)).plan.cost z ≤ 4 := by
    change 1 + Answer.emptyRegion.plan.cost z.2 + 1 ≤ 4
    have e : Answer.emptyRegion.plan.cost z.2 = 1 := rfl
    omega
  change 3 + (1 + (if (emptyFlag (z.2.2.1.1.1, z.2.1.1.1, z.2.1.2.1.1.1)).2 = 1 then
    1 + (emptyRegion (Ctx := Ctx)).plan.cost z else 1 + answer.plan.cost z)) ≤ _
  by_cases hb : emptyBlock z.2
  · rw [if_pos (h.mpr hb), if_pos hb]; omega
  · rw [if_neg (fun e => hb (h.mp e)), if_neg hb]; omega

end BlockFlow.Word.Trial.ContextLoop
