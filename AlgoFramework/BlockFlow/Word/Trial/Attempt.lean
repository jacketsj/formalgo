import BlockFlow.Word.Trial.Copy
import BlockFlow.Ipm.Nonlinear.Words.Runtime.FinalCheck
import BlockFlow.Ipm.Nonlinear.Words.Runtime.Packed
import Engine.BitWordsPairs

/-! # One compiled attempt

Load the draws, reset the state, run the resident loop beside the
context, evaluate `F` once, combine the residuals and check them. -/
namespace BlockFlow.Word.Trial.AttemptWords
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open MachineKit.Control Formalgo Formalgo.Lib.IR MachineKit.Portable
open BlockFlow.Ipm.Nonlinear.Words.Runtime BlockFlow.Ipm.Nonlinear.Words.Runtime.TickWords
open Engine.FlagRetry.Glue BlockFlow.Word.Trial.ContextLoop

set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 3000000

/-! ## Draws -/

abbrev DrawInput := ℕ × ℕ × ℕ × List ℕ

def drawList (y : DrawInput) : List Resident.DrawWord :=
  let w := BitWords.build (y.1 * 2, y.2.1, y.2.2.1, y.2.2.2)
  (List.range y.1).map fun i => (w.getD (2 * i) 0, w.getD (2 * i + 1) 0)

def drawPlan : Algorithm drawList :=
  (((BitWords.plan.first ℕ).prepare
      (fun y : DrawInput => ((y.1 * 2, y.2.1, y.2.2.1, y.2.2.2), y.1))).thenDo
    (Algorithm.fillRows (fun z : List ℕ × ℕ => z.2)
      (fun z i => (z.1.getD (2 * i) 0, z.1.getD (2 * i + 1) 0)))).map Prod.snd

def drawWork (y : DrawInput) : ℕ := y.1 * 2 * (1 + (2 * y.2.1 + 4) + 5) + y.1 * 2 + 3 * y.1 + 12

theorem draw_cost (y : DrawInput) : drawPlan.cost y ≤ drawWork y := by
  have h := BitWords.cost (y.1 * 2, y.2.1, y.2.2.1, y.2.2.2)
  change 1 + BitWords.plan.cost (y.1 * 2, y.2.1, y.2.2.1, y.2.2.2) +
    (y.1 + 1 + (2 * y.1 + 3)) + 1 ≤ _
  rw [h]
  unfold BitWords.work drawWork
  dsimp only
  omega

instance : Growth drawWork := by
  letI : Growth (fun y : DrawInput => y.1) := Growth.projectedNat _
  letI : Growth (fun y : DrawInput => y.2.1) := Growth.projectedNat _
  unfold drawWork
  infer_instance

noncomputable def drawRegion : VerifiedRegion drawList :=
  verified_bounded(drawPlan, drawWork, draw_cost)

/-! ## The check -/

def checkList (x : ℕ × List Parts) : ℕ := Check.flag x

def verdict (y : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  if y.1 ≠ 2 ∧ ¬y.2.1 ≤ y.2.2.1 ∧ y.2.2.2 = 1 then 1 else 0

noncomputable def verdictRegion : VerifiedRegion verdict := verified_action(verdict)

/-! ## The attempt -/

variable {Ctx : Type} [MachineKit.Control.Layout Ctx] [Formalgo.Code Ctx ℕ] [Loader Ctx]
  [MachineKit.Control.Layout.MetricBound Ctx]
variable {f : Ctx × Selected → List Parts} {F : Ctx × Mutable → List Parts}

abbrev Head (Ctx : Type) := Ctx × HeadCopy.Rest

def loopState (f : Ctx × Selected → List Parts) (x : Head Ctx × List ℕ) : Resident.State :=
  (ContextLoop.output f (x.1.1, Resident.init
    (x.1.2.1, x.1.2.2.2.1, Reset.reset x.1.2.2.1,
      drawList (x.1.2.2.2.2.2.2.1, x.1.2.2.2.2.2.2.2, x.1.2.1.1.2.2.1.2.1, x.2)))).2

def residualList (F : Ctx × Mutable → List Parts) (h : Head Ctx) (z : Mutable) : List Parts :=
  CombinedWords.output ((h.2.2.2.2.2.1, h.2.1.2.2.2, h.2.1.2.2.1.2.1, z, F (h.1, z)),
    h.2.1.2.2.1)

def result (f : Ctx × Selected → List Parts) (F : Ctx × Mutable → List Parts)
    (x : Head Ctx × List ℕ) : Mutable × ℕ :=
  let y := loopState f x
  let z := y.2.2.1
  (z, verdict (Resident.status y, x.1.2.1.1.2.2.2, z.1.2.2,
    checkList (x.1.2.2.2.2.1, residualList F x.1 z)))

theorem loop_fixed (f : Ctx × Selected → List Parts) (x : Head Ctx × List ℕ) :
    (loopState f x).1 = x.1.2.1 :=
  (Resident.Loop.output_properties (ContextLoop.fix f x.1.1) _).2.1

abbrev Held := Resident.Fixed × ℕ × ℕ × PrimalTable

/-- The state after the loop: context, numerical state and the retained
status, fixed frame, threshold and primal rows. -/
abbrev AfterLoop (Ctx : Type) := (Ctx × Mutable) × (ℕ × Resident.Fixed × ℕ × PrimalTable)

def liveResult (F : Ctx × Mutable → List Parts)
    (y : ((Ctx × Mutable)) × (Resident.Fixed × ℕ × ℕ × PrimalTable)) : Mutable × ℕ :=
  let z := y.1.2
  let fx := y.2.1
  (z, verdict (y.2.2.1, fx.1.2.2.2, z.1.2.2, checkList (y.2.2.2.1,
    CombinedWords.output ((y.2.2.2.2, fx.2.2.2, fx.2.2.1.2.1, z, F y.1), fx.2.2.1))))

noncomputable def liveRegion
    (evaluate : VerifiedRegion (fun z : Ctx × Mutable => (z, F z))) :
    VerifiedRegion (liveResult (Ctx := Ctx) F) :=
  let s5 := evaluate.first (Resident.Fixed × ℕ × ℕ × PrimalTable)
  let w6 : Wire (fun y : ((Ctx × Mutable) × List Parts) ×
      (Resident.Fixed × ℕ × ℕ × PrimalTable) =>
      ((((y.2.2.2.2, y.2.1.2.2.2, y.2.1.2.2.1.2.1, y.1.1.2, y.1.2), y.2.1.2.2.1) :
        CombinedWords.Input), (y.2.1.1.2.2.2, y.2.2.1, y.2.2.2.1))) :=
    let w := Wire.id (((Ctx × Mutable) × List Parts) ×
      (Resident.Fixed × ℕ × ℕ × PrimalTable))
    let fx := w.snd.fst
    let pt := fx.snd.snd.fst
    ((w.snd.snd.snd.snd.pair (fx.snd.snd.snd.pair (pt.snd.fst.pair
        (w.fst.fst.snd.pair w.fst.snd)))).pair pt).pair
      (fx.fst.snd.snd.snd.pair (w.snd.snd.fst.pair w.snd.snd.snd.fst))
  let s6 := (s5.thenDo (wired w6 (by unfold w6; wire_nodup))).thenDo
    (CombinedWords.region.first (ℕ × ℕ × ℕ))
  let w7 : Wire (fun y : (CombinedWords.Input × List Parts) × (ℕ × ℕ × ℕ) =>
      (((y.2.2.2, y.1.2) : Check.Input), (y.1.1.1.2.2.2.1, y.2.1, y.2.2.1))) :=
    let w := Wire.id ((CombinedWords.Input × List Parts) × (ℕ × ℕ × ℕ))
    (w.snd.snd.snd.pair w.fst.snd).pair
      (w.fst.fst.fst.snd.snd.snd.fst.pair (w.snd.fst.pair w.snd.snd.fst))
  let s7 := (s6.thenDo (wired w7 (by unfold w7; wire_nodup))).thenDo
    (Check.region.first (Mutable × ℕ × ℕ))
  let w8 : Wire (fun y : (Check.Input × ℕ) × (Mutable × ℕ × ℕ) =>
      (((y.2.2.2, y.2.2.1, y.2.1.1.2.2, y.1.2) : ℕ × ℕ × ℕ × ℕ), y.2.1)) :=
    let w := Wire.id ((Check.Input × ℕ) × (Mutable × ℕ × ℕ))
    let z := w.snd.fst
    (w.snd.snd.snd.pair (w.snd.snd.fst.pair (z.fst.snd.snd.pair w.fst.snd))).pair z
  let s8 := (s7.thenDo (wired w8 (by unfold w8; wire_nodup))).thenDo
    (verdictRegion.first Mutable)
  let w9 : Wire (fun y : ℕ × Mutable => (y.2, y.1)) :=
    let w := Wire.id (ℕ × Mutable)
    w.snd.pair w.fst
  (s8.thenDo (wired w9 (by unfold w9; wire_nodup))).congr (fun _ => rfl)

theorem live_cost (evaluate : VerifiedRegion (fun z : Ctx × Mutable => (z, F z)))
    (y : ((Ctx × Mutable)) × (Resident.Fixed × ℕ × ℕ × PrimalTable)) :
    (liveRegion evaluate).plan.cost y ≤ evaluate.plan.cost y.1 +
      CombinedWords.work ((y.2.2.2.2, y.2.1.2.2.2, y.2.1.2.2.1.2.1, y.1.2, F y.1), y.2.1.2.2.1) +
      (CombinedWords.output ((y.2.2.2.2, y.2.1.2.2.2, y.2.1.2.2.1.2.1, y.1.2, F y.1),
        y.2.1.2.2.1)).length + 20 := by
  set ci : CombinedWords.Input :=
    ((y.2.2.2.2, y.2.1.2.2.2, y.2.1.2.2.1.2.1, y.1.2, F y.1), y.2.1.2.2.1) with hci
  have hcheck : ∀ u : Check.Input, Check.region.plan.cost u = u.2.length + 3 := fun _ => rfl
  have hverdict : ∀ u, verdictRegion.plan.cost u = 1 := fun _ => rfl
  unfold liveRegion wired
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, CombinedWords.cost, hcheck, hverdict]
  rw [← hci]
  omega

def stopped (y : ((Ctx × Mutable)) × (Resident.Fixed × ℕ × ℕ × PrimalTable)) : Prop :=
  y.2.1.1.2.2.2 ≤ y.1.2.1.2.2

instance (y : ((Ctx × Mutable)) × (Resident.Fixed × ℕ × ℕ × PrimalTable)) :
    Decidable (stopped y) := by unfold stopped; infer_instance

noncomputable def stopProbe : CheckedProbe (stopped (Ctx := Ctx)) :=
  compile_checked_probe(stopped (Ctx := Ctx))

noncomputable def stoppedRegion : VerifiedRegion
    (fun y : ((Ctx × Mutable)) × (Resident.Fixed × ℕ × ℕ × PrimalTable) => (y.1.2, (0 : ℕ))) :=
  let w : Wire (fun y : ((Ctx × Mutable)) × (Resident.Fixed × ℕ × ℕ × PrimalTable) =>
      (y.1.2, (0 : ℕ))) :=
    let w := Wire.id (((Ctx × Mutable)) × (Resident.Fixed × ℕ × ℕ × PrimalTable))
    w.fst.snd.pair (Wire.zero _)
  wired w (by unfold w; wire_nodup)

noncomputable def afterRegion (evaluate : VerifiedRegion (fun z : Ctx × Mutable => (z, F z))) :
    VerifiedRegion (fun y : ((Ctx × Mutable)) × (Resident.Fixed × ℕ × ℕ × PrimalTable) =>
      if stopped y then (y.1.2, 0) else liveResult F y) :=
  VerifiedRegion.branch stopped stopProbe stoppedRegion (liveRegion evaluate)

noncomputable def region
    (answer : VerifiedRegion (fun z : Ctx × Selected => (z, f z)))
    (evaluate : VerifiedRegion (fun z : Ctx × Mutable => (z, F z))) :
    VerifiedRegion (result f F) :=
  let w1 : Wire (fun x : Head Ctx × List ℕ =>
      (((x.1.2.2.2.2.2.2.1, x.1.2.2.2.2.2.2.2, x.1.2.1.1.2.2.1.2.1, x.2) : DrawInput),
        (x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2.1, x.1.2.2.2.2.2.1))) :=
    let w := Wire.id (Head Ctx × List ℕ)
    let h := w.fst
    let r := h.snd
    let r2 := r.snd
    let r3 := r2.snd
    let r4 := r3.snd
    let r5 := r4.snd
    let r6 := r5.snd
    let D := r.fst.fst.snd.snd.fst.snd.fst
    (r6.fst.pair (r6.snd.pair (D.pair w.snd))).pair
      (h.fst.pair (r.fst.pair (r2.fst.pair (r3.fst.pair (r4.fst.pair r5.fst)))))
  let s1 := (wired w1 (by unfold w1; wire_nodup)).thenDo
    (drawRegion.first (Ctx × Resident.Fixed × Reset.Input × ℕ × ℕ × PrimalTable))
  let w2 : Wire (fun y : List Resident.DrawWord ×
      (Ctx × Resident.Fixed × Reset.Input × ℕ × ℕ × PrimalTable) =>
      (y.2.2.2.1, (y.2.1, y.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2.1, y.2.2.2.2.2.2, y.1))) :=
    let w := Wire.id (List Resident.DrawWord ×
      (Ctx × Resident.Fixed × Reset.Input × ℕ × ℕ × PrimalTable))
    let r := w.snd
    let r2 := r.snd
    let r3 := r2.snd
    let r4 := r3.snd
    let r5 := r4.snd
    r3.fst.pair (r.fst.pair (r2.fst.pair (r4.fst.pair (r5.fst.pair (r5.snd.pair w.fst)))))
  let s2 := (s1.thenDo (wired w2 (by unfold w2; wire_nodup))).thenDo
    (Reset.region.first
      (Ctx × Resident.Fixed × ℕ × ℕ × PrimalTable × List Resident.DrawWord))
  let w3 : Wire (fun y : Mutable ×
      (Ctx × Resident.Fixed × ℕ × ℕ × PrimalTable × List Resident.DrawWord) =>
      (((y.2.2.1, y.2.2.2.1, y.1, y.2.2.2.2.2.2) : Resident.Initial),
        (y.2.1, y.2.2.2.2.1, y.2.2.2.2.2.1))) :=
    let w := Wire.id (Mutable ×
      (Ctx × Resident.Fixed × ℕ × ℕ × PrimalTable × List Resident.DrawWord))
    let r := w.snd
    let r2 := r.snd
    let r3 := r2.snd
    let r4 := r3.snd
    let r5 := r4.snd
    (r2.fst.pair (r3.fst.pair (w.fst.pair r5.snd))).pair
      (r.fst.pair (r4.fst.pair r5.fst))
  let s3 := (s2.thenDo (wired w3 (by unfold w3; wire_nodup))).thenDo
    (Resident.initRegion.first (Ctx × ℕ × PrimalTable))
  let w4 : Wire (fun y : Resident.State × (Ctx × ℕ × PrimalTable) =>
      ((y.2.1, y.1), y.2.2)) :=
    let w := Wire.id (Resident.State × (Ctx × ℕ × PrimalTable))
    (w.snd.fst.pair w.fst).pair w.snd.snd
  let s4 := (s3.thenDo (wired w4 (by unfold w4; wire_nodup))).thenDo
    ((ContextLoop.loopRegion answer).first (ℕ × PrimalTable))
  let w5 : Wire (fun y : (Ctx × Resident.State) × (ℕ × PrimalTable) =>
      (((y.1.1, y.1.2.2.2.1), (y.1.2.1, Resident.status y.1.2, y.2.1, y.2.2)) :
        ((Ctx × Mutable)) × (Resident.Fixed × ℕ × ℕ × PrimalTable))) :=
    let w := Wire.id ((Ctx × Resident.State) × (ℕ × PrimalTable))
    let st := w.fst.snd
    (w.fst.fst.pair st.snd.snd.fst).pair
      (st.fst.pair (st.snd.fst.snd.snd.fst.pair (w.snd.fst.pair w.snd.snd)))
  let s5 := (s4.thenDo (wired w5 (by unfold w5; wire_nodup))).thenDo (afterRegion evaluate)
  s5.congr (fun x => by
    have key : ∀ st : Resident.State, st.1 = x.1.2.1 →
        (let y : ((Ctx × Mutable)) × (Resident.Fixed × ℕ × ℕ × PrimalTable) :=
          ((x.1.1, st.2.2.1), (st.1, Resident.status st, x.1.2.2.2.2.1, x.1.2.2.2.2.2.1))
        if stopped y then (y.1.2, 0) else liveResult F y) =
        (st.2.2.1, verdict (Resident.status st, x.1.2.1.1.2.2.2, st.2.2.1.1.2.2,
          checkList (x.1.2.2.2.2.1, residualList F x.1 st.2.2.1))) := by
      rintro ⟨sf, sr⟩ h
      change sf = x.1.2.1 at h
      subst h
      dsimp only
      split
      · rename_i hs
        refine Prod.ext rfl ?_
        exact (if_neg (fun e => e.2.1 hs)).symm
      · rfl
    exact key (loopState f x) (loop_fixed f x))

/-- Stage by stage: the loads, the loop, and on unstopped states the final
evaluation and residual scan. -/
theorem region_cost
    (answer : VerifiedRegion (fun z : Ctx × Selected => (z, f z)))
    (evaluate : VerifiedRegion (fun z : Ctx × Mutable => (z, F z)))
    (x : Head Ctx × List ℕ) (B : ℕ)
    (hB : ¬x.1.2.1.1.2.2.2 ≤ (loopState f x).2.2.1.1.2.2 →
      evaluate.plan.cost (x.1.1, (loopState f x).2.2.1) +
        CombinedWords.work ((x.1.2.2.2.2.2.1, x.1.2.1.2.2.2, x.1.2.1.2.2.1.2.1,
          (loopState f x).2.2.1, F (x.1.1, (loopState f x).2.2.1)), x.1.2.1.2.2.1) +
        (residualList F x.1 (loopState f x).2.2.1).length ≤ B) :
    (region answer evaluate).plan.cost x ≤
      drawWork (x.1.2.2.2.2.2.2.1, x.1.2.2.2.2.2.2.2, x.1.2.1.1.2.2.1.2.1, x.2) +
      Reset.work x.1.2.2.1 +
      (ContextLoop.loopRegion answer).plan.cost (x.1.1, Resident.init
        (x.1.2.1, x.1.2.2.2.1, Reset.reset x.1.2.2.1,
          drawList (x.1.2.2.2.2.2.2.1, x.1.2.2.2.2.2.2.2, x.1.2.1.1.2.2.1.2.1, x.2))) +
      B + 40 := by
  have h := loop_fixed f x
  set L := (ContextLoop.loopRegion answer).plan.cost (x.1.1, Resident.init
        (x.1.2.1, x.1.2.2.2.1, Reset.reset x.1.2.2.1,
          drawList (x.1.2.2.2.2.2.2.1, x.1.2.2.2.2.2.2.2, x.1.2.1.1.2.2.1.2.1, x.2))) with hL
  set y : ((Ctx × Mutable)) × (Resident.Fixed × ℕ × ℕ × PrimalTable) :=
    ((x.1.1, (loopState f x).2.2.1), ((loopState f x).1, Resident.status (loopState f x),
      x.1.2.2.2.2.1, x.1.2.2.2.2.2.1)) with hy
  have e : (region answer evaluate).plan.cost x =
      1 + drawWork (x.1.2.2.2.2.2.2.1, x.1.2.2.2.2.2.2.2, x.1.2.1.1.2.2.1.2.1, x.2) + 1 +
      Reset.work x.1.2.2.1 + 1 + 1 + 1 + L + 1 + (afterRegion (F := F) evaluate).plan.cost y := rfl
  have hafter : (afterRegion (F := F) evaluate).plan.cost y ≤ B + 22 := by
    have eb : (afterRegion (F := F) evaluate).plan.cost y =
        1 + (if stopped y then 1 else (liveRegion (F := F) evaluate).plan.cost y) := rfl
    rw [eb]
    split
    · omega
    · rename_i hs
      have hs' : ¬x.1.2.1.1.2.2.2 ≤ (loopState f x).2.2.1.1.2.2 := by
        unfold stopped at hs
        rw [hy] at hs
        dsimp only at hs
        rwa [h] at hs
      have hb := hB hs'
      have hl := live_cost (F := F) evaluate y
      have e1 : y.2.1 = x.1.2.1 := h
      rw [e1] at hl
      change (liveRegion evaluate).plan.cost y ≤ evaluate.plan.cost (x.1.1, (loopState f x).2.2.1) +
        CombinedWords.work ((x.1.2.2.2.2.2.1, x.1.2.1.2.2.2, x.1.2.1.2.2.1.2.1,
          (loopState f x).2.2.1, F (x.1.1, (loopState f x).2.2.1)), x.1.2.1.2.2.1) +
        (residualList F x.1 (loopState f x).2.2.1).length + 20 at hl
      omega
  rw [e]
  omega

/-! ## The blank answer -/

def emptyPlan (V : Type) [Inhabited V] : Algorithm (fun n : ℕ => (n, ([] : List V))) :=
  Algorithm.appendRowsDefault V (fun _ => 0)

theorem empty_cost (V : Type) [Inhabited V] (n : ℕ) : (emptyPlan V).cost n ≤ 1 := le_rfl

noncomputable def emptyParts : VerifiedRegion (fun n : ℕ => (n, ([] : List Parts))) :=
  verified_bounded(emptyPlan Parts, (fun _ : ℕ => 1), empty_cost Parts)
noncomputable def emptyColumns : VerifiedRegion (fun n : ℕ => (n, ([] : List ColumnState))) :=
  verified_bounded(emptyPlan ColumnState, (fun _ : ℕ => 1), empty_cost ColumnState)
noncomputable def emptyNats : VerifiedRegion (fun n : ℕ => (n, ([] : List ℕ))) :=
  verified_bounded(emptyPlan ℕ, (fun _ : ℕ => 1), empty_cost ℕ)

noncomputable def blankState {X : Type} [MachineKit.Control.Layout X] [Formalgo.Code X ℕ] :
    VerifiedRegion (fun x : X => (x, (default : Mutable))) :=
  let w1 : Wire (fun x : X => ((0 : ℕ), x)) := (Wire.zero X).pair (Wire.id X)
  let w2 : Wire (fun y : (ℕ × List Parts) × X => (y.1.1, (y.1.2, y.2))) :=
    let w := Wire.id ((ℕ × List Parts) × X)
    w.fst.fst.pair (w.fst.snd.pair w.snd)
  let w3 : Wire (fun y : (ℕ × List ColumnState) × (List Parts × X) =>
      (y.1.1, (y.1.2, y.2.1, y.2.2))) :=
    let w := Wire.id ((ℕ × List ColumnState) × (List Parts × X))
    w.fst.fst.pair (w.fst.snd.pair (w.snd.fst.pair w.snd.snd))
  let w4 : Wire (fun y : (ℕ × List ℕ) × (List ColumnState × List Parts × X) =>
      (y.2.2.2, (((y.2.2.1, y.2.1, y.1.1), y.1.2) : Mutable))) :=
    let w := Wire.id ((ℕ × List ℕ) × (List ColumnState × List Parts × X))
    w.snd.snd.snd.pair ((w.snd.snd.fst.pair (w.snd.fst.pair w.fst.fst)).pair w.fst.snd)
  let a1 := seq (wired w1 (by unfold w1; wire_nodup)) (emptyParts.first X) (fun _ => 2)
    (fun _ => le_rfl)
  let a2 := seq a1 (wired w2 (by unfold w2; wire_nodup)) (fun _ => 3) (fun _ => le_rfl)
  let a3 := seq a2 (emptyColumns.first (List Parts × X)) (fun _ => 4) (fun _ => le_rfl)
  let a4 := seq a3 (wired w3 (by unfold w3; wire_nodup)) (fun _ => 5) (fun _ => le_rfl)
  let a5 := seq a4 (emptyNats.first (List ColumnState × List Parts × X)) (fun _ => 6)
    (fun _ => le_rfl)
  (seq a5 (wired w4 (by unfold w4; wire_nodup)) (fun _ => 7) (fun _ => le_rfl)).congr
    (fun _ => rfl)

theorem blankState_cost {X : Type} [MachineKit.Control.Layout X] [Formalgo.Code X ℕ] (x : X) :
    (blankState (X := X)).plan.cost x = 7 := rfl

end BlockFlow.Word.Trial.AttemptWords
