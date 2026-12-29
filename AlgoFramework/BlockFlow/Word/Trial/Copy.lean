import BlockFlow.Word.Trial.Context
import BlockFlow.Ipm.Nonlinear.Words.Runtime.CombinedWords
import Engine.PlanAllocation
import MachineKit.VerifiedWord

/-! # Copying the static head of a trial

Every array of the head is copied by one indexed fill. The pieces are
glued by field routing, so the context is copied only by its supplied
region. -/
namespace BlockFlow.Word.Trial.HeadCopy
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open MachineKit.Control Formalgo Formalgo.Lib.IR MachineKit.Portable
open BlockFlow.Ipm.Nonlinear.Words.Runtime BlockFlow.Ipm.Nonlinear.Words.Runtime.TickWords
open Engine.FlagRetry.Glue BlockFlow.Word.Trial.ContextLoop

set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 3000000

def listPlan (A : Type) [Inhabited A] : Algorithm (fun l : List A => (l, l)) :=
  (Algorithm.fillRows (fun l : List A => l.length) (fun l j => l.getD j default)).congr
    (fun l => by
      refine Prod.ext rfl ?_
      change (List.range l.length).map (fun j => l.getD j default) = l
      apply List.ext_getElem
      · simp
      · intro j _ h
        simp [List.getD_eq_getElem?_getD, h])

def listWork (A : Type) (l : List A) : ℕ := 3 * l.length + 4

theorem list_cost (A : Type) [Inhabited A] (l : List A) : (listPlan A).cost l ≤ listWork A l := by
  change l.length + 1 + (2 * l.length + 3) ≤ _
  unfold listWork
  omega

instance : Growth (listWork ℕ) := by unfold listWork; infer_instance
instance : Growth (listWork (ℕ × ℕ)) := by unfold listWork; infer_instance
instance : Growth (listWork Members.Member) := by unfold listWork; infer_instance
instance : Growth (listWork ColumnSpan) := by unfold listWork; infer_instance
instance : Growth (listWork Incident.Row) := by unfold listWork; infer_instance
instance : Growth (listWork Storage.Column) := by unfold listWork; infer_instance
instance : Growth (listWork Storage.Entry) := by unfold listWork; infer_instance

noncomputable def natList : VerifiedRegion (fun l : List ℕ => (l, l)) :=
  verified_bounded(listPlan ℕ, listWork ℕ, list_cost ℕ)
noncomputable def pairList : VerifiedRegion (fun l : List (ℕ × ℕ) => (l, l)) :=
  verified_bounded(listPlan (ℕ × ℕ), listWork (ℕ × ℕ), list_cost (ℕ × ℕ))
noncomputable def memberList : VerifiedRegion (fun l : List Members.Member => (l, l)) :=
  verified_bounded(listPlan Members.Member, listWork Members.Member, list_cost Members.Member)
noncomputable def spanList : VerifiedRegion (fun l : List ColumnSpan => (l, l)) :=
  verified_bounded(listPlan ColumnSpan, listWork ColumnSpan, list_cost ColumnSpan)
noncomputable def rowList : VerifiedRegion (fun l : List Incident.Row => (l, l)) :=
  verified_bounded(listPlan Incident.Row, listWork Incident.Row, list_cost Incident.Row)
noncomputable def columnList : VerifiedRegion (fun l : List Storage.Column => (l, l)) :=
  verified_bounded(listPlan Storage.Column, listWork Storage.Column, list_cost Storage.Column)
noncomputable def entryList : VerifiedRegion (fun l : List Storage.Entry => (l, l)) :=
  verified_bounded(listPlan Storage.Entry, listWork Storage.Entry, list_cost Storage.Entry)

/-- A scalar is copied by routing alone. -/
noncomputable def natCopy : VerifiedRegion (fun n : ℕ => (n, n)) :=
  wired ((Wire.id ℕ).pair (Wire.id ℕ)) (by wire_nodup)

/-- Copy a pair from copies of its two parts. -/
noncomputable def prodCopy {A B : Type} [MachineKit.Control.Layout A]
    [MachineKit.Control.Layout B] [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] [Loader A] [Loader B]
    [MachineKit.Control.Layout.MetricBound A] [MachineKit.Control.Layout.MetricBound B]
    (a : VerifiedRegion (fun x : A => (x, x))) (b : VerifiedRegion (fun x : B => (x, x))) :
    VerifiedRegion (fun p : A × B => (p, p)) :=
  let w1 : Wire (fun y : (A × A) × B => (y.2, y.1)) :=
    let w := Wire.id ((A × A) × B)
    w.snd.pair w.fst
  let w2 : Wire (fun y : (B × B) × (A × A) => ((y.2.1, y.1.1), (y.2.2, y.1.2))) :=
    let w := Wire.id ((B × B) × (A × A))
    (w.snd.fst.pair w.fst.fst).pair (w.snd.snd.pair w.fst.snd)
  (((( a.first B).thenDo (wired w1 (by unfold w1; wire_nodup))).thenDo (b.first (A × A))).thenDo
    (wired w2 (by unfold w2; wire_nodup))).congr (fun _ => rfl)

theorem prodCopy_cost {A B : Type} [MachineKit.Control.Layout A]
    [MachineKit.Control.Layout B] [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] [Loader A] [Loader B]
    [MachineKit.Control.Layout.MetricBound A] [MachineKit.Control.Layout.MetricBound B]
    (a : VerifiedRegion (fun x : A => (x, x))) (b : VerifiedRegion (fun x : B => (x, x)))
    (p : A × B) : (prodCopy a b).plan.cost p = a.plan.cost p.1 + b.plan.cost p.2 + 2 := by
  change a.plan.cost p.1 + 1 + b.plan.cost p.2 + 1 = _
  omega

abbrev Rest :=
  Resident.Fixed × Reset.Input × ℕ × ℕ × PrimalTable × ℕ × ℕ

noncomputable def tables : VerifiedRegion (fun x : SamplerTables => (x, x)) :=
  prodCopy spanList (prodCopy natList natList)

noncomputable def env : VerifiedRegion (fun x : CappedSelect.Env => (x, x)) :=
  prodCopy (prodCopy natCopy (prodCopy natCopy (prodCopy natCopy natCopy)))
    (prodCopy tables (prodCopy (prodCopy natCopy (prodCopy natCopy natCopy)) natCopy))

noncomputable def blockTable : VerifiedRegion (fun x : GlobalBlockTable.Table => (x, x)) :=
  prodCopy (prodCopy natList memberList)
    (prodCopy (prodCopy natList pairList) (prodCopy natList (prodCopy natList rowList)))

noncomputable def priceTable : VerifiedRegion (fun x : PriceTable => (x, x)) :=
  prodCopy natCopy (prodCopy (prodCopy natCopy natCopy) columnList)

noncomputable def fixed : VerifiedRegion (fun x : Resident.Fixed => (x, x)) :=
  prodCopy env (prodCopy blockTable (prodCopy priceTable natCopy))

noncomputable def resetInput : VerifiedRegion (fun x : Reset.Input => (x, x)) :=
  prodCopy natCopy (prodCopy natList (prodCopy natCopy (prodCopy natCopy natList)))

noncomputable def primalRows : VerifiedRegion (fun x : PrimalTable => (x, x)) :=
  prodCopy pairList entryList

noncomputable def rest : VerifiedRegion (fun x : Rest => (x, x)) :=
  prodCopy fixed (prodCopy resetInput (prodCopy natCopy (prodCopy natCopy
    (prodCopy primalRows (prodCopy natCopy natCopy)))))

theorem natCopy_cost (n : ℕ) : natCopy.plan.cost n = 1 := rfl

/-- The work of `rest` in terms of the array lengths. -/
def restWork (x : Rest) : ℕ :=
  let e := x.1.1
  let t := x.1.2.1
  3 * (e.2.1.1.length + e.2.1.2.1.length + e.2.1.2.2.length +
    t.1.1.length + t.1.2.length + t.2.1.1.length + t.2.1.2.length + t.2.2.1.length +
    t.2.2.2.1.length + t.2.2.2.2.length + x.1.2.2.1.2.2.length +
    x.2.1.2.1.length + x.2.1.2.2.2.2.length + x.2.2.2.2.1.1.length + x.2.2.2.2.1.2.length) + 200

theorem rest_le (x : Rest) : rest.plan.cost x ≤ restWork x := by
  have hn : ∀ n, natCopy.plan.cost n = 1 := natCopy_cost
  have h1 : ∀ l, natList.plan.cost l = 3 * l.length + 4 := fun _ => rfl
  have h2 : ∀ l, pairList.plan.cost l = 3 * l.length + 4 := fun _ => rfl
  have h3 : ∀ l, memberList.plan.cost l = 3 * l.length + 4 := fun _ => rfl
  have h4 : ∀ l, spanList.plan.cost l = 3 * l.length + 4 := fun _ => rfl
  have h5 : ∀ l, rowList.plan.cost l = 3 * l.length + 4 := fun _ => rfl
  have h6 : ∀ l, columnList.plan.cost l = 3 * l.length + 4 := fun _ => rfl
  have h7 : ∀ l, entryList.plan.cost l = 3 * l.length + 4 := fun _ => rfl
  simp only [rest, fixed, env, tables, blockTable, priceTable, resetInput, primalRows,
    prodCopy_cost, hn, h1, h2, h3, h4, h5, h6, h7]
  unfold restWork
  dsimp only
  omega

theorem fst_le {A B : Type} [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] (y : A × B) :
    inputMetric y.1 ≤ inputMetric y := by
  apply WordMetric.metric_le
  · intro w hw
    exact le_inputMetric y (List.mem_append_left _ hw)
  · refine le_trans ?_ (length_le_inputMetric y)
    change _ ≤ (Formalgo.Code.encode (Value := ℕ) y.1 ++ Formalgo.Code.encode (Value := ℕ) y.2).length
    rw [List.length_append]
    exact Nat.le_add_right _ _

theorem snd_le {A B : Type} [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] (y : A × B) :
    inputMetric y.2 ≤ inputMetric y := by
  apply WordMetric.metric_le
  · intro w hw
    exact le_inputMetric y (List.mem_append_right _ hw)
  · refine le_trans ?_ (length_le_inputMetric y)
    change _ ≤ (Formalgo.Code.encode (Value := ℕ) y.1 ++ Formalgo.Code.encode (Value := ℕ) y.2).length
    rw [List.length_append]
    exact Nat.le_add_left _ _

theorem len_le {A : Type} [Formalgo.Code A ℕ] (l : List A) : l.length ≤ inputMetric l :=
  le_inputMetric l List.mem_cons_self

/-- The copy of the static part is linear in its number of words. -/
theorem rest_cost : ∃ C : ℕ, ∀ x : Rest, rest.plan.cost x ≤ C * inputMetric x + C := by
  refine ⟨245, fun x => (rest_le x).trans ?_⟩
  have a0 : x.1.1.2.1.1.length ≤ inputMetric x :=
    (((((len_le x.1.1.2.1.1).trans (fst_le x.1.1.2.1)).trans (fst_le x.1.1.2)).trans (snd_le x.1.1)).trans (fst_le x.1)).trans (fst_le x)
  have a1 : x.1.1.2.1.2.1.length ≤ inputMetric x :=
    ((((((len_le x.1.1.2.1.2.1).trans (fst_le x.1.1.2.1.2)).trans (snd_le x.1.1.2.1)).trans (fst_le x.1.1.2)).trans (snd_le x.1.1)).trans (fst_le x.1)).trans (fst_le x)
  have a2 : x.1.1.2.1.2.2.length ≤ inputMetric x :=
    ((((((len_le x.1.1.2.1.2.2).trans (snd_le x.1.1.2.1.2)).trans (snd_le x.1.1.2.1)).trans (fst_le x.1.1.2)).trans (snd_le x.1.1)).trans (fst_le x.1)).trans (fst_le x)
  have a3 : x.1.2.1.1.1.length ≤ inputMetric x :=
    (((((len_le x.1.2.1.1.1).trans (fst_le x.1.2.1.1)).trans (fst_le x.1.2.1)).trans (fst_le x.1.2)).trans (snd_le x.1)).trans (fst_le x)
  have a4 : x.1.2.1.1.2.length ≤ inputMetric x :=
    (((((len_le x.1.2.1.1.2).trans (snd_le x.1.2.1.1)).trans (fst_le x.1.2.1)).trans (fst_le x.1.2)).trans (snd_le x.1)).trans (fst_le x)
  have a5 : x.1.2.1.2.1.1.length ≤ inputMetric x :=
    ((((((len_le x.1.2.1.2.1.1).trans (fst_le x.1.2.1.2.1)).trans (fst_le x.1.2.1.2)).trans (snd_le x.1.2.1)).trans (fst_le x.1.2)).trans (snd_le x.1)).trans (fst_le x)
  have a6 : x.1.2.1.2.1.2.length ≤ inputMetric x :=
    ((((((len_le x.1.2.1.2.1.2).trans (snd_le x.1.2.1.2.1)).trans (fst_le x.1.2.1.2)).trans (snd_le x.1.2.1)).trans (fst_le x.1.2)).trans (snd_le x.1)).trans (fst_le x)
  have a7 : x.1.2.1.2.2.1.length ≤ inputMetric x :=
    ((((((len_le x.1.2.1.2.2.1).trans (fst_le x.1.2.1.2.2)).trans (snd_le x.1.2.1.2)).trans (snd_le x.1.2.1)).trans (fst_le x.1.2)).trans (snd_le x.1)).trans (fst_le x)
  have a8 : x.1.2.1.2.2.2.1.length ≤ inputMetric x :=
    (((((((len_le x.1.2.1.2.2.2.1).trans (fst_le x.1.2.1.2.2.2)).trans (snd_le x.1.2.1.2.2)).trans (snd_le x.1.2.1.2)).trans (snd_le x.1.2.1)).trans (fst_le x.1.2)).trans (snd_le x.1)).trans (fst_le x)
  have a9 : x.1.2.1.2.2.2.2.length ≤ inputMetric x :=
    (((((((len_le x.1.2.1.2.2.2.2).trans (snd_le x.1.2.1.2.2.2)).trans (snd_le x.1.2.1.2.2)).trans (snd_le x.1.2.1.2)).trans (snd_le x.1.2.1)).trans (fst_le x.1.2)).trans (snd_le x.1)).trans (fst_le x)
  have a10 : x.1.2.2.1.2.2.length ≤ inputMetric x :=
    ((((((len_le x.1.2.2.1.2.2).trans (snd_le x.1.2.2.1.2)).trans (snd_le x.1.2.2.1)).trans (fst_le x.1.2.2)).trans (snd_le x.1.2)).trans (snd_le x.1)).trans (fst_le x)
  have a11 : x.2.1.2.1.length ≤ inputMetric x :=
    ((((len_le x.2.1.2.1).trans (fst_le x.2.1.2)).trans (snd_le x.2.1)).trans (fst_le x.2)).trans (snd_le x)
  have a12 : x.2.1.2.2.2.2.length ≤ inputMetric x :=
    ((((((len_le x.2.1.2.2.2.2).trans (snd_le x.2.1.2.2.2)).trans (snd_le x.2.1.2.2)).trans (snd_le x.2.1.2)).trans (snd_le x.2.1)).trans (fst_le x.2)).trans (snd_le x)
  have a13 : x.2.2.2.2.1.1.length ≤ inputMetric x :=
    ((((((len_le x.2.2.2.2.1.1).trans (fst_le x.2.2.2.2.1)).trans (fst_le x.2.2.2.2)).trans (snd_le x.2.2.2)).trans (snd_le x.2.2)).trans (snd_le x.2)).trans (snd_le x)
  have a14 : x.2.2.2.2.1.2.length ≤ inputMetric x :=
    ((((((len_le x.2.2.2.2.1.2).trans (snd_le x.2.2.2.2.1)).trans (fst_le x.2.2.2.2)).trans (snd_le x.2.2.2)).trans (snd_le x.2.2)).trans (snd_le x.2)).trans (snd_le x)
  unfold restWork
  dsimp only
  omega

/-! ## The head, with a context that needs no loader -/

section Head
variable {A : Type} [MachineKit.Control.Layout A] [Formalgo.Code A ℕ]

noncomputable def withContext (copy : VerifiedRegion (fun x : A => (x, x))) :
    VerifiedRegion (fun p : A × Rest => (p, p)) :=
  let w1 : Wire (fun y : (A × A) × Rest => (y.2, y.1)) :=
    let w := Wire.id ((A × A) × Rest)
    w.snd.pair w.fst
  let w2 : Wire (fun y : (Rest × Rest) × (A × A) => ((y.2.1, y.1.1), (y.2.2, y.1.2))) :=
    let w := Wire.id ((Rest × Rest) × (A × A))
    (w.snd.fst.pair w.fst.fst).pair (w.snd.snd.pair w.fst.snd)
  letI := copy.growth
  letI := rest.growth
  letI h1 : MachineKit.Control.Growth (fun p : A × Rest => copy.plan.cost p.1) :=
    MachineKit.Control.Growth.fst (B := Rest) copy.plan.cost
  letI h2 : MachineKit.Control.Growth (fun p : A × Rest => rest.plan.cost p.2) :=
    MachineKit.Control.Growth.snd (A := A) rest.plan.cost
  let c1 := seq (copy.first Rest) (wired w1 (by unfold w1; wire_nodup))
    (fun p => copy.plan.cost p.1 + 1) (fun _ => le_rfl)
  letI : MachineKit.Control.Growth (fun p : A × Rest => copy.plan.cost p.1 + 1) :=
    MachineKit.Control.Growth.add
  letI : MachineKit.Control.Growth
      (fun p : A × Rest => copy.plan.cost p.1 + 1 + rest.plan.cost p.2) :=
    MachineKit.Control.Growth.add
  let c2 := seq c1 (rest.first (A × A))
    (fun p => copy.plan.cost p.1 + 1 + rest.plan.cost p.2) (fun _ => le_rfl)
  letI : MachineKit.Control.Growth
      (fun p : A × Rest => copy.plan.cost p.1 + 1 + rest.plan.cost p.2 + 1) :=
    MachineKit.Control.Growth.add
  (seq c2 (wired w2 (by unfold w2; wire_nodup))
    (fun p => copy.plan.cost p.1 + 1 + rest.plan.cost p.2 + 1) (fun _ => le_rfl)).congr
      (fun _ => rfl)

theorem withContext_cost (copy : VerifiedRegion (fun x : A => (x, x))) (p : A × Rest) :
    (withContext copy).plan.cost p = copy.plan.cost p.1 + rest.plan.cost p.2 + 2 := by
  change copy.plan.cost p.1 + 1 + rest.plan.cost p.2 + 1 = _
  omega

end Head

end BlockFlow.Word.Trial.HeadCopy
