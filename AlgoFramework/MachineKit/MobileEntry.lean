import MachineKit.Mobile
import MachineKit.Domain

/-! Assemble the loader, a body with movable blocks, and the existing
writer. The total step estimate pays for every retained private block. -/

namespace MachineKit.Control
open Engine Formalgo.Lib.IR Layout Handles

variable {A B : Type} [Layout A] [Layout B]
  [Formalgo.Code A Nat] [r : Loader A] {p : Kernel A B} {limit : Nat}
  {C : Type} [Formalgo.Code C Nat] {f : B → C}

private def closeMobile (main : Stmt) : Prog :=
  {mainLocals := main.maxVar, main := main}

def Mobile.emit (c : Mobile p limit) (output : Output limit f) : Prog :=
  closeMobile (.seq (.seq (adapt 0 (count (A := A)) (r.read 0)) c.stmt)
    (adapt (count (A := B)) (count (A := B)) output.stmt))

theorem Mobile.emit_formed (c : Mobile p limit) (output : Output limit f) : (c.emit output).wf :=
  ⟨le_rfl, ⟨⟨adapt_formed .., c.formed⟩, adapt_formed ..⟩, by simp [emit, closeMobile]⟩

abbrev Mobile.program [Formalgo.Code B Nat] [Writer B] (c : Mobile p limit) : Prog :=
  c.emit (Field.root B limit).output

private def entryFactor (c : Mobile p limit) (w : Output limit f) : Nat :=
  let a := overhead 0 (count (A := A)) * r.factor
  let b := overhead (count (A := B)) (count (A := B)) * w.factor
  a + c.factor + b * (a + c.factor + 1)

private def logicalCap (c : Mobile p limit) (budget : A → Nat) (x : A) : Nat :=
  c.range.eval (capacity (limit + r.reserve) x) (budget x)

private def physicalCap (c : Mobile p limit) (w : Output limit f) (budget : A → Nat)
    (x : A) : Nat :=
  logicalCap c budget x + entryFactor c w * total budget x + 2

variable {goal : A → C → Prop} {budget : A → Nat}

private theorem mobile_realizes (c : Mobile p limit) (w : Output limit f)
    (solves : p.Solves (fun x y => goal x (f y)) budget) :
    AlgoIR.Realizes (c.emit w) ⟨goal⟩ (physicalCap c w budget)
      (fun x => entryFactor c w * total budget x) := by
  intro x
  obtain ⟨y, steps, run, post, time⟩ := solves x
  let st : State := ⟨Env.empty, [], words x, []⟩
  let W := capacity (limit + r.reserve) x
  obtain ⟨s, i, hr, readCost, input⟩ := Loader.initialize limit x
  obtain ⟨t, j, hc, endState, work⟩ := c.sound run input
  have le := c.range.mono (le_refl W) time
  have output := endState.widen le
  have blank : {t with outStream := []} = t := by rw [← output.output]
  obtain ⟨u, k, hw, writeCost, iu, ou, last⟩ :=
    w.sound (x := y) (st := t) (by rw [blank]; exact output)
  have hread := Run.direct hr (show st.heap.length = 0 from rfl)
    (show s.heap.length = count (A := A) by rw [input.heap,blocks])
  have hwrite := Run.direct hw
    (show t.heap.length = count (A := B) by rw [output.heap,blocks])
    (show u.heap.length = count (A := B) by rw [show u.heap = arrays y from last.heap,blocks])
  have initialRun := (hread.widen (c.range.covers W (budget x))).seq (hc.widen le)
  have heap : heapWords t.heap ≤ overhead 0 (count (A := A)) * i + j := by
    simpa only [st,heapWords,List.map_nil,List.sum_nil,Nat.zero_add] using initialRun.words
  have bound : overhead 0 (count (A := A)) * i + j +
      overhead (count (A := B)) (count (A := B)) * k ≤ entryFactor c w * total budget x := by
    unfold entryFactor
    dsimp only
    apply Loader.time_bound _ _ (by unfold total; omega)
    · rw [Nat.add_mul, Nat.mul_assoc]
      exact Nat.add_le_add
        (Nat.mul_le_mul_left _ (readCost.trans (Nat.mul_le_mul_left _ (by unfold total; omega))))
        (work.trans (Nat.mul_le_mul_left _ (by unfold total; omega)))
    · rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _
        (writeCost.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right heap _)))
  have allRun := initialRun.seq hwrite
  have large : 1 < physicalCap c w budget x := by unfold physicalCap; omega
  have enough : c.range.eval W (budget x) ≤ physicalCap c w budget x := by
    unfold physicalCap logicalCap
    exact Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ 2)
  have space' : st.heap.length +
      (overhead 0 (count (A := A)) * i + j + overhead (count (A := B)) (count (A := B)) * k) <
      physicalCap c w budget x := by
    simp only [physicalCap, st, List.length_nil, Nat.zero_add]
    omega
  obtain ⟨v,l,exec,view,_,cost⟩ :=
    allRun.exec large enough (View.initial (words x)) space'
  refine ⟨f y,v,l,exec,cost.trans bound,view.input.trans (iu.trans output.input),?_,post⟩
  rw [view.output,ou,output.output,List.nil_append]

theorem Mobile.observe (c : Mobile p limit) (w : Output limit f) [Growth budget]
    (h : p.Solves (fun x y => goal x (f y)) budget) :
    Portable.Certificate (c.emit w) ⟨goal⟩ (total budget) := by
  let fac := entryFactor c w
  let cap := physicalCap c w budget
  refine ⟨c.emit_formed w, cap, (fun x => fac * total budget x), fac, ?_, ?_,
    mobile_realizes c w h, fun _ => le_rfl⟩
  · intro x
    change 1 ≤ physicalCap c w budget x
    unfold physicalCap
    omega
  · letI : Growth (capacity (A := A) (limit + r.reserve)) := by unfold capacity; infer_instance
    letI : Growth (total budget) := by unfold total; infer_instance
    letI : Growth (logicalCap c budget) := c.range.small inferInstance inferInstance
    letI : Growth cap := by unfold cap physicalCap; infer_instance
    exact Growth.combine (f := cap) (g := fun x => fac * total budget x)

theorem Mobile.mapCertificate (c : Mobile p limit) (w : Output limit f) [Growth budget]
    (h : (p.map f).Solves goal budget) :
    Portable.Certificate (c.emit w) ⟨goal⟩ (total budget) :=
  c.observe w h.beforeMap

/-- Compute a final value while the working storage is still available.
Only the value, never the private working state, is written. -/
theorem Mobile.returning [Layout C] [Writer C] [Growth budget] (h : (p.map f).Solves goal budget)
    (c : Mobile (p.thenDo (.act (fun x => (x, f x)))) limit) :
    Portable.Certificate (c.emit (Field.root (B × C) limit).snd.output) ⟨goal⟩ (total budget) := by
  apply c.observe (goal := goal)
  intro x
  obtain ⟨_, _, ⟨y, i, j, run, ⟨rfl, rfl⟩, rfl⟩, valid, time⟩ := h x
  exact ⟨(y, f y), i + 1, ⟨y, i, 1, run, ⟨rfl,rfl⟩, rfl⟩, valid, time⟩

variable [Formalgo.Code B Nat] [Writer B] {all : A → B → Prop}

theorem Mobile.certificate (c : Mobile p limit) [Growth budget] (h : p.Solves all budget) :
    Portable.Certificate c.program ⟨all⟩ (total budget) :=
  c.observe (Field.root B limit).output (goal := all) h

end MachineKit.Control

namespace MachineKit.Control
open Engine Formalgo Formalgo.Lib.IR

variable {A X B C : Type} [Layout X] [Layout B] {p : Kernel X B} {limit : Nat}

/-- A pass on the encoded input is a pass on the mathematical input with
exactly the same statement, work factor, and growth envelope. -/
def Mobile.onDomain (c : Mobile p limit) (d : Domain A X) :
    @Mobile A B d.layout _ (p.onDomain d) limit := by
  letI : Layout A := d.layout
  exact
    { stmt := c.stmt
      formed := c.formed
      factor := c.factor
      range := c.range
      sound := by
        intro W x y k st hr hs
        exact c.sound hr ((Layout.Agrees.via d.encode).resident_iff.mpr hs) }

variable [Formalgo.Code X Nat] [Loader X] [Formalgo.Code C Nat] {f : B → C}
  {goal : A → C → Prop} {budget : X → Nat} [Growth budget]

/-- The ordinary entry theorem proves exactly the domain specification.
The loader, program and budget use the same underlying encoding. -/
theorem Mobile.observeDomain (c : Mobile p limit) (d : Domain A X) (w : Output limit f)
    (h : p.SolvesOn d (fun x y => goal x (f y)) budget) :
    @MachineKit.Portable.Certificate A C (d.code Nat) _ (c.emit w) ⟨goal⟩
      (fun x => total budget (d.encode x)) := by
  letI : Layout A := d.layout
  letI : Formalgo.Code A Nat := d.code Nat
  letI : Loader A := d.loader
  letI : Growth (fun x : A => budget (d.encode x)) := d.growth budget
  exact (c.onDomain d).observe w h.solves

/-- Observe the final public projection, retaining the restricted input domain. -/
theorem Mobile.mapDomainCertificate (c : Mobile p limit) (d : Domain A X) (w : Output limit f)
    (h : (p.map f).SolvesOn d goal budget) :
    @MachineKit.Portable.Certificate A C (d.code Nat) _ (c.emit w) ⟨goal⟩
      (fun x => total budget (d.encode x)) := by
  have hs : ((p.onDomain d).map f).Solves goal (fun x => budget (d.encode x)) := h.solves
  exact c.observeDomain d w hs.beforeMap

/-- Compute a final value while the working storage is still available,
then write that value alone. -/
theorem Mobile.returningDomain [Layout C] [Writer C] (d : Domain A X)
    (h : (p.map f).SolvesOn d goal budget)
    (c : Mobile (p.thenDo (.act (fun x => (x, f x)))) limit) :
    @MachineKit.Portable.Certificate A C (d.code Nat) _
      (c.emit (Field.root (B × C) limit).snd.output) ⟨goal⟩
      (fun x => total budget (d.encode x)) := by
  letI : Layout A := d.layout
  letI : Formalgo.Code A Nat := d.code Nat
  letI : Loader A := d.loader
  letI : Growth (fun x : A => budget (d.encode x)) := d.growth budget
  have hs : ((p.onDomain d).map f).Solves goal (fun x => budget (d.encode x)) := h.solves
  let impl : Mobile ((p.onDomain d).thenDo (.act (fun x => (x, f x)))) limit := c.onDomain d
  exact Mobile.returning hs impl

variable [Formalgo.Code B Nat] [Writer B] {spec : A → B → Prop}

/-- When the implementation's final state is itself the public output,
use the ordinary result writer. -/
theorem Mobile.domainCertificate (c : Mobile p limit) (d : Domain A X)
    (h : p.SolvesOn d spec budget) :
    @MachineKit.Portable.Certificate A B (d.code Nat) _ c.program ⟨spec⟩
      (fun x => total budget (d.encode x)) :=
  c.observeDomain d (Field.root B limit).output h

end MachineKit.Control
