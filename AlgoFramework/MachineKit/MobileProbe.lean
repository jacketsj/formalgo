import MachineKit.Mobile
import MachineKit.Guarded

/-! A predicate may be a direct expression or an entire computation
with indexed reads. The same branch and loop rules cover both. -/

namespace MachineKit.Control
open Engine Formalgo.Lib.IR Layout Handles

/-- Run the test before the loop and again after every body. Peeling
the next test out of the induction hypothesis only changes grouping. -/
theorem Handles.Run.checkedStep {W i j v : Nat} {e : Expr} {p q : Stmt} {s u z : State}
    (he : evalExpr W s.env e = some v) (hv : v ≠ 0)
    (h : Run W p s u i)
    (g : Run W (.seq q (.whileLoop (liftExpr e) (.seq p q))) u z j) :
    Run W (.whileLoop (liftExpr e) (.seq p q)) s z (1+i+j) where
  words := by have := h.words; have := g.words; omega
  exec := by
    intro V t one enough view room
    obtain ⟨r,k,l,middle,a,b⟩ := h.exec one enough view (by omega)
    obtain ⟨a',k',right,last,c,d⟩ := g.exec one enough middle (by omega)
    cases right with
    | seq test rest =>
      exact ⟨a',_, .whileTrue (view.eval (widen_eval he enough)) hv (.seq l test) rest,
        last,by omega,by omega⟩

namespace Mobile

/-- The computation of a guard leaves the same logical state available.
Its private work may require extra room for intermediate values. -/
structure Probe {A : Type} [Layout A] (g : A → Prop) (limit : Nat) where
  stmt : Stmt
  formed : stmt.wfCalls []
  expr : Expr
  factor : Nat
  range : Envelope
  sound : ∀ {W x st}, Resident limit W x st →
    ∃ out j v, Run (range.eval W 1) stmt st out j ∧ Resident limit W x out ∧
      evalExpr W out.env expr = some v ∧ (v ≠ 0 ↔ g x) ∧ j ≤ factor

variable {A B : Type} [Layout A] [Layout B] {limit : Nat} {g : A → Prop}

def Probe.simple (guard : Guard g (ready A limit)) : Probe g limit where
  stmt := .skip
  formed := by trivial
  expr := guard.expr
  factor := 1
  range := .stable
  sound := by
    intro W x st hr
    obtain ⟨v,he,hg⟩ := guard.sound hr
    refine ⟨st,1,v,⟨by omega, ?_⟩,hr,he,hg,le_rfl⟩
    intro V t _ _ view _
    exact ⟨t,1,.skip _,view,by omega,le_rfl⟩

def Probe.read {flag : A → Nat}
    (test : Pass (Kernel.act (fun x => (x, flag x))) limit)
    (iff : ∀ x, flag x ≠ 0 ↔ g x) (binary : ∀ x, flag x ≤ 1) : Probe g limit where
  stmt := (Mobile.lift test).stmt
  formed := (Mobile.lift test).formed
  expr := .var (width (A := A))
  factor := (Mobile.lift test).factor
  range := test.range
  sound := by
    intro W x st hr
    obtain ⟨out,j,he,hs,hc⟩ := (Mobile.lift test).sound
      (x := x) (y := (x,flag x)) (k := 1) ⟨rfl,rfl⟩ hr
    have restored := Pass.restoreBinary hr hs (binary x)
    exact ⟨out,j,flag x,he,Pass.beforeFlag restored, Pass.flagEval restored,iff x,by simpa using hc⟩

def branch {p q : Kernel A B} (test : Probe g limit)
    (a : Mobile p limit) (b : Mobile q limit) : Mobile (Kernel.branch g p q) limit where
  stmt := .seq test.stmt (.ifThenElse (liftExpr test.expr) a.stmt b.stmt)
  formed := ⟨test.formed, a.formed, b.formed⟩
  factor := max (test.factor+1) (max a.factor b.factor)
  range := test.range.join (a.range.join b.range)
  sound := by
    intro W x y k st h hr
    obtain ⟨mid,pre,v,r,ready,he,hg,ct⟩ := test.sound hr
    have hk : 1 ≤ k := by rcases h with ⟨_,_,_,rfl⟩ | ⟨_,_,_,rfl⟩ <;> omega
    have ok : test.range.eval W 1 ≤ (test.range.join (a.range.join b.range)).eval W k :=
      (test.range.mono le_rfl hk).trans (le_max_left _ _)
    have hc : test.factor+1 ≤ max (test.factor+1) (max a.factor b.factor) := le_max_left _ _
    rcases h with ⟨htrue, i, hp, rfl⟩ | ⟨hfalse, i, hq, rfl⟩
    · obtain ⟨out, m, hm, hs, hmc⟩ := a.sound hp ready
      have hle : a.range.eval W i ≤ (test.range.join (a.range.join b.range)).eval W (1 + i) :=
        (a.range.mono le_rfl (Nat.le_add_left _ _)).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      have hw := (a.range.covers W i).trans hle
      refine ⟨out, _, (r.widen ok).seq
        (Run.ifTrue (widen_eval he hw) (hg.mpr htrue) (hm.widen hle)), hs.widen hle, ?_⟩
      have ha : a.factor ≤ max (test.factor+1) (max a.factor b.factor) :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hb := hmc.trans (Nat.mul_le_mul_right i ha)
      rw [Nat.mul_add, Nat.mul_one]
      omega
    · obtain ⟨out, m, hm, hs, hmc⟩ := b.sound hq ready
      have hv : v = 0 := by
        by_contra hz
        exact hfalse (hg.mp hz)
      have hle : b.range.eval W i ≤ (test.range.join (a.range.join b.range)).eval W (1 + i) :=
        (b.range.mono le_rfl (Nat.le_add_left _ _)).trans
          ((le_max_right _ _).trans (le_max_right _ _))
      have hw := (b.range.covers W i).trans hle
      refine ⟨out, _, (r.widen ok).seq
        (Run.ifFalse (widen_eval (hv ▸ he) hw) (hm.widen hle)), hs.widen hle, ?_⟩
      have hb : b.factor ≤ max (test.factor+1) (max a.factor b.factor) :=
        (le_max_right _ _).trans (le_max_right _ _)
      have ha := hmc.trans (Nat.mul_le_mul_right i hb)
      rw [Nat.mul_add, Nat.mul_one]
      omega
end Mobile
end MachineKit.Control
