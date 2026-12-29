import MachineKit.Assign
import MachineKit.Envelope
import MachineKit.Monotone

/-! Compositional simulations permitting numeric values to grow during a
run. The inferred envelope determines the final common word cap. -/

namespace MachineKit.Control
open Engine Formalgo.Lib.IR

namespace Resident

theorem widen {A : Type} [Layout A] {limit W V : Nat} {x : A} {st : State}
    (r : Resident limit W x st) (le : W ≤ V) : Resident limit V x st :=
  ⟨r.room.trans_le le, r.input, r.output, r.heap, r.space.trans_le le,
    fun a ha n hn => (r.bounded a ha n hn).trans_le le,
    fun n hn => (r.fits n hn).trans_le le, r.values⟩

end Resident

/-- A compiled kernel together with a polynomial envelope covering local
numeric values throughout its abstract run. -/
structure Pass {A B : Type} [Layout A] [Layout B] (p : Kernel A B) (limit : Nat) where
  stmt : Stmt
  formed : stmt.wfCalls []
  factor : Nat
  range : Envelope
  sound : ∀ {W x y k st}, p.run x y k → Resident limit W x st →
    ∃ out steps, Exec [] (range.eval W k) stmt st out steps ∧
      Resident limit (range.eval W k) y out ∧ steps ≤ factor * k

variable {A B C : Type} [Layout A] [Layout B] [Layout C] {limit : Nat}
  {p : Kernel A B}

def Compiled.toPass (c : Compiled p limit) : Pass p limit where
  stmt := c.stmt
  formed := c.formed
  factor := c.factor
  range := .stable
  sound := c.sound

namespace Pass

def thenDo {q : Kernel B C} (a : Pass p limit) (b : Pass q limit) :
    Pass (p.thenDo q) limit where
  stmt := .seq a.stmt b.stmt
  formed := ⟨a.formed, b.formed⟩
  factor := max a.factor b.factor
  range := a.range.thenDo b.range
  sound := by
    intro W x z k st h hr
    obtain ⟨y, i, j, hp, hq, rfl⟩ := h
    obtain ⟨mid, m, hm, hs, hmc⟩ := a.sound hp hr
    obtain ⟨out, n, hn, ht, hnd⟩ := b.sound hq hs
    have hle : b.range.eval (a.range.eval W i) j ≤
        (a.range.thenDo b.range).eval W (i + j) :=
      b.range.mono (a.range.mono le_rfl (Nat.le_add_right _ _)) (Nat.le_add_left _ _)
    have hmid := (b.range.covers (a.range.eval W i) j).trans hle
    refine ⟨out, m + n, Exec.seq (widen_exec hm hmid) (widen_exec hn hle),
      ht.widen hle, ?_⟩
    rw [Nat.mul_add]
    exact Nat.add_le_add
      (hmc.trans (Nat.mul_le_mul_right i (le_max_left _ _)))
      (hnd.trans (Nat.mul_le_mul_right j (le_max_right _ _)))

def branch {g : A → Prop} {q : Kernel A B} (test : Guard g (ready A limit))
    (a : Pass p limit) (b : Pass q limit) : Pass (Kernel.branch g p q) limit where
  stmt := .ifThenElse test.expr a.stmt b.stmt
  formed := ⟨a.formed, b.formed⟩
  factor := max 1 (max a.factor b.factor)
  range := a.range.join b.range
  sound := by
    intro W x y k st h hr
    obtain ⟨v, he, hg⟩ := test.sound hr
    have hc : 1 ≤ max 1 (max a.factor b.factor) := le_max_left _ _
    rcases h with ⟨htrue, i, hp, rfl⟩ | ⟨hfalse, i, hq, rfl⟩
    · obtain ⟨out, m, hm, hs, hmc⟩ := a.sound hp hr
      have hle : a.range.eval W i ≤ (a.range.join b.range).eval W (1 + i) :=
        (a.range.mono le_rfl (Nat.le_add_left _ _)).trans (le_max_left _ _)
      have hw := (a.range.covers W i).trans hle
      refine ⟨out, m + 1,
        Exec.ifTrue (widen_eval he hw) (hg.mpr htrue) (widen_exec hm hle), hs.widen hle, ?_⟩
      have ha : a.factor ≤ max 1 (max a.factor b.factor) :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hb := hmc.trans (Nat.mul_le_mul_right i ha)
      rw [Nat.mul_add, Nat.mul_one]
      omega
    · obtain ⟨out, m, hm, hs, hmc⟩ := b.sound hq hr
      have hv : v = 0 := by
        by_contra hz
        exact hfalse (hg.mp hz)
      have hle : b.range.eval W i ≤ (a.range.join b.range).eval W (1 + i) :=
        (b.range.mono le_rfl (Nat.le_add_left _ _)).trans (le_max_right _ _)
      have hw := (b.range.covers W i).trans hle
      refine ⟨out, m + 1,
        Exec.ifFalse (widen_eval (hv ▸ he) hw) (widen_exec hm hle), hs.widen hle, ?_⟩
      have hb : b.factor ≤ max 1 (max a.factor b.factor) :=
        (le_max_right _ _).trans (le_max_right _ _)
      have ha := hmc.trans (Nat.mul_le_mul_right i hb)
      rw [Nat.mul_add, Nat.mul_one]
      omega

/-- The guard step provides positive credit for each body invocation,
including abstract bodies whose work could be zero. -/
def loop {g : A → Prop} {body : Kernel A A} (test : Guard g (ready A limit))
    (c : Pass body limit) {d : Nat} (rate : c.range.Rate d) :
    Pass (Kernel.loop g body) limit where
  stmt := .whileLoop test.expr c.stmt
  formed := c.formed
  factor := max 1 c.factor
  range := .linear d
  sound := by
    intro W x y k st h hr
    change Kernel.Repeat g body x y k at h
    have hcost : 1 ≤ max 1 c.factor := le_max_left _ _
    have hfactor : c.factor ≤ max 1 c.factor := le_max_right _ _
    induction h generalizing W st with
    | stop hfalse =>
      obtain ⟨v, he, hg⟩ := test.sound hr
      have hv : v = 0 := by
        by_contra hz
        exact hfalse (hg.mp hz)
      have hw : W ≤ (Envelope.linear d).eval W 1 := (Envelope.linear d).covers _ _
      exact ⟨st, 1, Exec.whileFalse (widen_eval (hv ▸ he) hw), hr.widen hw, by simp [hcost]⟩
    | @step x y z i j ht hb htail ih =>
      obtain ⟨v, he, hg⟩ := test.sound hr
      obtain ⟨mid, m, hm, hs, hmc⟩ := c.sound hb hr
      let cap := W + d * (1 + i)
      have hle : c.range.eval W i ≤ cap :=
        (c.range.mono le_rfl (Nat.le_add_left _ _)).trans (rate W (1 + i) (by omega))
      obtain ⟨out, n, hn, hfinal, hnd⟩ := ih (hs.widen hle)
      have hcap : cap + d * j = W + d * (1 + i + j) := by
        simp [cap, Nat.mul_add, Nat.add_assoc]
      have hw : W ≤ cap + d * j := ((c.range.covers W i).trans hle).trans (Nat.le_add_right _ _)
      have hm' := widen_exec hm (hle.trans (Nat.le_add_right cap (d * j)))
      refine ⟨out, 1 + m + n, ?_, ?_, ?_⟩
      · change Exec [] (W + d * (1 + i + j)) _ _ _ _
        rw [← hcap]
        exact Exec.whileTrue (widen_eval he hw) (hg.mpr ht) hm' hn
      · change Resident limit (W + d * (1 + i + j)) z out
        rw [← hcap]
        exact hfinal
      · have hmBound := hmc.trans (Nat.mul_le_mul_right i hfactor)
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
        omega

end Pass
end MachineKit.Control
