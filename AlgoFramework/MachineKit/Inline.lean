import MachineKit.Pass

/-! Composition inside a primitive transformation. A source action may
expand to a finite sequence of certified primitives. Its cost factor is
the sum of those factors and remains independent of the input. -/
namespace MachineKit.Control
open Engine Formalgo.Lib.IR Layout

variable {A B C : Type} [Layout A] [Layout B] [Layout C] {limit : Nat}

def Compiled.inline {f : A → B} {g : B → C}
    (a : Compiled (Kernel.act f) limit) (b : Compiled (Kernel.act g) limit) :
    Compiled (Kernel.act (fun x => g (f x))) limit :=
  Code.act _ (.seq a.stmt b.stmt) ⟨a.formed, b.formed⟩ (a.factor + b.factor) (by
    intro W x st hr
    obtain ⟨mid, i, hi, hs, ci⟩ := a.sound (y := f x) (k := 1) ⟨rfl, rfl⟩ hr
    obtain ⟨out, j, hj, ht, cj⟩ := b.sound (y := g (f x)) (k := 1) ⟨rfl,rfl⟩ hs
    exact ⟨_, _, Exec.seq hi hj, ht, by simpa using Nat.add_le_add ci cj⟩)

def Pass.inline {f : A → B} {g : B → C}
    (a : Pass (Kernel.act f) limit) (b : Pass (Kernel.act g) limit) :
    Pass (Kernel.act (fun x => g (f x))) limit where
  stmt := .seq a.stmt b.stmt
  formed := ⟨a.formed, b.formed⟩
  factor := a.factor + b.factor
  range := a.range.thenDo b.range
  sound := by
    intro W x y k st h hr
    change y = g (f x) ∧ k = 1 at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨mid, i, hi, hs, ci⟩ := a.sound (y := f x) (k := 1) ⟨rfl, rfl⟩ hr
    obtain ⟨out, j, hj, ht, cj⟩ := b.sound (y := g (f x)) (k := 1) ⟨rfl, rfl⟩ hs
    refine ⟨_, _, Exec.seq (widen_exec hi (b.range.covers _ _)) hj, ht, ?_⟩
    simpa using Nat.add_le_add ci cj

def Compiled.select {p : A → Prop} [DecidablePred p] {f g : A → B}
    (test : Guard p (ready A limit)) (a : Compiled (Kernel.act f) limit)
    (b : Compiled (Kernel.act g) limit) :
    Compiled (Kernel.act (fun x => if p x then f x else g x)) limit :=
  Code.act _ (.ifThenElse test.expr a.stmt b.stmt) ⟨a.formed, b.formed⟩
    (max a.factor b.factor + 1) (by
      intro W x st hr
      obtain ⟨v, eval, iff⟩ := test.sound hr
      split
      · rename_i hx
        obtain ⟨out, k, run, result, cost⟩ := a.sound (y := f x) (k := 1) ⟨rfl, rfl⟩ hr
        exact ⟨_, _, Exec.ifTrue eval (iff.mpr hx) run, result, by omega⟩
      · rename_i hx
        have hz : v = 0 := by by_contra he; exact hx (iff.mp he)
        obtain ⟨out, k, run, result, cost⟩ := b.sound (y := g x) (k := 1) ⟨rfl, rfl⟩ hr
        exact ⟨_, _, Exec.ifFalse (hz ▸ eval) run, result, by omega⟩)

def Pass.select {p : A → Prop} [DecidablePred p] {f g : A → B}
    (test : Guard p (ready A limit)) (a : Pass (Kernel.act f) limit)
    (b : Pass (Kernel.act g) limit) :
    Pass (Kernel.act (fun x => if p x then f x else g x)) limit where
  stmt := .ifThenElse test.expr a.stmt b.stmt
  formed := ⟨a.formed, b.formed⟩
  factor := max a.factor b.factor + 1
  range := a.range.join b.range
  sound := by
    intro W x y k st h hr
    change y = (if p x then f x else g x) ∧ k = 1 at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨v, eval, iff⟩ := test.sound hr
    have guard := widen_eval eval ((a.range.join b.range).covers W 1)
    split
    · rename_i hx
      obtain ⟨out, k, run, result, cost⟩ := a.sound (y := f x) (k := 1) ⟨rfl, rfl⟩ hr
      have le : a.range.eval W 1 ≤ (a.range.join b.range).eval W 1 := le_max_left _ _
      exact ⟨_, _, .ifTrue guard (iff.mpr hx) (widen_exec run le), result.widen le, by omega⟩
    · rename_i hx
      have hz : v = 0 := by by_contra he; exact hx (iff.mp he)
      obtain ⟨out, k, run, result, cost⟩ := b.sound (y := g x) (k := 1) ⟨rfl, rfl⟩ hr
      have le : b.range.eval W 1 ≤ (a.range.join b.range).eval W 1 := le_max_right _ _
      exact ⟨_, _, .ifFalse (hz ▸ guard) (widen_exec run le), result.widen le, by omega⟩

/-- Uniform literal and test constructors for the reifier. -/
def constant (A : Type) [Layout A] (limit n : Nat) (h : n ≤ limit + 1) :
    Scalar (ready A limit) (fun _ => n) := .lit n (fun hr => hr.literal h)

theorem oneFits (A : Type) [Layout A] (limit : Nat) :
    ∀ {W x st}, ready A limit W x st → 1 < W := fun h => h.one

/-- A branch may reduce to a constant after representing a constructor. -/
def Guard.always (A : Type) [Layout A] (limit : Nat) :
    Guard (fun _ => True) (ready A limit) where
  expr := .lit 1
  sound hr := ⟨1, by simp [evalExpr, hr.one], by simp⟩

def Guard.never (A : Type) [Layout A] (limit : Nat) :
    Guard (fun _ => False) (ready A limit) where
  expr := .lit 0
  sound hr := ⟨0, by simp [evalExpr, Nat.lt_trans Nat.zero_lt_one hr.one], by simp⟩

def Guard.neg {p : A → Prop} (test : Guard p (ready A limit)) :
    Guard (fun x => ¬ p x) (ready A limit) where
  expr := .bin .eq test.expr (.lit 0)
  sound := by
    intro W x st hr
    obtain ⟨v, h, iff⟩ := test.sound hr
    have hw := hr.one
    have hz : 0 < W := by omega
    refine ⟨if v = 0 then 1 else 0, ?_, ?_⟩
    · simp [evalExpr, h, evalBinOp, hw, hz]
    · simp [← iff]

/-- Boolean implication uses the same two operand certificates as the
other logical connectives. -/
def Guard.implies {p q : A → Prop}
    (a : Guard p (ready A limit)) (b : Guard q (ready A limit)) :
    Guard (fun x => p x → q x) (ready A limit) where
  expr := (a.neg.or b (oneFits A limit)).expr
  sound := by
    intro W x st hr
    obtain ⟨v,hv,h⟩ := (a.neg.or b (oneFits A limit)).sound hr
    exact ⟨v,hv,h.trans imp_iff_not_or.symm⟩

/-- A comparison can itself be selected by an earlier comparison. -/
def Guard.select {p q r : A → Prop} [DecidablePred p]
    (c : Guard p (ready A limit)) (a : Guard q (ready A limit))
    (b : Guard r (ready A limit)) :
    Guard (fun x => if p x then q x else r x) (ready A limit) :=
  let cap := @oneFits A _ limit
  let test := (c.and a cap).or (c.neg.and b cap) cap
  { expr := test.expr
    sound := by
      intro W x st hr
      obtain ⟨v,hv,h⟩ := test.sound hr
      refine ⟨v,hv,h.trans ?_⟩
      by_cases hc : p x <;> simp [hc] }

end MachineKit.Control
