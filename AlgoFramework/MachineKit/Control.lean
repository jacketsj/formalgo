import Engine.Kernel
import Formalgo.Lib.IR.Specification

/-!
# Compositional lowering of metered kernels

A representation relates an abstract value to an IR state at a given word cap.
Local simulations compose across sequence, choice and iteration. Each composition
preserves an execution bound linear in the kernel's own step count.
-/

namespace MachineKit.Control
open Engine Formalgo.Lib.IR

/-- The representation may constrain registers, heap, streams and the word cap. -/
abbrev Rep (A : Type) := Nat → A → State → Prop

/-- A statement with a local simulation and a uniform cost factor. -/
structure Code {A B : Type} (p : Kernel A B) (R : Rep A) (S : Rep B) where
  stmt : Stmt
  formed : stmt.wfCalls []
  factor : Nat
  sound : ∀ {W x y k st}, p.run x y k → R W x st →
    ∃ st' steps, Exec [] W stmt st st' steps ∧ S W y st' ∧ steps ≤ factor * k

/-- A pure IR test that decides the abstract guard on represented states. -/
structure Guard {A : Type} (g : A → Prop) (R : Rep A) where
  expr : Expr
  sound : ∀ {W x st}, R W x st →
    ∃ v, evalExpr W st.env expr = some v ∧ (v ≠ 0 ↔ g x)

abbrev assuming {A : Type} (R : Rep A) (P : A → Prop) : Rep A :=
  fun W x st => R W x st ∧ P x

namespace Code
variable {A B C : Type} {p : Kernel A B} {q : Kernel B C}
  {R : Rep A} {S : Rep B} {T : Rep C}

/-- Supply the implementation of a single abstract action. -/
def act (f : A → B) (stmt : Stmt) (formed : stmt.wfCalls []) (factor : Nat)
    (sim : ∀ {W x st}, R W x st →
      ∃ st' steps, Exec [] W stmt st st' steps ∧ S W (f x) st' ∧ steps ≤ factor) :
    Code (Kernel.act f) R S where
  stmt := stmt
  formed := formed
  factor := factor
  sound := by
    intro W x y k st h hr
    change y = f x ∧ k = 1 at h
    obtain ⟨rfl, rfl⟩ := h
    simpa only [Nat.mul_one] using sim hr

/-- Sequential composition uses the shared intermediate representation. -/
def thenDo (c : Code p R S) (d : Code q S T) : Code (p.thenDo q) R T where
  stmt := .seq c.stmt d.stmt
  formed := ⟨c.formed, d.formed⟩
  factor := max c.factor d.factor
  sound := by
    intro W x z k st h hr
    obtain ⟨y, i, j, hp, hq, rfl⟩ := h
    obtain ⟨mid, m, hm, hs, hmc⟩ := c.sound hp hr
    obtain ⟨last, n, hn, ht, hnd⟩ := d.sound hq hs
    refine ⟨last, m + n, Exec.seq hm hn, ht, ?_⟩
    rw [Nat.mul_add]
    exact Nat.add_le_add
      (hmc.trans (Nat.mul_le_mul_right i (le_max_left _ _)))
      (hnd.trans (Nat.mul_le_mul_right j (le_max_right _ _)))

/-- Choice passes the guard fact to the implementation of the selected branch. -/
def branch {g : A → Prop} {q : Kernel A B} (guard : Guard g R)
    (c : Code p (assuming R g) S) (d : Code q (assuming R (fun x => ¬ g x)) S) :
    Code (Kernel.branch g p q) R S where
  stmt := .ifThenElse guard.expr c.stmt d.stmt
  formed := ⟨c.formed, d.formed⟩
  factor := max 1 (max c.factor d.factor)
  sound := by
    intro W x y k st h hr
    obtain ⟨v, he, hg⟩ := guard.sound hr
    have hcost : 1 ≤ max 1 (max c.factor d.factor) := le_max_left _ _
    rcases h with ⟨ht, i, hp, rfl⟩ | ⟨hf, i, hq, rfl⟩
    · obtain ⟨last, m, hm, hs, hmc⟩ := c.sound hp ⟨hr, ht⟩
      refine ⟨last, m + 1, Exec.ifTrue he (hg.mpr ht) hm, hs, ?_⟩
      have hc : c.factor ≤ max 1 (max c.factor d.factor) :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hmul := hmc.trans (Nat.mul_le_mul_right i hc)
      rw [Nat.mul_add, Nat.mul_one]
      omega
    · have hv : v = 0 := by
        by_contra hz
        exact hf (hg.mp hz)
      obtain ⟨last, m, hm, hs, hmd⟩ := d.sound hq ⟨hr, hf⟩
      refine ⟨last, m + 1, Exec.ifFalse (hv ▸ he) hm, hs, ?_⟩
      have hd : d.factor ≤ max 1 (max c.factor d.factor) :=
        (le_max_right _ _).trans (le_max_right _ _)
      have hmul := hmd.trans (Nat.mul_le_mul_right i hd)
      rw [Nat.mul_add, Nat.mul_one]
      omega

/-- Iteration maintains the representation and returns the final false guard. -/
def loop {g : A → Prop} {body : Kernel A A} (guard : Guard g R)
    (c : Code body (assuming R g) R) :
    Code (Kernel.loop g body) R (assuming R (fun x => ¬ g x)) where
  stmt := .whileLoop guard.expr c.stmt
  formed := c.formed
  factor := max 1 c.factor
  sound := by
    intro W x y k st h hr
    change Kernel.Repeat g body x y k at h
    have hcost : 1 ≤ max 1 c.factor := le_max_left _ _
    have hc : c.factor ≤ max 1 c.factor := le_max_right _ _
    induction h generalizing st with
    | stop hf =>
      obtain ⟨v, he, hg⟩ := guard.sound hr
      have hv : v = 0 := by
        by_contra hz
        exact hf (hg.mp hz)
      exact ⟨st, 1, Exec.whileFalse (hv ▸ he), ⟨hr, hf⟩, by simp [hcost]⟩
    | @step x y z i j ht hb htail ih =>
      obtain ⟨v, he, hg⟩ := guard.sound hr
      obtain ⟨mid, m, hm, hs, hmc⟩ := c.sound hb ⟨hr, ht⟩
      obtain ⟨last, n, hn, hfinal, hnd⟩ := ih hs
      refine ⟨last, 1 + m + n, Exec.whileTrue he (hg.mpr ht) hm hn, hfinal, ?_⟩
      have hmul := hmc.trans (Nat.mul_le_mul_right i hc)
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega

/-- Strengthen the precondition and weaken the postcondition. -/
def consequence {R' : Rep A} {S' : Rep B} (c : Code p R S)
    (pre : ∀ {W x st}, R' W x st → R W x st)
    (post : ∀ {W y st}, S W y st → S' W y st) : Code p R' S' where
  stmt := c.stmt
  formed := c.formed
  factor := c.factor
  sound := by
    intro W x y k st h hr
    obtain ⟨last, m, hm, hs, hcost⟩ := c.sound h (pre hr)
    exact ⟨last, m, hm, post hs, hcost⟩

/-- Transfer an implementation along equality of the kernel's metered runs. -/
def equiv {q : Kernel A B} (c : Code p R S)
    (h : ∀ x y k, q.run x y k ↔ p.run x y k) : Code q R S where
  stmt := c.stmt
  formed := c.formed
  factor := c.factor
  sound := fun hp hr => c.sound ((h _ _ _).mp hp) hr

end Code
end MachineKit.Control
