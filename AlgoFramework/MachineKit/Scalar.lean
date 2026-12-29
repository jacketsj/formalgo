import MachineKit.Control

/-! Scalar expression compilation with local proofs of exact evaluation. -/

namespace MachineKit.Control
open Formalgo.Lib.IR

variable {A : Type} {R : Rep A}

/-- An expression that computes a natural-valued observation of the represented state. -/
structure Scalar (R : Rep A) (f : A → Nat) where
  expr : Expr
  sound : ∀ {W x st}, R W x st → evalExpr W st.env expr = some (f x)

namespace Scalar

variable {f g : A → Nat}

def lit (n : Nat) (bound : ∀ {W x st}, R W x st → n < W) :
    Scalar R (fun _ => n) where
  expr := .lit n
  sound hr := by simp [evalExpr, bound hr]

def var (v : Var) (agreement : ∀ {W x st}, R W x st → st.env v = f x)
    (bound : ∀ {W x st}, R W x st → f x < W) : Scalar R f where
  expr := .var v
  sound hr := by simp [evalExpr, agreement hr, bound hr]

theorem bound (a : Scalar R f) {W x st} (hr : R W x st) : f x < W :=
  evalExpr_lt (a.sound hr)

def weaken {S : Rep A} (a : Scalar R f)
    (h : ∀ {W x st}, S W x st → R W x st) : Scalar S f where
  expr := a.expr
  sound hr := a.sound (h hr)

def add (a : Scalar R f) (b : Scalar R g)
    (cap : ∀ {W x st}, R W x st → f x + g x < W) :
    Scalar R (fun x => f x + g x) where
  expr := .bin .add a.expr b.expr
  sound hr := by simp [evalExpr, evalBinOp, a.sound hr, b.sound hr, cap hr]

def mul (a : Scalar R f) (b : Scalar R g)
    (cap : ∀ {W x st}, R W x st → f x * g x < W) :
    Scalar R (fun x => f x * g x) where
  expr := .bin .mul a.expr b.expr
  sound hr := by simp [evalExpr, evalBinOp, a.sound hr, b.sound hr, cap hr]

/-- Use the primitive subtraction when the representation guarantees no underflow. -/
def subOfLe (a : Scalar R f) (b : Scalar R g)
    (le : ∀ {W x st}, R W x st → g x ≤ f x) :
    Scalar R (fun x => f x - g x) where
  expr := .bin .sub a.expr b.expr
  sound hr := by simp [evalExpr, evalBinOp, a.sound hr, b.sound hr, a.bound hr, le hr]

def div (a : Scalar R f) (b : Scalar R g) : Scalar R (fun x => f x / g x) where
  expr := .bin .div a.expr b.expr
  sound hr := by simp [evalExpr, evalBinOp, a.sound hr, b.sound hr, a.bound hr]

def mod (a : Scalar R f) (b : Scalar R g) : Scalar R (fun x => f x % g x) :=
  let p := (a.div b).mul b (fun hr => (Nat.div_mul_le_self _ _).trans_lt (a.bound hr))
  let r := a.subOfLe p (fun _ => Nat.div_mul_le_self _ _)
  ⟨r.expr, fun hr => by simpa [Nat.mod_eq_sub_div_mul] using r.sound hr⟩

def guard (a : Scalar R f) : Guard (fun x => f x ≠ 0) R where
  expr := a.expr
  sound hr := ⟨_, a.sound hr, Iff.rfl⟩

def lt (a : Scalar R f) (b : Scalar R g)
    (cap : ∀ {W x st}, R W x st → 1 < W) : Guard (fun x => f x < g x) R where
  expr := .bin .less a.expr b.expr
  sound := by
    intro W x st hr
    refine ⟨if f x < g x then 1 else 0, ?_, ?_⟩
    · simp [evalExpr, evalBinOp, a.sound hr, b.sound hr, cap hr]
    · by_cases h : f x < g x <;> simp [h]

def eq (a : Scalar R f) (b : Scalar R g)
    (cap : ∀ {W x st}, R W x st → 1 < W) : Guard (fun x => f x = g x) R where
  expr := .bin .eq a.expr b.expr
  sound := by
    intro W x st hr
    refine ⟨if f x = g x then 1 else 0, ?_, ?_⟩
    · simp [evalExpr, evalBinOp, a.sound hr, b.sound hr, cap hr]
    · by_cases h : f x = g x <;> simp [h]

def le (a : Scalar R f) (b : Scalar R g)
    (cap : ∀ {W x st}, R W x st → 1 < W) : Guard (fun x => f x ≤ g x) R where
  expr := .bin .le a.expr b.expr
  sound := by
    intro W x st hr
    refine ⟨if f x ≤ g x then 1 else 0, ?_, ?_⟩
    · simp [evalExpr, evalBinOp, a.sound hr, b.sound hr, cap hr]
    · by_cases h : f x ≤ g x <;> simp [h]

def ne (a : Scalar R f) (b : Scalar R g)
    (cap : ∀ {W x st}, R W x st → 1 < W) : Guard (fun x => f x ≠ g x) R where
  expr := .bin .ne a.expr b.expr
  sound := by
    intro W x st hr
    refine ⟨if f x ≠ g x then 1 else 0, ?_, ?_⟩
    · simp [evalExpr, evalBinOp, a.sound hr, b.sound hr, cap hr]
    · by_cases h : f x = g x <;> simp [h]

end Scalar

namespace Guard

variable {p q : A → Prop}

def weaken {S : Rep A} (a : Guard p R)
    (h : ∀ {W x st}, S W x st → R W x st) : Guard p S where
  expr := a.expr
  sound hr := a.sound (h hr)

def and (a : Guard p R) (b : Guard q R)
    (cap : ∀ {W x st}, R W x st → 1 < W) : Guard (fun x => p x ∧ q x) R where
  expr := .bin .and a.expr b.expr
  sound := by
    intro W x st hr
    obtain ⟨u, hu, hp⟩ := a.sound hr
    obtain ⟨v, hv, hq⟩ := b.sound hr
    refine ⟨if u ≠ 0 ∧ v ≠ 0 then 1 else 0, ?_, ?_⟩
    · simp [evalExpr, evalBinOp, hu, hv, cap hr]
    · by_cases h : u ≠ 0 ∧ v ≠ 0 <;> simp [h, ← hp, ← hq]

def or (a : Guard p R) (b : Guard q R)
    (cap : ∀ {W x st}, R W x st → 1 < W) : Guard (fun x => p x ∨ q x) R where
  expr := .bin .or a.expr b.expr
  sound := by
    intro W x st hr
    obtain ⟨u, hu, hp⟩ := a.sound hr
    obtain ⟨v, hv, hq⟩ := b.sound hr
    refine ⟨if u ≠ 0 ∨ v ≠ 0 then 1 else 0, ?_, ?_⟩
    · simp [evalExpr, evalBinOp, hu, hv, cap hr]
    · by_cases h : u ≠ 0 ∨ v ≠ 0 <;> simp [h, ← hp, ← hq]

/-- Select between two scalar observations using complementary zero-one masks. -/
def choose [DecidablePred p] (c : Guard p R) {f g : A → Nat}
    (a : Scalar R f) (b : Scalar R g)
    (cap : ∀ {W x st}, R W x st → 1 < W) :
    Scalar R (fun x => if p x then f x else g x) where
  expr := .bin .add
    (.bin .mul (.bin .ne c.expr (.lit 0)) a.expr)
    (.bin .mul (.bin .eq c.expr (.lit 0)) b.expr)
  sound := by
    intro W x st hr
    obtain ⟨v, hv, hp⟩ := c.sound hr
    have hw := cap hr
    have hzero : 0 < W := by omega
    by_cases h : p x
    · have hne := hp.mpr h
      simp [evalExpr, evalBinOp, hv, hzero, hw, a.sound hr, b.sound hr,
        a.bound hr, hne, h]
    · have heq : v = 0 := by
        by_contra hne
        exact h (hp.mp hne)
      simp [evalExpr, evalBinOp, hv, hzero, hw, a.sound hr, b.sound hr,
        b.bound hr, heq, h]

end Guard

namespace Scalar

variable {f g : A → Nat}

def min (a : Scalar R f) (b : Scalar R g)
    (cap : ∀ {W x st}, R W x st → 1 < W) : Scalar R (fun x => min (f x) (g x)) :=
  let c := (a.le b cap).choose a b cap
  ⟨c.expr, fun hr => by simpa [Nat.min_def] using c.sound hr⟩

def max (a : Scalar R f) (b : Scalar R g)
    (cap : ∀ {W x st}, R W x st → 1 < W) : Scalar R (fun x => max (f x) (g x)) :=
  let c := (a.le b cap).choose b a cap
  ⟨c.expr, fun hr => by simpa [Nat.max_def] using c.sound hr⟩

/-- Total natural monus, including the case where the right operand exceeds the left. -/
def sub (a : Scalar R f) (b : Scalar R g)
    (cap : ∀ {W x st}, R W x st → 1 < W) : Scalar R (fun x => f x - g x) :=
  let c := a.subOfLe (a.min b cap) (fun _ => min_le_left _ _)
  ⟨c.expr, by
    intro W x st hr
    have heq : f x - Nat.min (f x) (g x) = f x - g x := by
      by_cases h : f x ≤ g x
      · simp [h, Nat.sub_eq_zero_of_le h]
      · simp [Nat.min_def, h]
    simpa [heq] using c.sound hr⟩

end Scalar
end MachineKit.Control
