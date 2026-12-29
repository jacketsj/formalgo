import BlockFlow.Applications.Circuit.Precision.Forward
import BlockFlow.Applications.Circuit.Reverse.Tables

/-! # Normalized differentiation routes

A positive vertex routes its normalized adjoint to its predecessors,
with signed weights. A zero vertex and a constant produce no
contribution. An addition uses complementary coefficients, a product
uses two unit coefficients, and a division uses opposite unit
coefficients. The representation retains shared predecessor indices.
-/
namespace BlockFlow.Applications.Circuit.Precision

inductive Route (J n : Nat) where
  | stop
  | input (j : Fin J)
  | pair (i j : Fin n) (left right : ℝ)

variable {J n : Nat}

namespace Route

noncomputable def tangent (g : Route J n) (x : Fin J → ℝ) (v : Vector ℝ n) : ℝ :=
  match g with
  | .stop => 0
  | .input j => x j
  | .pair i j l r => l*v[i.val]+r*v[j.val]

/-- The degree controls the total weighted mass passed to
predecessors. Each operand degree also lies below its parent degree. -/
def Fits (g : Route J n) (D : Vector Nat n) (a : Nat) : Prop :=
  match g with
  | .stop | .input _ => 1 ≤ a
  | .pair i j l r => 1 ≤ a ∧ D[i.val] ≤ a ∧ D[j.val] ≤ a ∧
      |l| *D[i.val]+|r| *D[j.val] ≤ (a : ℝ)

/-- Routes with identical topology and small differences in their
two transfer coefficients. In particular zero gates agree exactly. -/
inductive Near (δ : ℝ) : Route J n → Route J n → Prop where
  | stop : Near δ .stop .stop
  | input (j : Fin J) : Near δ (.input j) (.input j)
  | pair (i j : Fin n) (l r L R : ℝ)
      (hl : |L-l| ≤ δ) (hr : |R-r| ≤ δ) :
      Near δ (.pair i j l r) (.pair i j L R)

-- Sketch: The two predecessor terms inherit the degree bounds
-- by the triangle inequality and the weighted mass premise.
theorem tangent_bound (g : Route J n) (D : Vector Nat n) (a : Nat)
    (hf : g.Fits D a) (x : Fin J → ℝ) (v : Vector ℝ n)
    (hx : ∀ j, |x j| ≤ 1) (hv : ∀ i : Fin n, |v[i.val]| ≤ (D[i.val] : ℝ)) :
    |g.tangent x v| ≤ (a : ℝ) := by
  cases g with
  | stop => simp [tangent]
  | input j => exact (hx j).trans (by exact_mod_cast hf)
  | pair i j l r =>
    calc
      |(Route.pair i j l r : Route J n).tangent x v| ≤ |l*v[i.val]|+|r*v[j.val]| :=
        abs_add_le _ _
      _ ≤ |l| *D[i.val]+|r| *D[j.val] := by
        simp only [abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _))
      _ ≤ (a : ℝ) := hf.2.2.2

-- Sketch: A coefficient perturbation incurs at most delta times
-- each operand degree. Propagated tangent errors are controlled
-- by the same weighted degree bound as unperturbed tangents.
theorem tangent_near {g g' : Route J n} {δ T : ℝ}
    (hn : g.Near δ g') (D : Vector Nat n) (a : Nat) (hf : g'.Fits D a)
    (hδ : 0 ≤ δ) (hT : 0 ≤ T)
    (x : Fin J → ℝ) (v w : Vector ℝ n)
    (hv : ∀ i : Fin n, |v[i.val]| ≤ (D[i.val] : ℝ))
    (he : ∀ i : Fin n, |w[i.val]-v[i.val]| ≤ T*D[i.val]) :
    |g'.tangent x w-g.tangent x v| ≤ (T+2*δ)*a := by
  cases hn with
  | stop => simp [tangent]; positivity
  | input j => simp [tangent]; positivity
  | pair i j l r L R hl hr =>
    have hi : (D[i.val] : ℝ) ≤ a := by exact_mod_cast hf.2.1
    have hj : (D[j.val] : ℝ) ≤ a := by exact_mod_cast hf.2.2.1
    have hw := hf.2.2.2
    have hprop : |L| *(T*D[i.val])+|R| *(T*D[j.val]) ≤ T*a := by
      calc
        _ = T*(|L| *D[i.val]+|R| *D[j.val]) := by ring
        _ ≤ T*a := mul_le_mul_of_nonneg_left hw hT
    have hlocal : |L-l| *|v[i.val]|+|R-r| *|v[j.val]| ≤ 2*δ*a := by
      have hli := mul_le_mul hl ((hv i).trans hi) (abs_nonneg _) hδ
      have hrj := mul_le_mul hr ((hv j).trans hj) (abs_nonneg _) hδ
      linarith
    change |L*w[i.val]+R*w[j.val]-(l*v[i.val]+r*v[j.val])| ≤ _
    rw [show L*w[i.val]+R*w[j.val]-(l*v[i.val]+r*v[j.val]) =
      (L*(w[i.val]-v[i.val])+R*(w[j.val]-v[j.val]))+
        ((L-l)*v[i.val]+(R-r)*v[j.val]) by ring]
    calc
      _ ≤ |L*(w[i.val]-v[i.val])+R*(w[j.val]-v[j.val])|+
          |(L-l)*v[i.val]+(R-r)*v[j.val]| := abs_add_le _ _
      _ ≤ (|L*(w[i.val]-v[i.val])|+|R*(w[j.val]-v[j.val])|)+
          (|(L-l)*v[i.val]|+|(R-r)*v[j.val]|) := add_le_add (abs_add_le _ _) (abs_add_le _ _)
      _ ≤ T*a+2*δ*a := by
        simp only [abs_mul]
        exact add_le_add ((add_le_add
          (mul_le_mul_of_nonneg_left (he i) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (he j) (abs_nonneg _))).trans hprop) hlocal
      _ = _ := by ring

end Route

inductive Routes (J : Nat) : Nat → Type where
  | empty : Routes J 0
  | snoc {n : Nat} : Routes J n → Route J n → Routes J (n+1)

namespace Routes

noncomputable def tangents (x : Fin J → ℝ) : {n : Nat} → Routes J n → Vector ℝ n
  | _, .empty => #v[]
  | _, .snoc p g =>
    let v := tangents x p
    v.push (g.tangent x v)

def Fits : {n : Nat} → Routes J n → Vector Nat n → Prop
  | _, .empty, _ => True
  | _, .snoc (n := n) p g, D => Fits p D.pop ∧ g.Fits D.pop D[n]

inductive Near (δ : ℝ) : {n : Nat} → Routes J n → Routes J n → Prop where
  | empty : Near δ .empty .empty
  | snoc {n : Nat} {p q : Routes J n} {g g' : Route J n}
      (hp : Near δ p q) (hg : Route.Near δ g g') :
      Near δ (.snoc p g) (.snoc q g')

theorem tangent_bound (p : Routes J n) (D : Vector Nat n)
    (hf : p.Fits D) (x : Fin J → ℝ) (hx : ∀ j, |x j| ≤ 1) :
    ∀ i : Fin n, |(tangents x p)[i.val]| ≤ (D[i.val] : ℝ) := by
  induction p with
  | empty => intro i; exact i.elim0
  | @snoc n p g ih =>
    have h := ih D.pop hf.1
    intro i
    cases i using Fin.lastCases with
    | last => simpa [tangents] using g.tangent_bound D.pop D[n] hf.2 x (tangents x p) hx h
    | cast i => simpa [tangents,Vector.getElem_push_lt i.isLt] using h i

theorem tangent_near {p q : Routes J n} {δ : ℝ} (hn : p.Near δ q)
    (D : Vector Nat n) (hp : p.Fits D) (hq : q.Fits D)
    (hδ : 0 ≤ δ) (x : Fin J → ℝ) (hx : ∀ j, |x j| ≤ 1) :
    ∀ i : Fin n, |(tangents x q)[i.val]-(tangents x p)[i.val]| ≤
      (2*(n : ℝ)*δ)*D[i.val] := by
  induction hn with
  | empty => intro i; exact i.elim0
  | @snoc n p q g g' hn hg ih =>
    have hprev := ih D.pop hp.1 hq.1
    have hb := tangent_bound p D.pop hp.1 x hx
    have h := Route.tangent_near hg D.pop D[n] hq.2 hδ (by positivity)
      x (tangents x p) (tangents x q) hb hprev
    intro i
    cases i using Fin.lastCases with
    | last =>
      simp only [tangents,Fin.val_last,Vector.getElem_push_eq]
      convert h using 1 <;> push_cast <;> ring
    | cast i =>
      simp only [Fin.val_castSucc,tangents,Vector.getElem_push_lt i.isLt]
      have hpi := hprev i
      rw [Vector.getElem_pop' i.isLt] at hpi
      push_cast
      nlinarith [mul_nonneg hδ (Nat.cast_nonneg (α := ℝ) D[i.val])]

end Routes
end BlockFlow.Applications.Circuit.Precision
