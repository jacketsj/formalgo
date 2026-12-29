import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel

open scoped BigOperators

/-! Additive accounting for the endpoints of finitely many directed edges. -/
namespace Engine

structure Incidence (V E : Type*) where
  src : E → V
  dst : E → V

namespace Incidence

variable {V E R : Type*} [DecidableEq V] [AddCommGroup R]

/-- A signed quantity at the source and its opposite at the destination. -/
def transfer (u v : V) (q : R) (i : V) : R :=
  (if u = i then q else 0) - (if v = i then q else 0)

/-- The net quantity at each vertex. -/
def net [Fintype E] (g : Incidence V E) (x : E → R) (i : V) : R :=
  ∑ e, transfer (g.src e) (g.dst e) (x e) i

@[simp] theorem transfer_self (u : V) (q : R) (i : V) :
    transfer u u q i = 0 := by simp [transfer]

theorem transfer_reverse (u v : V) (q : R) (i : V) :
    transfer v u q i = -transfer u v q i := by
  unfold transfer
  abel

theorem transfer_trans (u v w : V) (q : R) (i : V) :
    transfer u v q i + transfer v w q i = transfer u w q i := by
  unfold transfer
  abel

@[simp] theorem transfer_zero (u v : V) (i : V) :
    transfer u v (0 : R) i = 0 := by simp [transfer]

theorem transfer_add (u v : V) (q r : R) (i : V) :
    transfer u v (q + r) i = transfer u v q i + transfer u v r i := by
  unfold transfer
  split <;> split <;> abel

theorem transfer_sub (u v : V) (q r : R) (i : V) :
    transfer u v (q - r) i = transfer u v q i - transfer u v r i := by
  unfold transfer
  split <;> split <;> abel

variable [Fintype E] (g : Incidence V E)

@[simp] theorem net_zero (i : V) : g.net (fun _ => (0 : R)) i = 0 := by simp [net]

theorem net_add (x y : E → R) (i : V) :
    g.net (fun e => x e + y e) i = g.net x i + g.net y i := by
  simp only [net, transfer_add, Finset.sum_add_distrib]

theorem net_sub (x y : E → R) (i : V) :
    g.net (fun e => x e - y e) i = g.net x i - g.net y i := by
  simp only [net, transfer_sub, Finset.sum_sub_distrib]

theorem net_update [DecidableEq E] (x : E → R) (e : E) (q : R) (i : V) :
    g.net (Function.update x e q) i =
      g.net x i + transfer (g.src e) (g.dst e) (q - x e) i := by
  have h : Function.update x e q = fun j => x j + (if j = e then q - x e else 0) := by
    funext j
    by_cases he : j = e
    · subst j
      simp
    · simp [he]
  rw [h, net_add]
  congr 1
  simp only [net]
  have hterm (j : E) :
      transfer (g.src j) (g.dst j) (if j = e then q - x e else 0) i =
        if j = e then transfer (g.src j) (g.dst j) (q - x e) i else 0 := by
    by_cases hj : j = e <;> simp [hj]
  simp [hterm]

theorem sum_transfer (s : Finset V) (u v : V) (q : R) :
    ∑ i ∈ s, transfer u v q i =
      (if u ∈ s then q else 0) - (if v ∈ s then q else 0) := by
  simp [transfer, Finset.sum_sub_distrib]

theorem sum_net (x : E → R) (s : Finset V) :
    ∑ i ∈ s, g.net x i =
      ∑ e, ((if g.src e ∈ s then x e else 0) - (if g.dst e ∈ s then x e else 0)) := by
  unfold net
  rw [Finset.sum_comm]
  simp_rw [sum_transfer]

theorem sum_net_univ [Fintype V] (x : E → R) :
    ∑ i, g.net x i = 0 := by
  rw [sum_net]
  simp

end Incidence
end Engine

