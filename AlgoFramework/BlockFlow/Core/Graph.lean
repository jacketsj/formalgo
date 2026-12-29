import Mathlib

/-!
# Directed multigraphs with indexed vertices and edges (PLAN §2)

Vertices are `Fin n`, edges `Fin m`. Parallel edges and loops are allowed.
The incidence convention follows the paper: `∂` has `−1` at the tail and
`+1` at the head of every edge, so `∂ᵀ f` is the vector of net inflows.

Frozen (manager-written). Lemma proofs are task `C0`.
-/

namespace BlockFlow

/-- A directed multigraph on `Fin n` with edges `Fin m`. -/
structure Digraph (n m : ℕ) where
  tail : Fin m → Fin n
  head : Fin m → Fin n

namespace Digraph

variable {n m : ℕ} (G : Digraph n m)

/-- Net inflow `(∂ᵀ f)_v`: flow on edges entering `v` minus flow on edges leaving `v`.
A loop contributes zero. -/
def inflow {R : Type*} [AddCommGroup R] (f : Fin m → R) (v : Fin n) : R :=
  ∑ e, ((if G.head e = v then f e else 0) - (if G.tail e = v then f e else 0))

/-- Edge differences `(∂ p)_e = p(head e) − p(tail e)` of vertex prices. -/
def grad {R : Type*} [AddCommGroup R] (p : Fin n → R) (e : Fin m) : R :=
  p (G.head e) - p (G.tail e)

/-- `e` crosses the vertex set `S`: exactly one endpoint lies in `S`. -/
def Crosses (S : Finset (Fin n)) (e : Fin m) : Prop :=
  (G.tail e ∈ S ∧ G.head e ∉ S) ∨ (G.tail e ∉ S ∧ G.head e ∈ S)

instance (S : Finset (Fin n)) (e : Fin m) : Decidable (G.Crosses S e) := by
  unfold Crosses; infer_instance

/-- Undirected boundary weight `w(∂S)`. -/
def boundary (w : Fin m → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ e, if G.Crosses S e then w e else 0

/-- Undirected adjacency, ignoring orientation. -/
def Adj (u v : Fin n) : Prop :=
  ∃ e, (G.tail e = u ∧ G.head e = v) ∨ (G.tail e = v ∧ G.head e = u)

/-- Undirected connectivity of the whole vertex set. -/
def Connected : Prop :=
  ∀ u v : Fin n, Relation.ReflTransGen G.Adj u v

/-- The pairing identity `⟨p, ∂ᵀ f⟩ = ⟨∂ p, f⟩`. -/
theorem sum_mul_inflow {R : Type*} [CommRing R] (p : Fin n → R) (f : Fin m → R) :
    ∑ v, p v * G.inflow f v = ∑ e, G.grad p e * f e := by
  unfold Digraph.inflow Digraph.grad
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  have hhead : ∑ v : Fin n, p v * (if G.head e = v then f e else 0) = p (G.head e) * f e := by
    rw [Finset.sum_eq_single (G.head e)]
    · simp
    · intro b _ hb
      simp [show G.head e ≠ b from fun h => hb h.symm]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have htail : ∑ v : Fin n, p v * (if G.tail e = v then f e else 0) = p (G.tail e) * f e := by
    rw [Finset.sum_eq_single (G.tail e)]
    · simp
    · intro b _ hb
      simp [show G.tail e ≠ b from fun h => hb h.symm]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hsplit : ∑ v : Fin n,
      p v * ((if G.head e = v then f e else 0) - (if G.tail e = v then f e else 0))
      = (∑ v : Fin n, p v * (if G.head e = v then f e else 0)) -
        ∑ v : Fin n, p v * (if G.tail e = v then f e else 0) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hsplit, hhead, htail]
  ring

/-- Total net inflow is zero. -/
theorem sum_inflow {R : Type*} [AddCommGroup R] (f : Fin m → R) :
    ∑ v, G.inflow f v = 0 := by
  unfold Digraph.inflow
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  rw [Finset.sum_sub_distrib]
  simp

theorem inflow_add {R : Type*} [AddCommGroup R] (f g : Fin m → R) (v : Fin n) :
    G.inflow (f + g) v = G.inflow f v + G.inflow g v := by
  unfold Digraph.inflow
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Pi.add_apply]
  split_ifs <;> simp <;> abel

theorem inflow_smul {R : Type*} [CommRing R] (a : R) (f : Fin m → R) (v : Fin n) :
    G.inflow (a • f) v = a * G.inflow f v := by
  unfold Digraph.inflow
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

end Digraph

end BlockFlow
