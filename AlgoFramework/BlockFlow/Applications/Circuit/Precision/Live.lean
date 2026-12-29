import BlockFlow.Applications.Circuit.Precision.Accuracy
import BlockFlow.Applications.Circuit.Precision.Mass

/-! Specialize the weighted reverse mass bound to the circuit's
actual rounded pass. Every live prefix has the same public cap
of the output degree plus the cumulative transfer-rounding mass.
This is independent of the magnitude of the forward values.
-/
namespace BlockFlow.Applications.Circuit.Precision

open Gen.Curvature

variable {J n : Nat}

theorem mass_seed (D : Vector Nat n) (i : Fin n) :
    mass ((Vector.replicate n 0).set i.val 1) D = (D[i.val] : ℝ) := by
  simp only [mass,Vector.map_set,Vector.map_replicate,abs_zero,abs_one]
  exact Reverse.dot_seed _ i

theorem mass_zero (D : Vector Nat n) : mass (Vector.replicate n 0) D = 0 := by
  simp only [mass,Vector.map_replicate,abs_zero]
  exact Reverse.dot_zero _

namespace Routes

theorem TraceMass.head (p : Routes J n) (D : Vector Nat n) (a : Vector ℝ n)
    (b : Vector ℝ J) (round : ℝ → ℝ) (M : ℝ) (h : TraceMass round M p D a b) :
    mass a D+mass b (ones J) ≤ M := by
  cases p with
  | empty => exact h
  | snoc p g => exact h.1

theorem TraceMass.final (p : Routes J n) (D : Vector Nat n) (a : Vector ℝ n)
    (b : Vector ℝ J) (round : ℝ → ℝ) (M : ℝ) (h : TraceMass round M p D a b) :
    mass (backward round p a b) (ones J) ≤ M := by
  induction p generalizing b with
  | empty =>
    change mass b (ones J) ≤ M
    have hh := h.head
    linarith [mass_nonneg a D]
  | snoc p g ih => exact ih _ _ _ h.2

theorem TraceMass.adjoint (p : Routes J n) (D : Vector Nat n) (a : Vector ℝ n)
    (b : Vector ℝ J) (round : ℝ → ℝ) (M : ℝ) (h : TraceMass round M p D a b)
    (hD : ∀ i : Fin n, 1 ≤ D[i.val]) (i : Fin n) :
    |a[i.val]| ≤ M := by
  apply (abs_le_mass a D hD i).trans
  linarith [h.head,mass_nonneg b (ones J)]

theorem TraceMass.gradient (p : Routes J n) (D : Vector Nat n) (a : Vector ℝ n)
    (b : Vector ℝ J) (round : ℝ → ℝ) (M : ℝ) (h : TraceMass round M p D a b)
    (j : Fin J) :
    |b[j.val]| ≤ M := by
  apply (abs_le_mass b (ones J) (fun i => by simp [ones]) j).trans
  linarith [h.head,mass_nonneg a D]

end Routes

theorem normalized_trace (c : Circuit J) (x : Fin J → ℝ)
    (hs : c.SafeAtZero) (hx : x ∈ posOrthant)
    (Q : Nat) (hQ : 1 ≤ Q) (hdegree : ∀ i : Fin c.size, c.dag.degrees[i.val] ≤ Q)
    (round split transfer : ℝ → ℝ) {η δ ε : ℝ}
    (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hr : Rounds η round) (hsp : Split δ split) (ht : AbsRounds ε transfer) :
    Routes.TraceMass transfer ((c.formalDegree : ℝ)+2*(c.size : ℝ)*ε*Q)
      (routes split c.dag (forward round x c.dag)) c.dag.degrees
      ((Vector.replicate c.size 0).set c.out.val 1) (Vector.replicate J 0) := by
  have hrel := forward_rel c.dag x round hη hr hs (fun i => (hx i).le)
  have hf := routes_fit c.dag _ (fun i => (hrel i).approx_nonneg) split hsp
  have h := Routes.trace_mass _ c.dag.degrees hf Q hQ hdegree transfer hε ht
    ((Vector.replicate c.size 0).set c.out.val 1) (Vector.replicate J 0)
  rw [mass_seed,mass_zero,add_zero] at h
  exact h

theorem normalized_abs (c : Circuit J) (x : Fin J → ℝ)
    (hs : c.SafeAtZero) (hx : x ∈ posOrthant)
    (Q : Nat) (hQ : 1 ≤ Q) (hdegree : ∀ i : Fin c.size, c.dag.degrees[i.val] ≤ Q)
    (round split transfer : ℝ → ℝ) {η δ ε : ℝ}
    (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hr : Rounds η round) (hsp : Split δ split) (ht : AbsRounds ε transfer)
    (j : Fin J) :
    |(normalized c x round split transfer)[j.val]| ≤
      (c.formalDegree : ℝ)+2*(c.size : ℝ)*ε*Q := by
  have h := normalized_trace c x hs hx Q hQ hdegree round split transfer hη hε hr hsp ht
  exact (abs_le_mass _ (ones J) (fun i => by simp [ones]) j).trans h.final

end BlockFlow.Applications.Circuit.Precision
