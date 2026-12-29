import BlockFlow.Applications.Circuit.Precision.Backward

/-! # Absolute memory bounds in the rounded reverse traversal

Charge each live adjoint by its vertex's formal degree. Exact
complementary splitting does not increase this weighted absolute
mass. An absolute transfer error ε can increase it by at most
ε times the recipient degree, so each visited vertex increases
the total by at most 2εQ, where Q bounds all degrees.
-/
namespace BlockFlow.Applications.Circuit.Precision

variable {J n : Nat}

noncomputable def mass (a : Vector ℝ n) (D : Vector Nat n) : ℝ :=
  Reverse.dot (a.map abs) (fun i => D[i.val])

def ones (n : Nat) : Vector Nat n := Vector.replicate n 1

theorem mass_nonneg (a : Vector ℝ n) (D : Vector Nat n) : 0 ≤ mass a D := by
  simp only [mass,Reverse.dot,Vector.getElem_map]
  exact Finset.sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))

theorem abs_le_mass (a : Vector ℝ n) (D : Vector Nat n)
    (hD : ∀ i : Fin n, 1 ≤ D[i.val]) (i : Fin n) : |a[i.val]| ≤ mass a D := by
  unfold mass Reverse.dot
  simp only [Vector.getElem_map]
  have he := Finset.single_le_sum (f := fun i : Fin n => |a[i.val]| *(D[i.val] : ℝ))
    (fun j _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) (Finset.mem_univ i)
  exact (by
    have h := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ D[i.val] by exact_mod_cast hD i)
      (abs_nonneg a[i.val])
    simpa only [mul_one] using h : |a[i.val]| ≤ |a[i.val]| *D[i.val]).trans he

theorem bump_mass (a : Vector ℝ n) (D : Vector Nat n) (i : Fin n) (z : ℝ) :
    mass (Route.bump a i z) D ≤ mass a D+|z| *D[i.val] := by
  simp only [mass,Route.bump,Vector.map_set,Reverse.dot_set,Vector.getElem_map]
  have h := abs_add_le a[i.val] z
  have hm := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) D[i.val])
  linarith only [hm]

theorem mass_pop (a : Vector ℝ (n+1)) (D : Vector Nat (n+1)) :
    mass a D = mass a.pop D.pop+|a[n]| *D[n] := by
  unfold mass
  rw [Reverse.dot_pop]
  simp only [Vector.getElem_map,Fin.val_last,Vector.map_pop]
  congr 2
  funext i
  exact_mod_cast (Vector.getElem_pop' (xs := D) i.isLt).symm

theorem rounded_abs (round : ℝ → ℝ) (ε : ℝ) (hr : AbsRounds ε round) (x : ℝ) :
    |round x| ≤ |x|+ε := by
  calc
    |round x| = |x+(round x-x)| := by ring_nf
    _ ≤ |x|+|round x-x| := abs_add_le _ _
    _ ≤ _ := add_le_add le_rfl (hr x)

namespace Route

-- Sketch: The weighted triangle inequality bounds each updated
-- adjoint. The two exact coefficient contributions consume at
-- most the current vertex's degree-weighted absolute mass.
theorem back_mass (g : Route J n) (round : ℝ → ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (hr : AbsRounds ε round) (D : Vector Nat n) (a : Nat)
    (Q : Nat) (hQ : 1 ≤ Q) (hD : ∀ i : Fin n, D[i.val] ≤ Q)
    (hf : g.Fits D a)
    (u : Vector ℝ n) (v : Vector ℝ J) (t : ℝ) :
    let z := g.back round u v t
    mass z.1 D+mass z.2 (ones J) ≤
      mass u D+mass v (ones J)+|t| *a+2*ε*Q := by
  cases g with
  | stop =>
    simp only [back]
    have ht : 0 ≤ |t| *(a : ℝ) := by positivity
    have hq : 0 ≤ 2*ε*(Q : ℝ) := by positivity
    linarith
  | input j =>
    have hb := bump_mass v (ones J) j (round t)
    simp only [ones,Vector.getElem_replicate,Nat.cast_one,mul_one] at hb
    have hround := rounded_abs round ε hr t
    have hax : (1 : ℝ) ≤ a := by exact_mod_cast hf
    have hqx : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    have hm := mul_le_mul_of_nonneg_left hax (abs_nonneg t)
    have hm' := mul_le_mul_of_nonneg_left hqx hε
    simp only [back,ones]
    nlinarith only [hb,hround,hm,hm',hε]
  | pair i j l r =>
    have hb1 := bump_mass u D i (round (t*l))
    have hb2 := bump_mass (bump u i (round (t*l))) D j (round (t*r))
    have h1 := mul_le_mul_of_nonneg_right (rounded_abs round ε hr (t*l)) (Nat.cast_nonneg (α := ℝ) D[i.val])
    have h2 := mul_le_mul_of_nonneg_right (rounded_abs round ε hr (t*r)) (Nat.cast_nonneg (α := ℝ) D[j.val])
    simp only [abs_mul] at h1 h2
    have hw := mul_le_mul_of_nonneg_left hf.2.2.2 (abs_nonneg t)
    have hi := mul_le_mul_of_nonneg_left (show (D[i.val] : ℝ) ≤ Q by exact_mod_cast hD i) hε
    have hj := mul_le_mul_of_nonneg_left (show (D[j.val] : ℝ) ≤ Q by exact_mod_cast hD j) hε
    simp only [back]
    nlinarith only [hb1,hb2,h1,h2,hw,hi,hj]

end Route

namespace Routes

/-- Every live prefix's adjoints and accumulated gradient stay
within a common weighted absolute-mass cap. -/
def TraceMass (round : ℝ → ℝ) (M : ℝ) :
    {n : Nat} → Routes J n → Vector Nat n → Vector ℝ n → Vector ℝ J → Prop
  | _, .empty, D, a, b => mass a D+mass b (ones J) ≤ M
  | _, .snoc (n := n) p g, D, a, b =>
    mass a D+mass b (ones J) ≤ M ∧
      let z := g.back round a.pop b a[n]
      TraceMass round M p D.pop z.1 z.2

theorem trace_mono (p : Routes J n) (D : Vector Nat n) (a : Vector ℝ n)
    (b : Vector ℝ J) (round : ℝ → ℝ) {M K : ℝ}
    (h : TraceMass round M p D a b) (hk : M ≤ K) :
    TraceMass round K p D a b := by
  induction p generalizing b with
  | empty => exact h.trans hk
  | snoc p g ih => exact ⟨h.1.trans hk,ih _ _ _ h.2⟩

-- Sketch: The next state's prefix mass is at most the previous
-- live mass plus two rounded transfers' error allowance. Charge
-- this increment and apply the induction to the smaller prefix.
theorem trace_mass (p : Routes J n) (D : Vector Nat n) (hf : p.Fits D)
    (Q : Nat) (hQ : 1 ≤ Q) (hD : ∀ i : Fin n, D[i.val] ≤ Q)
    (round : ℝ → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hr : AbsRounds ε round)
    (a : Vector ℝ n) (b : Vector ℝ J) :
    TraceMass round (mass a D+mass b (ones J)+2*n*ε*Q) p D a b := by
  induction p generalizing b with
  | empty => simp [TraceMass]
  | @snoc n p g ih =>
    let z := g.back round a.pop b a[n]
    have hD' : ∀ i : Fin n, D.pop[i.val] ≤ Q := by
      intro i
      exact (Vector.getElem_pop (xs := D) (i := i.val) (by omega)) ▸ hD i.castSucc
    have hb := g.back_mass round ε hε hr D.pop D[n] Q hQ hD' hf.2 a.pop b a[n]
    have hb' : mass z.1 D.pop+mass z.2 (ones J) ≤ mass a D+mass b (ones J)+2*ε*Q := by
      change mass z.1 D.pop+mass z.2 (ones J) ≤ _ at hb
      calc
        _ ≤ mass a.pop D.pop+mass b (ones J)+|a[n]| *(D[n] : ℝ)+2*ε*Q := hb
        _ = _ := by rw [mass_pop a D]; ring
    have hp := ih D.pop hf.1 hD' z.1 z.2
    refine ⟨?_,?_⟩
    · have hn : 0 ≤ 2*((n+1 : Nat) : ℝ)*ε*Q := by positivity
      linarith
    · apply trace_mono p D.pop z.1 z.2 round hp
      push_cast
      nlinarith only [hb']

end Routes
end BlockFlow.Applications.Circuit.Precision
