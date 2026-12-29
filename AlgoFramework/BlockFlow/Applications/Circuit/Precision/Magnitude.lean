import BlockFlow.Applications.Circuit.Precision.Forward

/-! # Bounds on logarithmic magnitudes

The magnitude of every positive vertex is controlled by its formal
degree and the number of preceding vertices. Addition uses one
extra unit of log-magnitude; multiplication and safe division add
the predecessor log-magnitudes. The estimates also allow zero
vertices, whose support is preserved by the forward computation.
-/
namespace BlockFlow.Applications.Circuit.Precision

def Mag (B x : ℝ) : Prop := x = 0 ∨ Rel B 1 x

namespace Mag

variable {B C x y : ℝ}

theorem nonneg (h : Mag B x) : 0 ≤ x := by
  rcases h with rfl | h
  · exact le_rfl
  · exact h.approx_nonneg

theorem rel (h : Mag B x) (hx : x ≠ 0) : Rel B 1 x :=
  h.resolve_left hx

theorem mono (h : Mag B x) (hBC : B ≤ C) : Mag C x :=
  h.imp id (fun hr => hr.mono hBC)

theorem mul (h : Mag B x) (h' : Mag C y) : Mag (B+C) (x*y) := by
  rcases h with rfl | h
  · exact .inl (zero_mul _)
  rcases h' with rfl | h'
  · exact .inl (mul_zero _)
  exact .inr (by simpa only [one_mul] using h.mul h')

theorem div (h : Mag B x) (h' : Mag C y) (hy : y ≠ 0) : Mag (B+C) (x/y) := by
  rcases h with rfl | h
  · exact .inl (zero_div _)
  exact .inr (by simpa only [div_one] using h.div (h'.rel hy) zero_lt_one)

theorem add_same (h : Mag B x) (h' : Mag B y) : Mag (B+1) (x+y) := by
  rcases h with rfl | h
  · simpa only [zero_add] using h'.mono (le_add_of_nonneg_right zero_le_one)
  rcases h' with rfl | h'
  · rw [add_zero]
    exact .inr (h.mono (le_add_of_nonneg_right zero_le_one))
  have hl := h.lower
  have h'l := h'.lower
  have hu := h.upper
  have h'u := h'.upper
  simp only [mul_one] at *
  right
  refine ⟨zero_le_one,?_,?_⟩
  · have he : Real.exp (-(B+1)) ≤ Real.exp (-B) := Real.exp_le_exp.mpr (by linarith)
    linarith [h'.approx_nonneg]
  · rw [mul_one,Real.exp_add]
    have he : 2 ≤ Real.exp 1 := by
      have h := Real.add_one_le_exp (1 : ℝ)
      norm_num at h
      exact h
    nlinarith [mul_le_mul_of_nonneg_left he (Real.exp_pos B).le]

theorem log_bound (h : Mag B x) (hx : 0 < x) : |Real.log x| ≤ B := by
  have h' := (h.rel hx.ne').log_error zero_lt_one
  simpa only [Real.log_one,sub_zero] using h'

end Mag

variable {J n : Nat}

def GateConstants (B : ℝ) : Gate J n → Prop
  | .constant a _ => Mag B a
  | _ => True

def Constants (B : ℝ) : {n : Nat} → DAG J n → Prop
  | _, .empty => True
  | _, .snoc d g => Constants B d ∧ GateConstants B g

-- Sketch: A sum uses one extra logarithmic unit. Since the
-- degree is at least one, charging an extra unit per degree
-- for that step bounds this growth.
theorem gate_mag (g : Gate J n) (x : Fin J → ℝ) (v : Vector ℝ n)
    (D : Vector Nat n) (B T : ℝ) (hB : 0 ≤ B) (hT : B ≤ T)
    (hx : ∀ j, Mag B (x j)) (hc : GateConstants B g)
    (h : ∀ i : Fin n, Mag (T*D[i.val]) v[i.val])
    (hD : ∀ i : Fin n, 1 ≤ D[i.val]) (hd : g.Defined v) :
    Mag ((T+1)*g.degree D) (g.eval x v) := by
  have hT0 : 0 ≤ T := hB.trans hT
  cases g with
  | input j => exact (hx j).mono (by simp [Gate.degree]; linarith)
  | constant a ha => exact (show Mag B a from hc).mono (by simp [Gate.degree]; linarith)
  | add i j =>
    let m := max D[i.val] D[j.val]
    have hi : (D[i.val] : ℝ) ≤ m := by exact_mod_cast le_max_left D[i.val] D[j.val]
    have hj : (D[j.val] : ℝ) ≤ m := by exact_mod_cast le_max_right D[i.val] D[j.val]
    have hm : (1 : ℝ) ≤ m := by exact_mod_cast (hD i).trans (le_max_left _ _)
    have hsum := ((h i).mono (mul_le_mul_of_nonneg_left hi hT0)).add_same
      ((h j).mono (mul_le_mul_of_nonneg_left hj hT0))
    exact hsum.mono (by change T*(m : ℝ)+1 ≤ (T+1)*m; nlinarith)
  | mul i j =>
    have hsum := (h i).mul (h j)
    apply hsum.mono
    simp only [Gate.degree,Nat.cast_add]
    nlinarith [Nat.cast_nonneg (α := ℝ) D[i.val],Nat.cast_nonneg (α := ℝ) D[j.val]]
  | div i j =>
    have hsum := (h i).div (h j) hd
    apply hsum.mono
    simp only [Gate.degree,Nat.cast_add]
    nlinarith [Nat.cast_nonneg (α := ℝ) D[i.val],Nat.cast_nonneg (α := ℝ) D[j.val]]

theorem values_mag (d : DAG J n) (x : Fin J → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hx : ∀ j, Mag B (x j)) (hc : Constants B d) (hs : d.Defined (fun _ => 0)) :
    ∀ i : Fin n, Mag ((B+n)*d.degrees[i.val]) (d.values x)[i.val] := by
  induction d with
  | empty => intro i; exact i.elim0
  | @snoc n d g ih =>
    have h := ih hc.1 hs.1
    have hd : g.Defined (d.values x) :=
      ((d.snoc g).defined_of_safe hs (fun j => (hx j).nonneg)).2
    have hg := gate_mag g x (d.values x) d.degrees B (B+n) hB
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) hx hc.2 h
      (fun i => (d.degree_bounds i).1) hd
    intro i
    cases i using Fin.lastCases with
    | last =>
      simp only [Nat.cast_add,Nat.cast_one,Fin.val_last,DAG.degrees_last,DAG.values_last]
      simpa only [add_assoc] using hg
    | cast i =>
      simp only [Nat.cast_add,Nat.cast_one,Fin.val_castSucc,DAG.degrees_prior,DAG.values_prior]
      apply (h i).mono
      nlinarith [Nat.cast_nonneg (α := ℝ) d.degrees[i.val]]

/-- The rounded positive values have the same log envelope, plus
the accumulated local rounding allowance. -/
theorem rounded_log (d : DAG J n) (x : Fin J → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hx : ∀ j, Mag B (x j)) (hc : Constants B d) (hs : d.Defined (fun _ => 0))
    (round : ℝ → ℝ) {η : ℝ} (hη : 0 ≤ η) (hr : Rounds η round)
    (i : Fin n) (hp : 0 < (forward round x d)[i.val]) :
    |Real.log (forward round x d)[i.val]| ≤ (B+n+n*η)*d.degrees[i.val] := by
  have h := forward_rel d x round hη hr hs (fun j => (hx j).nonneg) i
  have hpos : (d.values x)[i.val] ≠ 0 :=
    fun he => hp.ne' (h.zero_iff.mpr he)
  have hm := (values_mag d x B hB hx hc hs i).rel hpos
  have he := (hm.trans h).log_error zero_lt_one
  simp only [Real.log_one,sub_zero] at he
  linarith [he]

end BlockFlow.Applications.Circuit.Precision
