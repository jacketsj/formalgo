import BlockFlow.Applications.Circuit.Regularity
import BlockFlow.Applications.Circuit.Bounds.Add
import BlockFlow.Applications.Circuit.Bounds.Mul
import BlockFlow.Applications.Circuit.Bounds.Inv
import BlockFlow.Applications.Circuit.Bounds.Calculus

/-! # Derivative estimates for every stored DAG vertex

Induction follows the shared table, so each predecessor carries
its own formal degree. Division is implemented in the proof
as multiplication by a reciprocal, with denominator positivity
supplied by safety at zero.
-/
namespace BlockFlow.Applications.Circuit

open Gen.Curvature
open Bounds

variable {J n : ℕ}

theorem posOrthant_subset_nonneg : posOrthant (J := J) ⊆ Nonneg J :=
  fun _ hx j => (hx j).le

namespace DAG

noncomputable def vertexLine (d : DAG J n) (x h : Fin J → ℝ) (i : Fin n) : ℝ → ℝ :=
  fun t => (d.values (x+t•h))[i.val]

theorem vertexLine_prior (d : DAG J n) (g : Gate J n) (x h : Fin J → ℝ) (i : Fin n) :
    (d.snoc g).vertexLine x h i.castSucc = d.vertexLine x h i := by
  funext t
  simp only [vertexLine,Fin.val_castSucc,values_prior]

theorem vertexLine_last (d : DAG J n) (g : Gate J n) (x h : Fin J → ℝ) :
    (d.snoc g).vertexLine x h (Fin.last n) =
      (fun t => g.eval (x+t•h) (d.values (x+t•h))) := by
  funext t
  simp only [vertexLine,Fin.val_last,values_last]

theorem line_smooth (d : DAG J n) (hs : d.Defined (fun _ => 0))
    {x : Fin J → ℝ} (hx : x ∈ posOrthant) (h : Fin J → ℝ) (i : Fin n) :
    ContDiffAt ℝ 2 (d.vertexLine x h i) 0 := by
  have hAt := (d.contDiff_values hs i).contDiffAt
    (Filter.mem_of_superset (posOrthant_isOpen.mem_nhds hx) posOrthant_subset_nonneg)
  exact contDiffAt_line (fun y => (d.values y)[i.val]) x h 0 (by simpa using hAt)

-- Sketch: The affine sources satisfy the paired bounds at degree
-- one. Sum and product use the degrees of the stored operands.
-- For division, use the reciprocal bound at the denominator's
-- unchanged degree and then the product estimate. Earlier
-- entries retain their jets and degrees verbatim.
theorem jet_bounds (d : DAG J n) : ∀ x h : Fin J → ℝ,
    d.Defined (fun _ => 0) → x ∈ posOrthant → (∀ j, |h j| ≤ x j) →
    ∀ i : Fin n, Bound (d.degrees[i.val] : ℝ) (jet (d.vertexLine x h i)) := by
  induction d with
  | empty =>
    intro x h hs hx hh i
    exact Fin.elim0 i
  | @snoc n earlier gate ih =>
    intro x h hs hx hh i
    have hs' : earlier.Defined (fun _ => 0) := hs.1
    have hb := ih x h hs' hx hh
    have hsm := earlier.line_smooth hs' hx h
    have hdef : gate.Defined (earlier.values x) :=
      (show earlier.Defined x ∧ gate.Defined (earlier.values x) from
        (earlier.snoc gate).defined_of_safe hs (posOrthant_subset_nonneg hx)).2
    cases i using Fin.lastCases with
    | cast i =>
      rw [vertexLine_prior]
      simp only [Fin.val_castSucc,degrees_prior]
      exact hb i
    | last =>
      rw [vertexLine_last]
      simp only [Fin.val_last,degrees_last]
      cases gate with
      | input j =>
        simp only [Gate.degree,Nat.cast_one]
        change Bound 1 (jet (fun t=>x j+t*h j))
        rw [jet_affine]
        exact Bound.affine (hx j).le (hh j)
      | constant a ha =>
        simp only [Gate.degree,Nat.cast_one]
        change Bound 1 (jet (fun _=>a))
        rw [show (fun _ : ℝ => a) = (fun t => a+t*0) by funext t; simp,jet_affine]
        exact Bound.affine ha (by simpa using ha)
      | add i j =>
        change Bound (↑(max earlier.degrees[i.val] earlier.degrees[j.val]) : ℝ)
          (jet (fun t => earlier.vertexLine x h i t+earlier.vertexLine x h j t))
        rw [Nat.cast_max,jet_add (hsm i) (hsm j)]
        exact (hb i).add (hb j)
      | mul i j =>
        change Bound (↑(earlier.degrees[i.val]+earlier.degrees[j.val]) : ℝ)
          (jet (fun t => earlier.vertexLine x h i t*earlier.vertexLine x h j t))
        rw [Nat.cast_add,jet_mul (hsm i) (hsm j)]
        exact (hb i).mul (hb j)
      | div i j =>
        change (earlier.values x)[j.val] ≠ 0 at hdef
        have hpos : 0 < earlier.vertexLine x h j 0 := by
          have hp := lt_of_le_of_ne
            (earlier.values_nonneg hs' (posOrthant_subset_nonneg hx) j) (Ne.symm hdef)
          simpa [vertexLine] using hp
        change Bound (↑(earlier.degrees[i.val]+earlier.degrees[j.val]) : ℝ)
          (jet (fun t => earlier.vertexLine x h i t/earlier.vertexLine x h j t))
        rw [Nat.cast_add,jet_div (hsm i) (hsm j) hpos.ne']
        exact (hb i).mul ((hb j).inv hpos)

end DAG
end BlockFlow.Applications.Circuit
