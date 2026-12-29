import BlockFlow.Applications.Circuit.Basic

/-! # Definedness throughout the nonnegative orthant

Nonnegative constants and loads produce nonnegative gate values.
Safety at zero propagates strict positivity of every vertex that
is positive there. At a division gate this yields a strictly
positive denominator on the entire orthant, so its evaluation
remains defined. The theorem applies to all vertices of the DAG.
-/
namespace BlockFlow.Applications.Circuit

variable {J n : ℕ}

namespace Gate

-- Sketch: Propagate nonnegativity and positivity for a single gate.
-- Division first uses the positive-at-zero denominator to establish
-- definedness at the new input; its numerator then controls positivity.
theorem propagate (g : Gate J n) (x : Fin J → ℝ) (v₀ v : Vector ℝ n)
    (hx : x ∈ Nonneg J)
    (h₀ : ∀ i : Fin n, 0 ≤ v₀[i.val])
    (hv : ∀ i : Fin n, 0 ≤ v[i.val])
    (hp : ∀ i : Fin n, 0 < v₀[i.val] → 0 < v[i.val])
    (hd : g.Defined v₀) :
    g.Defined v ∧ 0 ≤ g.eval x v ∧ (0 < g.eval (fun _ => 0) v₀ → 0 < g.eval x v) := by
  cases g with
  | input j =>
    refine ⟨trivial,hx j,?_⟩
    intro hz
    change 0 < (0 : ℝ) at hz
    exact False.elim (lt_irrefl _ hz)
  | constant a ha => exact ⟨trivial,ha,id⟩
  | add i j =>
    refine ⟨trivial,add_nonneg (hv i) (hv j),?_⟩
    intro hz
    change 0 < v₀[i.val]+v₀[j.val] at hz
    change 0 < v[i.val]+v[j.val]
    by_cases hi : 0 < v₀[i.val]
    · exact add_pos_of_pos_of_nonneg (hp i hi) (hv j)
    · have hj : 0 < v₀[j.val] := by linarith
      exact add_pos_of_nonneg_of_pos (hv i) (hp j hj)
  | mul i j =>
    refine ⟨trivial,mul_nonneg (hv i) (hv j),?_⟩
    intro hz
    change 0 < v₀[i.val]*v₀[j.val] at hz
    rcases mul_pos_iff.mp hz with h | h
    · exact mul_pos (hp i h.1) (hp j h.2)
    · exact False.elim ((not_lt_of_ge (h₀ i)) h.1)
  | div i j =>
    change v₀[j.val] ≠ 0 at hd
    have hj₀ : 0 < v₀[j.val] := lt_of_le_of_ne (h₀ j) (Ne.symm hd)
    have hj := hp j hj₀
    refine ⟨hj.ne',div_nonneg (hv i) hj.le,?_⟩
    intro hz
    change 0 < v₀[i.val]/v₀[j.val] at hz
    exact div_pos (hp i ((div_pos_iff_of_pos_right hj₀).mp hz)) hj

end Gate

namespace DAG

-- Sketch: Append one gate to a valid earlier table. Apply the
-- induction hypothesis both at zero and at the new input, so
-- the single-gate argument has both sets of nonnegative values.
theorem propagate (d : DAG J n) :
    ∀ x : Fin J → ℝ, d.Defined (fun _ => 0) → x ∈ Nonneg J →
      d.Defined x ∧
      (∀ i : Fin n, 0 ≤ (d.values x)[i.val]) ∧
      (∀ i : Fin n, 0 < (d.values (fun _ => 0))[i.val] → 0 < (d.values x)[i.val]) := by
  induction d with
  | empty =>
    intro x hd hx
    refine ⟨trivial,?_,?_⟩ <;> intro i <;> exact Fin.elim0 i
  | @snoc n earlier gate ih =>
    intro x hs hx
    change earlier.Defined (fun _ => 0) ∧ gate.Defined (earlier.values (fun _ => 0)) at hs
    have hz := ih (fun _ => 0) hs.1 (fun _=>le_rfl)
    have hv := ih x hs.1 hx
    have hg := gate.propagate x (earlier.values (fun _ => 0)) (earlier.values x)
      hx hz.2.1 hv.2.1 hv.2.2 hs.2
    refine ⟨⟨hv.1,hg.1⟩,?_,?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => simpa only [Fin.val_last,values_last] using hg.2.1
      | cast i => simpa only [Fin.val_castSucc,values_prior] using hv.2.1 i
    · intro i
      cases i using Fin.lastCases with
      | last => simpa only [Fin.val_last,values_last] using hg.2.2
      | cast i => simpa only [Fin.val_castSucc,values_prior] using hv.2.2 i

theorem defined_of_safe (d : DAG J n) (hs : d.Defined (fun _ => 0)) {x : Fin J → ℝ}
    (hx : x ∈ Nonneg J) : d.Defined x := (d.propagate x hs hx).1

theorem values_nonneg (d : DAG J n) (hs : d.Defined (fun _ => 0)) {x : Fin J → ℝ}
    (hx : x ∈ Nonneg J) (i : Fin n) : 0 ≤ (d.values x)[i.val] :=
  (d.propagate x hs hx).2.1 i

theorem positive_persists (d : DAG J n) (hs : d.Defined (fun _ => 0)) {x : Fin J → ℝ}
    (hx : x ∈ Nonneg J) (i : Fin n) (hp : 0 < (d.values (fun _ => 0))[i.val]) :
    0 < (d.values x)[i.val] := (d.propagate x hs hx).2.2 i hp

end DAG

theorem defined (c : Circuit J) (hs : c.SafeAtZero) {x : Fin J → ℝ} (hx : x ∈ Nonneg J) :
    c.dag.Defined x := c.dag.defined_of_safe hs hx

theorem nonneg (c : Circuit J) (hs : c.SafeAtZero) {x : Fin J → ℝ} (hx : x ∈ Nonneg J) :
    0 ≤ c.cost x := c.dag.values_nonneg hs hx c.out

theorem positive_persists (c : Circuit J) (hs : c.SafeAtZero) {x : Fin J → ℝ}
    (hx : x ∈ Nonneg J) (hp : 0 < c.cost (fun _ => 0)) :
    0 < c.cost x := c.dag.positive_persists hs hx c.out hp

end BlockFlow.Applications.Circuit
