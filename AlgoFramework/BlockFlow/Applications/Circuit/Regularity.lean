import BlockFlow.Applications.Circuit.Validity

/-! # Regularity of safe circuit costs

Every stored vertex value is twice continuously differentiable
on the nonnegative orthant. At a division gate, definedness on
the entire orthant supplies the nonvanishing denominator required
by the calculus rule.
-/
namespace BlockFlow.Applications.Circuit

variable {J n : ℕ}

namespace Gate

-- Sketch: Each operator preserves smoothness on the domain.
-- The division rule uses the separately proved definedness.
theorem contDiff_eval (g : Gate J n) (v : (Fin J → ℝ) → Vector ℝ n)
    (h : ∀ i : Fin n, ContDiffOn ℝ 2 (fun x => (v x)[i.val]) (Nonneg J))
    (hd : ∀ x ∈ Nonneg J, g.Defined (v x)) :
    ContDiffOn ℝ 2 (fun x => g.eval x (v x)) (Nonneg J) := by
  cases g with
  | input j =>
    change ContDiffOn ℝ 2 (fun x : Fin J → ℝ => x j) (Nonneg J)
    fun_prop
  | constant a ha =>
    change ContDiffOn ℝ 2 (fun _ : Fin J → ℝ => a) (Nonneg J)
    fun_prop
  | add i j => exact (h i).add (h j)
  | mul i j => exact (h i).mul (h j)
  | div i j => exact (h i).div (h j) (fun x hx => hd x hx)

end Gate

namespace DAG

-- Sketch: Previously stored coordinates retain their smoothness.
-- The new gate applies the corresponding calculus rule to its
-- predecessor functions, using its nonvanishing denominator.
theorem contDiff_values (d : DAG J n) :
    d.Defined (fun _ => 0) →
      ∀ i : Fin n, ContDiffOn ℝ 2 (fun x => (d.values x)[i.val]) (Nonneg J) := by
  induction d with
  | empty => intro hs i; exact Fin.elim0 i
  | @snoc n earlier gate ih =>
    intro hs i
    have hs' : earlier.Defined (fun _ => 0) ∧ gate.Defined (earlier.values (fun _ => 0)) := hs
    have hv := ih hs'.1
    have hd (x : Fin J → ℝ) (hx : x ∈ Nonneg J) : gate.Defined (earlier.values x) :=
      (show earlier.Defined x ∧ gate.Defined (earlier.values x) from
        (earlier.snoc gate).defined_of_safe hs hx).2
    have hg := gate.contDiff_eval (fun x=>earlier.values x) hv hd
    cases i using Fin.lastCases with
    | last => simpa only [Fin.val_last,values_last] using hg
    | cast i => simpa only [Fin.val_castSucc,values_prior] using hv i

end DAG

theorem contDiffOn_cost (c : Circuit J) (hs : c.SafeAtZero) :
    ContDiffOn ℝ 2 c.cost (Nonneg J) := c.dag.contDiff_values hs c.out

theorem continuousOn_cost (c : Circuit J) (hs : c.SafeAtZero) :
    ContinuousOn c.cost (Nonneg J) := (c.contDiffOn_cost hs).continuousOn

end BlockFlow.Applications.Circuit
