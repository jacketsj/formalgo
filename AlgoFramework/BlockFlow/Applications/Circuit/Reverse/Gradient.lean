import BlockFlow.Applications.Circuit.Reverse.Forward
import BlockFlow.Applications.Circuit.Reverse.Backward

/-! # Shared value and gradient service

Run the forward pass once, save the output scalar, seed one
adjoint, and run the reverse pass once. The input gradient table
is accumulated from zero, including all repeated input vertices.
-/
namespace BlockFlow.Applications.Circuit.Reverse

open Engine BlockFlow.Spec Gen.Curvature

variable {J n : ℕ} {V : Type}

def valueGradientM (c : Circuit J) (literal : ℝ → V) (x : Fin J → V) :
    Method (OpRet V) (V × Vector V J) := do
  let v ← forwardM literal x c.dag
  let output := v[c.out.val]
  let zero ← Method.ask (R := OpRet V) (.const 0)
  let one ← Method.ask (R := OpRet V) (.const 1)
  let a := (Vector.replicate c.size zero).set c.out.val one
  let g ← backwardM c.dag v a (Vector.replicate J zero)
  pure (output,g)

theorem valueGradientM_work (c : Circuit J) (literal : ℝ → V) (x : Fin J → V) (hCost : ℕ) :
    (valueGradientM c literal x).Within (opFee hCost) (6*c.size+2) := by
  have hz : (Method.ask (R := OpRet V) (.const 0)).Within (opFee hCost) 1 :=
    Method.within_ask _ _
  have ho : (Method.ask (R := OpRet V) (.const 1)).Within (opFee hCost) 1 :=
    Method.within_ask _ _
  have hw : c.size + (1 + (1 + (5*c.size + 0))) = 6*c.size+2 := by omega
  rw [← hw]
  exact (forwardM_work c.dag literal x hCost).bind fun v =>
    hz.bind fun zero => ho.bind fun one =>
      (backwardM_work c.dag v ((Vector.replicate c.size zero).set c.out.val one)
        (Vector.replicate J zero) hCost).bind (m := 0) fun _ => Method.within_pure _ _

-- Sketch: Seed the output tangent with weight one, and the
-- input gradient pairing with zero. The reverse invariant then
-- identifies the final pairing with the actual output derivative.
theorem valueGradientM_directional (c : Circuit J) (hs : c.SafeAtZero) {x : Fin J → ℝ}
    (hx : x ∈ posOrthant) :
    let r := evalExact (valueGradientM c id x)
    r.1 = c.cost x ∧ ∀ h : Fin J → ℝ,
      dot r.2 h = deriv (fun t : ℝ => c.cost (x+t•h)) 0 := by
  simp only [valueGradientM,evalExact_bind,forwardM_exact,evalExact_ask,evalOp,evalExact_pure,
    Rat.cast_zero,Rat.cast_one]
  refine ⟨rfl,?_⟩
  intro h
  rw [backwardM_pair c.dag hs hx h]
  change dot ((Vector.replicate c.size (0 : ℝ)).set c.out.val 1)
    (fun i => deriv (c.dag.vertexLine x h i) 0) + dot (Vector.replicate J (0 : ℝ)) h = _
  rw [dot_seed,dot_zero,add_zero]
  rfl

theorem dot_basis (v : Vector ℝ n) (i : Fin n) :
    dot v (Pi.single i 1) = v[i.val] := by
  classical
  unfold dot
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hne
    simp [Pi.single_eq_of_ne hne]
  · simp

-- Sketch: Apply the directional theorem to each coordinate
-- basis vector. The line derivative is the action of the
-- Fréchet derivative on that basis vector.
theorem valueGradientM_correct (c : Circuit J) (hs : c.SafeAtZero) {x : Fin J → ℝ}
    (hx : x ∈ posOrthant) :
    let r := evalExact (valueGradientM c id x)
    r.1 = c.cost x ∧ ∀ j : Fin J, r.2[j.val] = costGrad c.cost x j := by
  have h := valueGradientM_directional c hs hx
  refine ⟨h.1,?_⟩
  intro j
  have hd := h.2 (Pi.single j (1 : ℝ))
  rw [dot_basis] at hd
  have ha := (c.contDiffOn_cost hs).contDiffAt
    (Filter.mem_of_superset (posOrthant_isOpen.mem_nhds hx) posOrthant_subset_nonneg)
  have hline := hasDerivAt_line c.cost x (Pi.single j (1 : ℝ)) 0 (by simpa using ha)
  rw [hd,hline.deriv]
  simp [costGrad]

end BlockFlow.Applications.Circuit.Reverse
