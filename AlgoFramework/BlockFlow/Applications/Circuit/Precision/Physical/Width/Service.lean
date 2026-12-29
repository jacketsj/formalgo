import BlockFlow.Applications.Circuit.Precision.Physical.Width.Source
import BlockFlow.Applications.Circuit.Precision.Physical.Evaluator
import BlockFlow.Applications.Circuit.Precision.PublicAccuracy
import Engine.WordMetricRows

namespace BlockFlow.Applications.Circuit.Precision.Physical.Width
open Engine Formalgo Formalgo.Lib.IR MachineKit.Control FloatWords Gen.Curvature

-- Sketch: each input needs three words, each gate six, and the header
-- and two list lengths contribute six.
theorem input_length {J : ℕ} (b C : ℕ) (c : Circuit J) (literal : ℝ → Words)
    (input : Fin J → Words) :
    (words (sourceStatic b C c literal input)).length = 3*J + 6*c.size + 6 := by
  have hhead : (words (b,scale b,C,c.out.val)).length = 4 := rfl
  change (words (b,scale b,C,c.out.val) ++
    (words (List.ofFn input) ++ words (rows literal c.dag))).length = _
  simp only [List.length_append,hhead]
  rw [WordMetric.listLength _ (k := 3) (fun _ => rfl),
    WordMetric.listLength _ (k := 6) (fun _ => rfl),List.length_ofFn,rows_length]
  omega

-- Sketch: apply sufficient and verifiedEvaluator.correct with the public
-- adjoint width. Absorb the input length into the same cost bound.
theorem service :
    ∃ A : ℕ, ∀ {J : ℕ} (b E : ℕ) (_ : 1 ≤ b) (c : Circuit J)
      (literal : ℝ → Words) (input : Fin J → Words) (x : Fin J → ℝ),
      LeafRep b literal input x → c.SafeAtZero → x ∈ posOrthant →
      LiteralWidths b E literal c.dag → (∀ j, LeafWidth b E (input j)) →
      ∀ R : ℕ, 1 ≤ R → c.size ≤ R → (∀ i : Fin c.size, c.dag.degrees[i.val] ≤ R) →
      let W := b + 2 * Nat.clog 2 R + 3
      let C := cap b W E c.size R
      let p := sourceStatic b C c literal input
      let z := finiteService b c literal input
      C ≤ 2^(capBits b W E c.size R) ∧
      verifiedEvaluator.run p = (z.cost,z.gradient.toList) ∧
      total verifiedEvaluator.region.plan.cost p ≤ A * (c.size+J+1) * (b+W+1) := by
  obtain ⟨A,hA⟩ := verifiedEvaluator.correct
  refine ⟨A+7,?_⟩
  intro J b E hb c literal input x hl hs hx hL hI R hR hn hdegree
  let W := b+2*Nat.clog 2 R+3
  let C := cap b W E c.size R
  let p := sourceStatic b C c literal input
  let z := finiteService b c literal input
  have hW : (scale b : ℝ)*((c.formalDegree : ℝ)+2*(c.size : ℝ)*(2/(scale b : ℝ))*R) ≤ 2^W :=
    adjoint_bits_public b c R R hR hn le_rfl (hdegree c.out)
  obtain ⟨hC,hwidth,hf,hg⟩ := sufficient b W E c literal input x hb hl hs hx hL hI R hR hdegree hW
  have he := hA b C W hb c literal input x hl hs hx R hR hdegree hW hC hf hg
  refine ⟨hwidth,he.1,?_⟩
  change total verifiedEvaluator.region.plan.cost p ≤ (A+7)*(c.size+J+1)*(b+W+1)
  have hlen : (words p).length+1 ≤ 7*(c.size+J+1) := by
    change (words (sourceStatic b C c literal input)).length+1 ≤ _
    rw [input_length]
    omega
  have hlen' := hlen.trans (Nat.le_mul_of_pos_right (7*(c.size+J+1)) (by omega : 0 < b+W+1))
  unfold total
  calc
    _ ≤ A*(c.size+J+1)*(b+W+1)+7*(c.size+J+1)*(b+W+1) := by
      nlinarith only [he.2,hlen']
    _ = _ := by ring

end BlockFlow.Applications.Circuit.Precision.Physical.Width
