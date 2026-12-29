import BlockFlow.Applications.Circuit.Precision.Ratio.Region

/-! # Facts about the rational circuit service used by the word evaluator -/

namespace BlockFlow.Word.Eval.Facts

open Engine BlockFlow.Gen.Curvature BlockFlow.Applications BlockFlow.Applications.Circuit
open BlockFlow.Applications.Circuit.Precision
open BlockFlow.Applications.Circuit.Precision.FloatWords
open BlockFlow.Applications.Circuit.Precision.Physical
open BlockFlow.Applications.Circuit.Precision.Physical.Width

/-- Stored constants of width `W₀` also have every larger width. -/
theorem rows_mono {J n W₀ W : ℕ} {dag : DAG J n} {rs : List Rational.RatRow}
    (h : Rational.RowsRep W₀ dag rs) (le : W₀ ≤ W) : Rational.RowsRep W dag rs := by
  induction h with
  | nil => exact .nil
  | snoc _ g ih => exact .snoc ih ⟨g.1.mono le, g.2⟩

/-- The indexed copy is `drop` then `take`, on every input. -/
theorem gather_eq {A : Type} [Inhabited A] (xs : List A) (o n : ℕ) :
    (List.range (min n (xs.length - o))).map (fun i => xs.getD (o + i) default) =
      (xs.drop o).take n := by
  apply List.ext_getElem
  · simp
  · intro i h₁ _
    simp only [List.length_map, List.length_range] at h₁
    have h : o + i < xs.length := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- The cap computed from the scale is the cap of the circuit service. -/
theorem cap_eq (b W n Q : ℕ) :
    3 * (8 * scale b * 2 ^ Nat.clog 2 Q * 2 ^ Nat.clog 2 Q) + 2 * scale b +
      (2 * W + 1 + n) * Q + b + (b + 2 * Nat.clog 2 Q + 3) + (2 * W + 1) + 2 =
    cap b (b + 2 * Nat.clog 2 Q + 3) (2 * W + 1) n Q := by
  unfold cap scale
  rw [show b + 2 * Nat.clog 2 Q + 3 = b + Nat.clog 2 Q + Nat.clog 2 Q + 3 by omega,
    pow_add, pow_add, pow_add]
  ring

private theorem width_mono {b A B : ℕ} {w : Words} (h : LeafWidth b A w) (le : A ≤ B) :
    LeafWidth b B w := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans le⟩

/-- Normalized outputs of the finite service, with their exponent bound. -/
theorem service_widths {J : ℕ} (c : Circuit J) (b : ℕ) (hb : 1 ≤ b) (E : ℕ)
    (literal : ℝ → Words) (input : Fin J → Words) (x : Fin J → ℝ)
    (hl : LeafRep b literal input x) (hs : c.SafeAtZero) (hx : x ∈ posOrthant)
    (hL : LiteralWidths b E literal c.dag) (hI : ∀ j, LeafWidth b E (input j))
    (Q : ℕ) (hQ : 1 ≤ Q) (hn : c.size ≤ Q) (hd : ∀ i : Fin c.size, c.dag.degrees[i.val] ≤ Q)
    (H : ℕ) (hH : (E + Q) * Q + b + (b + 2 * Nat.clog 2 Q + 3) + E + 2 ≤ H) :
    LeafWidth b H (finiteService b c literal input).cost ∧
      ∀ j : Fin J, (finiteService b c literal input).gradient[j.val].1 ≤ 1 ∧
        LeafWidth b H (finiteService b c literal input).gradient[j.val].2 := by
  let W := b + 2 * Nat.clog 2 Q + 3
  have hW : (scale b : ℝ) * ((c.formalDegree : ℝ) + 2 * (c.size : ℝ) * (2 / (scale b : ℝ)) * Q) ≤
      2 ^ W := adjoint_bits_public b c Q Q hQ hn le_rfl (hd c.out)
  have hC : 3 * 2 ^ W ≤ cap b W E c.size Q := by unfold cap; omega
  let v := (forwardCounted b literal input c.dag).1
  have hf (i : Fin c.size) : LeafWidth b ((E + c.size) * Q) v[i.val] :=
    width_mono (forward_width b E c.dag literal input hL hI i) (Nat.mul_le_mul_left _ (hd i))
  have hr := reverse_source b (cap b W E c.size Q) W hb c literal input x hl hs hx Q hQ hd hW hC
  have grow : (E + c.size) * Q ≤ (E + Q) * Q :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_left hn _)
  refine ⟨width_mono (hf c.out) (by omega), fun j => ?_⟩
  have hg := rescale_width b W E ((E + c.size) * Q) v[c.out.val] (input j) _ (hf c.out) (hI j)
    (hr.2.2 j)
  have he : (finiteService b c literal input).gradient[j.val] =
      rescaleWords (finishArg b c v (normalizedWords b c v) input j) := by
    simp [finiteService, v]
  rw [he]
  refine ⟨?_, width_mono hg (by omega)⟩
  unfold rescaleWords
  dsimp only
  split <;> omega

end BlockFlow.Word.Eval.Facts
