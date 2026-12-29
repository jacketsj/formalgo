import BlockFlow.MaxFlow.Public.SizeResource

/-! # A public monomial reserve and source value envelope

The new cap depends only on the label-bit scale and fixed constants.
The graph-dependent reserve is used only to prove adequacy. An
independent polynomial covers the original natural input's metric,
its bit tape density and the chosen reserve exponent.
-/
namespace BlockFlow.MaxFlow.Public.Size

open Engine Formalgo Formalgo.Lib.IR WordFlow

-- Sketch: Lift the original normalized reserve polynomial to the
-- public label scale, then choose its monomial envelope.
theorem reserve_monomial (a : ℕ) : ∃ R r : ℕ, ∀ P : Input,
    reserve P a ≤ R * (Pack.labelBits P + 1)^r :=
  (liftSmall (reserve_small a)).bound

theorem monomial_small (R r : ℕ) : Small (fun P => R * (Pack.labelBits P + 1)^r) :=
  ⟨R, r, fun _ => le_rfl⟩

-- Sketch: The metric bound of the original funded input depends on
-- the maximum of the label, reserve and tape bit lengths. Their
-- polynomial sum gives a common bound, with room for the shift by two
-- in the portable certificate's value polynomial.
theorem input_envelope (a : ℕ) {W : Input → ℕ} (hw : Small W) :
    ∃ C d : ℕ, ∀ (P : Input) (xs : List (Fin 2)), xs.length = tapeLength P a →
      let u := C * (Pack.labelBits P + 1)^d
      inputMetric (WordFlow.input P a (2^W P) xs) + 2 ≤ 2^u ∧
      tapeLength P a ≤ (P.m + 1)*u ∧ W P ≤ u := by
  have hlog := liftSmall ((tape_linear a).log2)
  have hs : Small (fun P => WordFlow.bits P a (W P) (tapeLength P a) + 2) := by
    refine (((((PolynomialIn.identity Pack.labelBits).add (constant (a+240))).add hw).add hlog).add
      (constant 6)).mono fun P => ?_
    unfold WordFlow.bits
    omega
  obtain ⟨g, hg, ht⟩ := liftLinear (tape_linear a)
  obtain ⟨C, d, hc⟩ := ((hs.add hw).add hg).bound
  refine ⟨C, d, fun P xs hlen => ?_⟩
  let u := C * (Pack.labelBits P + 1)^d
  have h := hc P
  have hp : WordFlow.bits P a (W P) xs.length + 2 ≤ u := by
    rw [hlen]
    exact le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) h)
  have hwidth : W P ≤ u := by omega
  have hsmall : g P ≤ u := by omega
  refine ⟨?_, (ht P).trans (Nat.mul_le_mul_left _ hsmall), hwidth⟩
  calc
    inputMetric (WordFlow.input P a (2^W P) xs) + 2 ≤
      2 ^ WordFlow.bits P a (W P) xs.length + 2 := Nat.add_le_add_right (metric_bound P a xs (W P)) _
    _ ≤ 2^(WordFlow.bits P a (W P) xs.length + 2) := by
      rw [pow_add]
      have hpos : 1 ≤ 2^WordFlow.bits P a (W P) xs.length := Nat.pow_pos (by decide)
      omega
    _ ≤ 2^u := Nat.pow_le_pow_right (by decide) hp

end BlockFlow.MaxFlow.Public.Size
