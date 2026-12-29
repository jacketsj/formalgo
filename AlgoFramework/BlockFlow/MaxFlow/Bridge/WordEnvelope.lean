import BlockFlow.MaxFlow.Bridge.WordCertificate

/-! # A shared logarithmic factor for the public machine

The original vertex range can be much larger than the edge list.
Its bit length is included in the input scale. On compact labels
the scale reduces to the ordinary edge and capacity bit parameter.
The more precise separate bounds are available in `Certified`.
-/
namespace BlockFlow.MaxFlow.WordFlow

open Engine

theorem compact_bits (P : Input) (hn : P.n ≤ 3*P.m+4) :
    Pack.labelBits P = P.inputBits := by
  have h := Nat.log_mono_right (b := 2)
    (hn.trans (Nat.le_pow_clog (by decide : 1 < 2) (3*P.m+4)))
  rw [← Nat.log2_eq_log_two,← Nat.log2_eq_log_two,Nat.log2_two_pow] at h
  exact max_eq_right (by unfold Input.inputBits; omega)

-- Sketch: Every radix iteration visits the sparse edge array.
-- Moving the edge count outside the sum keeps the coefficient
-- independent of all graph dimensions except their logarithms.
theorem execution_le (P : Input) (K C d : ℕ) :
    K*(labels P+C*(P.m+1)*P.inputBits^d) ≤
      (P.m+1)*(K*(28*(P.n.log2+1)+C*P.inputBits^d)) := by
  have h : 10*P.m+28 ≤ (P.m+1)*28 := by omega
  refine (Nat.mul_le_mul_left K (Nat.add_le_add
    (Nat.mul_le_mul_left (P.n.log2+1) h) le_rfl)).trans ?_
  exact le_of_eq (by ring)

/-- One polynomial controls tape density, word width and time per edge. -/
theorem common_factor (K A b C d E f width scale : ℕ) :
    ∃ L j : ℕ, ∀ P : Input,
      let u := L*(Pack.labelBits P+1)^j
      A*(P.m+1)*P.inputBits^b ≤ (P.m+1)*u ∧
      width+scale*(P.n.log2+1+E*P.inputBits^f) ≤ u ∧
      K*(labels P+C*(P.m+1)*P.inputBits^d) ≤ (P.m+1)*u := by
  have i := PolynomialIn.identity Pack.labelBits
  have n : PolynomialIn Pack.labelBits (fun P => P.n.log2+1) :=
    i.mono fun P => le_max_left _ _
  have w : PolynomialIn Pack.labelBits Input.inputBits := i.mono fun P => le_max_right _ _
  let k := PolynomialIn.const Pack.labelBits
  have tape := (k A).mul (w.pow b)
  have word := (k width).add ((k scale).mul (n.add ((k E).mul (w.pow f))))
  have time := (k K).mul (((k 28).mul n).add ((k C).mul (w.pow d)))
  obtain ⟨L,j,hl⟩ := ((tape.add word).add time).bound
  refine ⟨L,j,fun P => ?_⟩
  have h := hl P
  dsimp only
  refine ⟨?_,by omega,(execution_le P K C d).trans (Nat.mul_le_mul_left _ (by omega))⟩
  rw [Nat.mul_comm A, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

end BlockFlow.MaxFlow.WordFlow
