import BlockFlow.MaxFlow.Bridge.WordMachine

/-! # Uniform public resource coefficients

The graph-dependent cap is supplied to the machine as one
power of two. Its exponent is polynomial in the input bits.
The arbitrary original vertex labels enter separately, and
the reserved digits contribute only their logarithm to width.
-/
namespace BlockFlow.MaxFlow.Input.Resource
open Engine

theorem edges_pow (P : Input) : P.m+1 ≤ 2^P.inputBits := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) (3*P.m+4)
  refine (show P.m+1 ≤ 3*P.m+4 by omega).trans (h.trans ?_)
  apply Nat.pow_le_pow_right (by decide)
  unfold inputBits
  omega

theorem Linear.log2 {f : Input → ℕ} (h : Linear f) :
    Small (fun P => (f P).log2) := by
  obtain ⟨g,hg,hf⟩ := h
  refine ((PolynomialIn.identity inputBits).add hg).mono fun P => ?_
  have hk : f P ≤ 2^(P.inputBits + g P) := by
    rw [pow_add]
    exact (hf P).trans (Nat.mul_le_mul (edges_pow P) Nat.lt_two_pow_self.le)
  have hl := Nat.log_mono_right (b := 2) hk
  rwa [← Nat.log2_eq_log_two,← Nat.log2_eq_log_two,Nat.log2_two_pow] at hl

end BlockFlow.MaxFlow.Input.Resource

namespace BlockFlow.MaxFlow.WordFlow
open Engine BlockFlow.Gen BlockFlow.Impl.Finite.Outer Input.Resource

noncomputable def reserve (P : Input) (a : Nat) :=
  globalCapBits (a+2) (scaleBits P.normalized.decisionScale) 240

theorem reserve_small (a : Nat) : Small (fun P => reserve P a) := by
  obtain ⟨K,d,h⟩ := globalCapBits_poly (a+2) 240
  refine ((constant K).mul (Input.Resource.bits.pow d)).mono fun P => ?_
  exact h _ (scaleBits_pos P.normalized.decisionScale_two_le)

noncomputable def widthFee (P : Input) (a : Nat) :=
  P.inputBits + (a+240) + reserve P a + ((tapeLength P a).log2+1) + 4

theorem width_small (a : Nat) : Small (fun P => widthFee P a) :=
  ((((PolynomialIn.identity Input.inputBits).add (constant (a+240))).add
    (reserve_small a)).add ((tape_linear a).log2.add (constant 1))).add (constant 4)

theorem width_le (P : Input) (a : Nat) :
    bits P a (reserve P a) (tapeLength P a) + 1 ≤ P.n.log2+1+widthFee P a := by
  unfold bits Pack.labelBits widthFee
  omega

end BlockFlow.MaxFlow.WordFlow
