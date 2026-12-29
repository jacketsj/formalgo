import BlockFlow.MaxFlow.Bridge.ScopeBudget
import BlockFlow.Impl.Services.Hierarchy

/-!
# Uniform size bounds for the normalized finite driver

A small charge depends polynomially on the original input bit
parameter. An incidence charge permits one extra linear factor
in the edge count. The closure rules distinguish these classes
so multiplication cannot silently introduce a second size factor.
-/

namespace BlockFlow.MaxFlow.Input.Resource

open Engine BlockFlow.Gen BlockFlow.Impl BlockFlow.Impl.Services
open BlockFlow.Ipm.Driver BlockFlow.Approx.Level

abbrev Small := PolynomialIn inputBits

def Linear (f : Input → ℕ) : Prop :=
  ∃ g, Small g ∧ ∀ P, f P ≤ (P.m+1) * g P

variable {f g : Input → ℕ}

theorem ofSmall (hf : Small f) : Linear f :=
  ⟨f, hf, fun P => Nat.le_mul_of_pos_left _ (Nat.succ_pos _)⟩

theorem Linear.add (hf : Linear f) (hg : Linear g) :
    Linear (fun P => f P + g P) := by
  obtain ⟨u,hu,fu⟩ := hf
  obtain ⟨v,hv,gv⟩ := hg
  exact ⟨_, hu.add hv, fun P => by rw [Nat.mul_add]; exact Nat.add_le_add (fu P) (gv P)⟩

theorem Linear.mul (hf : Linear f) (hg : Small g) :
    Linear (fun P => f P * g P) := by
  obtain ⟨u,hu,fu⟩ := hf
  exact ⟨_, hu.mul hg, fun P => by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (fu P)⟩

theorem Linear.left (hf : Small f) (hg : Linear g) :
    Linear (fun P => f P * g P) := by
  simpa only [Nat.mul_comm] using hg.mul hf

theorem Linear.bound (hf : Linear f) :
    ∃ C d : ℕ, ∀ P : Input, f P ≤ C * (P.m+1) * P.inputBits ^ d := by
  obtain ⟨g,hg,h⟩ := hf
  obtain ⟨K,d,hK⟩ := hg.bound
  refine ⟨K * 2^d,d,fun P => (h P).trans ?_⟩
  have he : P.inputBits + 1 ≤ 2*P.inputBits := by unfold inputBits; omega
  calc
    _ ≤ (P.m+1) * (K * (2*P.inputBits)^d) := Nat.mul_le_mul_left _
      ((hK P).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _)))
    _ = _ := by rw [mul_pow]; ring

noncomputable def ell (P : Input) := scaleBits P.normalized.decisionScale

theorem bits : Small ell := (PolynomialIn.identity inputBits).mono fun P => P.normalized_bits

theorem size : Linear (fun P => P.normalized.n) :=
  ⟨_, PolynomialIn.const _ 2, fun P => by dsimp only; have := P.normalized_size; omega⟩

theorem edges : Linear (fun P => P.normalized.m) :=
  ⟨_, PolynomialIn.const _ 1, fun P => by change P.m ≤ _; omega⟩

theorem reduced : Linear (fun P => P.normalized.redEdges) :=
  ⟨_, PolynomialIn.const _ 6, fun P => by
    have := P.normalized_size
    have hm : P.normalized.m = P.m := rfl
    dsimp only [redEdges]
    omega⟩

theorem search : Small (fun P => P.normalized.searchBudget) :=
  bits.mono fun P => P.normalized.searchBudget_le_bits

theorem fuel : Small (fun P => (loopLimits (ell P)).fuel) :=
  ((PolynomialIn.const inputBits 3740).mul (bits.pow 2)).mono fun P =>
    loop_fuel_le _ (scaleBits_pos P.normalized.decisionScale_two_le)

-- Sketch: The online dimension envelope is exponentially large
-- in ell. Its logarithm is bounded by 38 times the input width.
theorem poly {f : ℕ → ℕ} (hf : Polylog f) :
    Small (fun P => f (Online.bound (ell P))) := by
  obtain ⟨K,d,hK⟩ := hf.bound
  exact ((PolynomialIn.const inputBits K).mul
    (((PolynomialIn.const _ 38).mul (PolynomialIn.identity inputBits)).pow d)).mono
      fun P => (hK _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left P.scope_log _))

end BlockFlow.MaxFlow.Input.Resource
