import BlockFlow.Impl.CMGGame.LocalSetupWords
import BlockFlow.Impl.CMGGame.NaturalCapsBlocks
import BlockFlow.Impl.Level.Constants

/-! Physical public ratios are canonical words, with nonnegative
numerator parts used directly in the natural auxiliary capacity fill.
This module isolates conversion between the two parameter forms. -/

namespace BlockFlow.Impl.CMGGame.LocalSetupWords
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Impl.Level BlockFlow.Approx.Level
open BlockFlow.Impl.CMGPrep.NaturalDegree

-- Sketch: For a nonnegative rational the signed canonical numerator
-- has no negative part. Its positive part divided by the canonical
-- denominator is its original rational value.
theorem encode_nonneg (z : ℚ) (hz : 0≤z) :
    ((encode z).1.1:ℚ)/(encode z).2=z := by
  have h := Rat.num_nonneg.mpr hz
  change ((z.num.toNat:Nat):ℚ)/z.den=z
  rw [show ((z.num.toNat:Nat):ℚ)=(z.num:ℚ) by exact_mod_cast Int.toNat_of_nonneg h]
  exact z.num_div_den

-- Sketch: Both natural parameter blocks decode to the corresponding
-- public rational, and their denominators are positive.
theorem params_exact (c : Control) (f e : ℚ) (hf : φ c=encode f) (he : ε c=encode e)
    (hf0 : 0≤f) (he0 : 0≤e) :
    NaturalCapsWords.phi (params c)=f ∧ NaturalCapsWords.eps (params c)=e ∧
      0<(params c).1.2 ∧ 0<(params c).2.2 := by
  change (((φ c).1.1:ℚ)/(φ c).2)=f ∧ (((ε c).1.1:ℚ)/(ε c).2)=e ∧ 0<(φ c).2 ∧ 0<(ε c).2
  rw [hf,he]
  exact ⟨encode_nonneg _ hf0,encode_nonneg _ he0,f.den_pos,e.den_pos⟩

-- Sketch: Public φ and ε are positive reciprocals for positive
-- round count. At zero rounds they are both totalized zero.
theorem ratios_nonneg (T d L : Nat) :
    0≤(rationalConstants T d L).φ ∧ 0≤(rationalConstants T d L).ε := by
  unfold rationalConstants
  constructor <;> positivity

theorem ratios_pos {T d L : Nat} (hT : 0<T) : 0<(rationalConstants T d L).φ ∧ 0<(rationalConstants T d L).ε := by
  unfold rationalConstants
  constructor <;> positivity

-- Sketch: Any nonnegative rational on the original common grid
-- is represented by its nonnegative scaled numerator.
theorem numerator_exists {D : Nat} {x : ℚ} (hD : 0<D) (hx : Denom D x) (h0 : 0≤x) :
    ∃ u : Nat, x=numValue D u := by
  obtain ⟨k,hk⟩ := hx
  have hden : 0<x.den := x.den_pos
  have hk0 : k≠0 := by intro he; simp [hk,he] at hD
  have hk0' : (k:ℚ)≠0 := by exact_mod_cast hk0
  have hnum : 0≤x.num := Rat.num_nonneg.mpr h0
  refine ⟨x.num.toNat*k,?_⟩
  have hn : ((x.num.toNat:Nat):ℚ)=(x.num:ℚ) := by exact_mod_cast Int.toNat_of_nonneg hnum
  calc
    x = (x.num:ℚ)/x.den := x.num_div_den.symm
    _ = numValue D (x.num.toNat*k) := by
      unfold numValue
      rw [hk,Nat.cast_mul,Nat.cast_mul,hn]
      field_simp [hk0']

end BlockFlow.Impl.CMGGame.LocalSetupWords
