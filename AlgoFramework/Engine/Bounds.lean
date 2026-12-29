import Engine.Registers

/-! Compositional growth checks for transition budgets. LLM-generated, unreviewed. -/
namespace Engine.Registers
open Formalgo.Lib.IR

instance lower (a : Iteration Pair ℕ) [t : Scalar a.test]
    [l : Scalar (fun x => (a.next x).1)] [r : Scalar (fun x => (a.next x).2)]
    [o : Scalar a.result] : Lower a := ⟨t,l,r,o⟩

instance firstSmall : Small (fun x => x.1) where
  growth := by
    refine ⟨1, fun x => ?_⟩
    have h : x.1 ≤ inputMetric x := le_inputMetric _ (by change x.1 ∈ [x.1,x.2]; simp)
    omega
instance secondSmall : Small (fun x => x.2) where
  growth := by
    refine ⟨1, fun x => ?_⟩
    have h : x.2 ≤ inputMetric x := le_inputMetric _ (by change x.2 ∈ [x.1,x.2]; simp)
    omega
instance sizeSmall (f : Pair → ℕ) [h : Small f] : Small (fun x => (f x).size) where
  growth := by
    obtain ⟨C,b⟩ := h.growth
    exact ⟨C, fun x => (Nat.size_le.mpr Nat.lt_two_pow_self).trans (b x)⟩
instance scaleSmall (c : ℕ) (f : Pair → ℕ) [h : Small f] : Small (fun x => c * f x) where
  growth := by
    obtain ⟨C,b⟩ := h.growth
    exact ⟨c*C, fun x => by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left c (b x)⟩
instance sumSmall (f g : Pair → ℕ) [h : Small f] [j : Small g] :
    Small (fun x => f x + g x) where
  growth := by
    obtain ⟨C,b⟩ := h.growth
    obtain ⟨D,e⟩ := j.growth
    exact ⟨C+D, fun x => by rw [Nat.add_mul]; exact Nat.add_le_add (b x) (e x)⟩
instance maxSmall (f g : Pair → ℕ) [h : Small f] [j : Small g] :
    Small (fun x => max (f x) (g x)) where
  growth := by
    obtain ⟨C,b⟩ := h.growth
    obtain ⟨D,e⟩ := j.growth
    refine ⟨C+D, fun x => ?_⟩
    rw [Nat.add_mul]
    have := b x
    have := e x
    omega

theorem bounded (budget : Pair → ℕ) [h : Small budget] :
    ∃ C d : ℕ, ∀ x, inputMetric x + 2 + 4 * (budget x + 1) ≤ C * (inputMetric x + 2) ^ d := by
  obtain ⟨A,b⟩ := h.growth
  refine ⟨4*A+5,1, fun x => ?_⟩
  rw [pow_one, Nat.add_mul, Nat.mul_assoc]
  have := b x
  omega
end Engine.Registers

namespace Engine.Registers
open Formalgo.Lib.IR
instance constantSmall (c : ℕ) : Small (fun _ => c) where
  growth := by
    refine ⟨c, fun x => ?_⟩
    exact Nat.le_mul_of_pos_right _ (by omega)
end Engine.Registers
