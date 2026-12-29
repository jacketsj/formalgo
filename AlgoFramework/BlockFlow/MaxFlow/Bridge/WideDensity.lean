import BlockFlow.MaxFlow.Bridge.WordEnvelope
import Engine.Wide.Tick

/-! # Public scaling for the binary simulation

The number of binary places enters a fixed polynomial for
work. The physical selector depends only linearly on the
original label and capacity bit parameter.
-/
namespace BlockFlow.MaxFlow.WordFlow
open Engine Engine.Wide

def density (u s K d H : ℕ) := u+s+H*(u*(VM.fee K d u+2)+s+3)

theorem scale_density (D j M b K d H : ℕ) :
    ∃ C e : ℕ, ∀ P : Input,
      let v := Pack.labelBits P+1
      density (D*v^j) (M*v^b) K d H ≤ C*v^e := by
  let c := PolynomialIn.const Pack.labelBits
  have v := (PolynomialIn.identity Pack.labelBits).add (c 1)
  have u := (c D).mul (v.pow j)
  have s := (c M).mul (v.pow b)
  have f := (((c 10).mul u).add (c 27)).add ((c K).mul ((u.add (c 1)).pow d))
  have t := ((u.mul (f.add (c 2))).add s).add (c 3)
  exact ((u.add s).add ((c H).mul t)).bound

theorem density_bounds {m u s K d H z : ℕ} (h : density u s K d H ≤ z) :
    (m+1)*u ≤ (m+1)*z ∧ (m+1)*s ≤ (m+1)*z ∧
    H*((m+1)*u*(VM.fee K d u+2)+2+(m+1)*s+1) ≤ (m+1)*z := by
  unfold density at h
  refine ⟨Nat.mul_le_mul_left _ (by omega),Nat.mul_le_mul_left _ (by omega),?_⟩
  have hh : H*(u*(VM.fee K d u+2)+s+3) ≤ z := by omega
  refine le_trans ?_ (Nat.mul_le_mul_left (m+1) hh)
  rw [mul_left_comm (m+1) H]
  apply Nat.mul_le_mul_left
  rw [Nat.mul_add (m+1),Nat.mul_add (m+1),← Nat.mul_assoc (m+1)]
  omega

theorem selector_scale (w r M v : ℕ) :
    w+r*(M*(v+1)+1) ≤ (w+r*(M+1))*(v+1) := by
  have h : M*(v+1)+1 ≤ (M+1)*(v+1) := by rw [Nat.add_mul]; omega
  rw [Nat.add_mul w,Nat.mul_assoc r]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (Nat.mul_le_mul_left _ h)

end BlockFlow.MaxFlow.WordFlow
