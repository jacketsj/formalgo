import BlockFlow.Impl.Level.WordLevelCost

/-! Factor the physical level allowance by the original vertex
count, for a split graph with at most twice as many edges.
The public word exponent covers both the previous layer count
and the current local recursion depth. -/
namespace BlockFlow.Impl.Level.WordController

open Engine

theorem keyPrice_width {n u W : Nat} (hn : n≤2^W) (hu : u≤W*n) :
    NaturalPackedParent.keyPrice n u ≤ 3*W+4 := by
  have hw : W≤2^W := Nat.lt_two_pow_self.le
  have h1 : 1≤(2:Nat)^W := Nat.one_le_two_pow
  have hup : u≤2^(2*W) := by
    rw [show 2*W=W+W by omega,pow_add]
    exact hu.trans (Nat.mul_le_mul hw hn)
  have huplus : u+1≤2^(2*W+1) := by
    rw [pow_succ]
    have h2 : 1≤(2:Nat)^(2*W) := Nat.one_le_two_pow
    omega
  have hnplus : n+3≤2^(W+2) := by
    rw [pow_add]
    norm_num
    omega
  have hp : (u+1)*(n+3)≤2^(3*W+3) := by
    rw [show 3*W+3=(2*W+1)+(W+2) by omega,pow_add]
    exact Nat.mul_le_mul huplus hnplus
  have hl := Nat.log_mono_right (b:=2) hp
  rw [← Nat.log2_eq_log_two,← Nat.log2_eq_log_two,Nat.log2_two_pow] at hl
  unfold NaturalPackedParent.keyPrice
  omega

def linearCoefficient (W A : Nat) :=
  W+20+(300*(W+1)*(3*W+5)+2*A+28)*(15*W+6)

theorem levelAllowance_linear {n m u L H W A : Nat}
    (hn : n≤2^W) (hm : m≤2*n) (hu : u≤W*n) (hL : L≤W) (hH : H≤W) :
    levelAllowance n m u L H A ≤ (n+1)*linearCoefficient W A := by
  have hk := keyPrice_width hn hu
  have hcoeff : sourceUnitPrice n u L A ≤ 300*(W+1)*(3*W+5)+2*A+28 := by
    unfold sourceUnitPrice NaturalPackedParent.localCoefficient
    apply Nat.add_le_add_right
    apply Nat.add_le_add_right
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 300 (Nat.add_le_add_right hL 1)) (by omega)
  have hmass : 1+(3*H+1)*(n+2*m) ≤ (n+1)*(15*W+6) := by
    calc
      _ ≤ 1+(3*W+1)*(5*n) := by
        exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) _
      _ ≤ _ := by ring_nf; omega
  have hinit : 6*n+H+14≤(n+1)*(W+20) := by
    ring_nf
    omega
  unfold levelAllowance linearCoefficient
  exact (Nat.add_le_add hinit (Nat.mul_le_mul hcoeff hmass)).trans_eq (by ring)

end BlockFlow.Impl.Level.WordController
