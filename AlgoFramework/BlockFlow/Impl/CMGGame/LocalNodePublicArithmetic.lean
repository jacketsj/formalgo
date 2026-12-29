import BlockFlow.Impl.CMGGame.LocalFairPrice
import BlockFlow.Impl.CMGGame.LocalSelectPrice

/-! Polynomial arithmetic for the full public physical node fee.
The fixed compiled setup and matching-region growth constants are
abstract; every actual round keeps the same public local size. -/
namespace BlockFlow.Impl.CMGGame.LocalNodeWords

open Engine BlockFlow.Impl.Level BlockFlow.Impl.Fair.PairWords

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

-- Sketch: The local fair coefficient is a fixed degree-four
-- polynomial in the common hierarchy width.
theorem fair_unit_le {H W : Nat} (h : H ≤ W) :
    LocalFairWords.publicUnit H ≤ 126000000*(W+1)^4 := by
  let X := W+1
  have hX : 1 ≤ X := by unfold X; omega
  have h₁ : H+1 ≤ X := by unfold X; omega
  have h₂ : 4*(H+1)+1 ≤ 5*X := by omega
  unfold LocalFairWords.publicUnit physicalPairUnit Packed.fairUnit
  calc
    _  ≤  20*X*(50000*(5*X)^3)+1000*X := by gcongr
    _ = 125000000*X^4+1000*X := by ring
    _  ≤  _ := by
      have hpow : X ≤ X^4 := by
        simpa using (Nat.pow_le_pow_right hX (show 1 ≤ 4 by decide))
      calc
        _ ≤ 125000000*X^4+1000*X^4 := Nat.add_le_add_left (Nat.mul_le_mul_left 1000 hpow) _
        _ = 125001000*X^4 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

-- The seed's live metric grows by a fixed polynomial before
-- the game, and the actual guarded state increases by at most
-- one per round. Reserve a single common exponent for its visits.
def stateBits (C d W : Nat) := (C+12*d+2)*(W+1)
def roundBits (C d κ W : Nat) := (C+12*d+3+Nat.clog 2 κ)*(W+1)

theorem state_seed_bits (C d W : Nat) :
    C+d*(10*(W+1)+2) ≤ stateBits C d W := by
  unfold stateBits
  nlinarith

theorem state_cap_pos (C d W : Nat) : 1 < 2^(stateBits C d W) := by
  have h : 1 ≤ stateBits C d W := by unfold stateBits; nlinarith
  exact (show 1 < 2^1 by decide).trans_le (Nat.pow_le_pow_right (by decide) h)

theorem round_metric_bits (C d κ W T : Nat) (hT : T ≤ W) :
    κ*(2^(stateBits C d W)+T) ≤ 2^(roundBits C d κ W) := by
  let s := stateBits C d W
  have hws : W ≤ s := by unfold s stateBits; nlinarith
  have hts : T ≤ 2^s := (hT.trans hws).trans Nat.lt_two_pow_self.le
  have hp : 2^s+T ≤ 2^(s+1) := by rw [pow_succ]; omega
  have hb : Nat.clog 2 κ+(s+1) ≤ roundBits C d κ W := by
    unfold roundBits s stateBits
    nlinarith
  calc
    _  ≤  2^(Nat.clog 2 κ)*2^(s+1) :=
      Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) hp
    _ = 2^(Nat.clog 2 κ+(s+1)) := (pow_add _ _ _).symm
    _  ≤  _ := Nat.pow_le_pow_right (by decide) hb

def nodeUnit (C J : Nat) := 300000000+C*(J+1)^2

-- Sketch: One setup and seed, at most T game visits, one possible
-- repair, and the fixed frame fees are all charged. The selector
-- and matching are quadratic in the public round-state exponent.
theorem node_fee_le {C J H W T : Nat} (hH : H ≤ W) (hT : T ≤ W) :
    25000*(W+1)^2+4000*(W+1)+
      T*(LocalFairWords.publicUnit H+LocalSelectWords.unitPrice H T+C*(J*(W+1)+1)^2+55+16)+
      (LocalFairWords.publicUnit H+24)+14  ≤  nodeUnit C J*(W+1)^5 := by
  let X := W+1
  have hX : 1 ≤ X := by unfold X; omega
  have h₁ : H+1 ≤ X := by unfold X; omega
  have h₂ : T+1 ≤ X := by unfold X; omega
  have hQ : LocalFairWords.publicUnit H ≤ 126000000*X^4 := fair_unit_le hH
  have hSel : LocalSelectWords.unitPrice H T ≤ 100000*X^2 := by
    unfold LocalSelectWords.unitPrice
    rw [pow_two]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ h₁) h₂).trans_eq (Nat.mul_assoc _ _ _)
  have hM : C*(J*X+1)^2 ≤ (C*(J+1)^2)*X^2 := by
    have hj : J*X+1 ≤ (J+1)*X := by rw [Nat.add_mul]; omega
    exact (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hj 2)).trans_eq (by ring)
  have hpow {i j : Nat} (h : i ≤ j) : X^i ≤ X^j := Nat.pow_le_pow_right hX h
  let A := 126000000+100000+C*(J+1)^2+71
  have hR : LocalFairWords.publicUnit H+LocalSelectWords.unitPrice H T+C*(J*X+1)^2+55+16 ≤ A*X^4 := by
    have hs := hSel.trans (Nat.mul_le_mul_left _ (hpow (by decide : 2 ≤ 4)))
    have hm := hM.trans (Nat.mul_le_mul_left _ (hpow (by decide : 2 ≤ 4)))
    have hc : 71 ≤ 71*X^4 := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
    unfold A
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
    omega
  have hgame : T*(LocalFairWords.publicUnit H+LocalSelectWords.unitPrice H T+C*(J*X+1)^2+55+16) ≤ A*X^5 := by
    exact (Nat.mul_le_mul (show T ≤ X by omega) hR).trans_eq (by ring)
  have hp : X ≤ X^5 := by simpa using hpow (by decide : 1 ≤ 5)
  have hS : 25000*X^2 ≤ 25000*X^5 := Nat.mul_le_mul_left _ (hpow (by decide : 2 ≤ 5))
  have hP : 4000*X ≤ 4000*X^5 := Nat.mul_le_mul_left _ hp
  have hF : LocalFairWords.publicUnit H ≤ 126000000*X^5 := hQ.trans
    (Nat.mul_le_mul_left _ (hpow (by decide : 4 ≤ 5)))
  have hC : 38 ≤ 38*X^5 := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
  change 25000*X^2+4000*X+
    T*(LocalFairWords.publicUnit H+LocalSelectWords.unitPrice H T+C*(J*X+1)^2+55+16)+
      (LocalFairWords.publicUnit H+24)+14  ≤ nodeUnit C J*X^5
  calc
    _  ≤  (25000+4000+A+126000000+38)*X^5 := by
      simp only [Nat.add_mul]
      omega
    _  ≤  _ := by
      apply Nat.mul_le_mul_right
      unfold A nodeUnit
      omega

end BlockFlow.Impl.CMGGame.LocalNodeWords
