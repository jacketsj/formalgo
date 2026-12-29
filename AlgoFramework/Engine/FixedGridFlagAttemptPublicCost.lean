import Engine.FixedGridFlagAttemptCost
import Engine.FixedGridTrialCost

/-!
# Public bit/support specialization of the compiled attempt charge

The universal attempt charge is already polynomial on arbitrary raw
inputs. A represented sparse input supplies sharper bit and support
bounds, which refine exactly the same work expression.
-/

namespace Engine.FixedGrid.Storage.Attempt
open Formalgo Formalgo.Lib.IR Engine.FixedGrid.Residual

theorem rawBits_le_bits (x : Begin.Input) {b : Nat} (hx : inputMetric x ≤ 2^b) :
    rawBits x ≤ 3*b+9 := by
  have hp : 1 ≤ (2 : Nat)^b := Nat.pow_pos (by decide)
  have hm : inputMetric x+2 ≤ 4*2^b := by omega
  have hpow : 4*(inputMetric x+2)^3 ≤ 2^(3*b+8) := calc
    _ ≤ 4*(4*2^b)^3 := by gcongr
    _ = _ := by rw [Nat.mul_comm 3 b,pow_add,pow_mul,Nat.mul_pow]; norm_num; ring
  have hlog : (4*(inputMetric x+2)^3).log2 ≤ 3*b+8 := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_mono_right hpow).trans_eq (Nat.log_pow (by decide) _)
  unfold rawBits
  omega

theorem flagWork_le_public (x : Input) {s b : Nat}
    (hbits : inputMetric x.1.1 ≤ 2^b)
    (hs : ∀ i : Nat, i < (Begin.build x.1.1).1.1.1.length →
      rowCount (Begin.build x.1.1).1.1 i ≤ s) :
    flagWork x ≤ budget x.1.1 x.1.2.length s (3*b+9)+x.1.2.length/2 := by
  have hb := rawBits_le_bits x.1.1 hbits
  have hsup : rawSupport x.1.1 ≤ s := supportCap_le_of_rows _ s hs
  unfold flagWork budget trialFee scanBound
  dsimp only
  gcongr

end Engine.FixedGrid.Storage.Attempt
