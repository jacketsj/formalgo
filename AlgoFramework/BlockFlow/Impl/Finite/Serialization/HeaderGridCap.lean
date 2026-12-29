import BlockFlow.Impl.Finite.Serialization.PayloadHeader
import BlockFlow.Impl.Finite.Serialization.Input

/-! The actual driver grid is already a dyadic power whose square
covers every power requested by header serialization. Consequently
the runtime cap can be computed with a single multiplication of
the supplied grid, without packing a separately evaluated large
dyadic bound. -/

namespace BlockFlow.Impl.Finite.Serialization.HeaderWords
open BlockFlow.Impl.Settings

private theorem power_le_square (ell g j n : Nat) (hn : n = 2 ^ (g * ell))
    (hj : j ≤ g + g) : 2 ^ (j * ell) ≤ n * n := by
  rw [hn, ← Nat.pow_add, ← Nat.add_mul]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_right ell hj)

set_option maxRecDepth 100000 in
-- Fixed public exponents contain large natural constants.
set_option maxHeartbeats 2000000 in
-- Normalize their linear comparisons once.
theorem adequate_grid_square (ell k n : Nat) (z : SettingsData)
    (hn : n = Serialization.grid ell k) (hb : z.trial.bits ≤ (34 * k + 1272) * ell) :
    adequacy (pack (n * n) ell k (106 * k + 3286) n z) := by
  have hpow {j : Nat} (hj : j ≤ 2 * (106 * k + 3286)) : 2 ^ (j * ell) ≤ n * n := by
    rw [Nat.two_mul] at hj
    exact power_le_square ell (106 * k + 3286) j n hn hj
  refine ⟨hpow (j := 4 * k + 102) (by omega),
    hpow (j := (106 * k + 3286) + 4 * k + 101) (by omega),
    hpow (j := 4 * k + 99) (by omega), ?_⟩
  change 2 ^ z.trial.bits ≤ n * n
  exact (Nat.pow_le_pow_right (by decide) hb).trans (hpow (j := 34 * k + 1272) (by omega))

end BlockFlow.Impl.Finite.Serialization.HeaderWords

namespace BlockFlow.Impl.Finite.Serialization.PayloadHeader
open BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Impl.Settings

variable {S : SaddleSystem} {b : Nat} {c : AttemptSpec S (2 ^ b)} {z : SettingsData}

/-- For the standard driver resolution the full raw header service
uses the square of its input grid as the explicit power cap. -/
theorem build_attemptHeader_grid (d : SysData ℚ S.N S.p S.q) (f : FCoefs ℚ S.N)
    (hd : d.real.Rep S) (hf : Coefficients c.a f) (he : c.d = d.real) (hm : Matches c z)
    (hg : c.g = 106 * c.k + 3286) (hn : c.n = grid (scaleBits c.R) c.k)
    (hb : b ≤ (34 * c.k + 1272) * scaleBits c.R) :
    build (HeaderWords.pack (c.n * c.n) (scaleBits c.R) c.k c.g c.n z,
      PayloadWords.pack d f) = c.header := by
  have hp : HeaderWords.adequacy
      (HeaderWords.pack (c.n * c.n) (scaleBits c.R) c.k c.g c.n z) := by
    rw [hg]
    exact HeaderWords.adequate_grid_square _ _ _ _ hn (hm.digits ▸ hb)
  rw [build_pack d f _ _ _ _ _ z hp]
  apply hm.header_eq
  rw [payload_eq c.a d f hd hf c.R c.k c.g c.n (2 ^ b)
    c.U c.s c.Bmin c.Bmax, ← he]
  rfl

end BlockFlow.Impl.Finite.Serialization.PayloadHeader
